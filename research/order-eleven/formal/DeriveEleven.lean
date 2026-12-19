import RulesEleven

/-! Build an ordinary lambda term for each clause. Variables in
the body are the assumed complements of the literals, followed by
successively proved facts. A zero argument is the slot being
proved by contradiction. The final application has no zero slot. -/
open Lean
namespace Triangle.Strict.Order11.Emit

def literal (atoms : Array Expr) (l depth : Nat) (opposite : Bool) : Expr :=
  let t := atoms[l/2]!.liftLooseBVars 0 depth
  if (l%2 == 1) != opposite then mkNot t else t

def applyRow (rules : Array Rule) (idx depth : Nat) (isUnit : Bool)
    (slots : List Nat) : Expr := Id.run do
  let row := rules[idx]!
  let depth := depth + if isUnit then 1 else 0
  let mut body := row.term.liftLooseBVars 0 depth
  let mut j := 0
  for pos in slots do
    if row.skip < 11 && j == row.skip then
      body := mkApp body (mkConst ``True.intro)
    body := mkApp body (mkBVar (if pos == 0 then 0 else depth - pos))
    j := j+1
  if row.skip < 11 && j == row.skip then
    body := mkApp body (mkConst ``True.intro)
  return body

def val (x : String) : Nat := x.toNat?.getD 0

def derive (atoms : Array Expr) (rules : Array Rule) (name : Name)
    (cls : List Nat) (lines : List String) : CoreM Rule := do
  let mut binders : Array (Expr × Option Expr) := #[]
  for l in cls do
    binders := binders.push (literal atoms l binders.size true,none)
  let mut proof := mkConst ``False
  for line in lines do
    let u::idx::args := (line.splitOn " ").map val | throwError "bad inference"
    let depth := binders.size
    let term := applyRow rules idx depth (u != 0) args
    if u == 0 then
      proof := term
    else
      let t := literal atoms u depth false
      let fn := mkLambda `h .default (literal atoms u depth true) term
      let v := if u%2 == 1 then fn else mkApp2 (mkConst ``Classical.byContradiction) t fn
      binders := binders.push (t,some v)
  let mut type := mkConst ``False
  for (t,v) in binders.reverse do
    match v with
    | none =>
      proof := mkLambda `h .default t proof
      type := mkForall `h .default t type
    | some p =>
      proof := mkLet `h t p proof
  let B := mkConst kind
  let prf := mkLambda `b .default B proof
  let ty := mkForall `b .default B type
  addDecl (.thmDecl {name, levelParams := [], type := ty, value := prf})
  return {term := mkApp (mkConst name) param}


def proofName (i : Nat) := `Triangle.Strict.Order11.Refutation ++ .mkSimple s!"c{i}"

def parseAtoms (data : String) : CoreM (Array Expr) := do
  let mut atoms := #[mkConst ``False]
  for line in data.splitOn "\n" do
    if line == "" then continue
    let tag::ns := line.splitOn " " | throwError "bad atom"
    atoms := atoms.push (atom atoms tag (ns.map val))
  return atoms

/-- Check an initial clause against its stated literals once. In
particular the kernel compares the actual transposed arc pair and
filtered suffix with the ones selected by the external trace. -/
def initial (atoms : Array Expr) (index : Nat) (tag : String)
    (args cls : List Nat) : CoreM Unit := do
  let row ← base `Triangle.Strict.Order11.Signs index atoms tag args
  let n := cls.length
  let mut body := row.term.liftLooseBVars 0 n
  for j in [:n] do
    if row.skip < 11 && j == row.skip then body := mkApp body (mkConst ``True.intro)
    body := mkApp body (mkBVar (n-j-1))
  if row.skip < 11 && n == row.skip then body := mkApp body (mkConst ``True.intro)
  let mut ty := mkConst ``False
  let mut k := n
  for l in cls.reverse do
    k := k-1
    let t := literal atoms l k true
    body := mkLambda `h .default t body
    ty := mkForall `h .default t ty
  let B := mkConst kind
  addDecl (.thmDecl {name := proofName index, levelParams := [], type := mkForall `b .default B ty, value := mkLambda `b .default B body})

def facts (start : Nat) (data : String) : CoreM Unit := do
  let atoms ← parseAtoms (← IO.FS.readFile "atoms.txt")
  let mut i := start
  for line in data.splitOn "\n" do
    if line == "" then continue
    let [hd,c] := line.splitOn "|" | throwError "bad base"
    let tag::ns := hd.splitOn " " | throwError "bad base tag"
    initial atoms i tag (ns.map val) ((c.splitOn " ").map val)
    i := i+1

def deductions (start : Nat) (data : String) : CoreM Unit := do
  let atoms ← parseAtoms (← IO.FS.readFile "atoms.txt")
  let mut rules : Array Rule := #[]
  for i in [:start] do
    rules := rules.push {term := mkApp (mkConst (proofName i)) param}
  for line in data.splitOn "\n" do
    if line == "" then continue
    let hd::tail := line.splitOn "|" | throwError "bad derivation"
    let "R"::ns := hd.splitOn " " | throwError "bad derivation tag"
    let r ← derive atoms rules (proofName rules.size) (ns.map val) tail
    rules := rules.push r

end Triangle.Strict.Order11.Emit
