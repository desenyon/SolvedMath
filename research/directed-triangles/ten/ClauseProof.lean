import ClauseRule

/-! Build an ordinary lambda term for each clause. Variables in
the body are the assumed complements of the literals, followed by
successively proved facts. A zero argument is the slot being
proved by contradiction. The final application has no zero slot. -/
open Lean
namespace Triangle.Strict.Tenth.Emit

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
    if row.skip < 10 && j == row.skip then
      body := mkApp body (mkConst ``True.intro)
    body := mkApp body (mkBVar (if pos == 0 then 0 else depth - pos))
    j := j+1
  if row.skip < 10 && j == row.skip then
    body := mkApp body (mkConst ``True.intro)
  return body

def val (x : String) : Nat := x.toNat?.getD 0

def derive (thin : Bool) (atoms : Array Expr) (rules : Array Rule) (name : Name)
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
  let B := mkConst (kind thin)
  let prf := mkLambda `b .default B proof
  let ty := mkForall `b .default B type
  addDecl (.thmDecl {name, levelParams := [], type := ty, value := prf})
  return {term := mkApp (mkConst name) param}

def construct (thin : Bool) (traceData : String) : CoreM Unit := do
  let root := if thin then `Triangle.Strict.Tenth.ThinProof else `Triangle.Strict.Tenth.WideProof
  let mut atoms := #[mkConst ``False]
  let mut rules : Array Rule := #[{term := mkConst ``False}]
  let mut introAtoms := true
  for line in traceData.splitOn "\n" do
    if line == "" then continue
    if line == "#" then
      introAtoms := false
      continue
    let hd::tail := line.splitOn "|" | throwError "empty row"
    let tag::ns := hd.splitOn " " | throwError "empty label"
    let args := ns.map val
    if introAtoms then
      atoms := atoms.push (atom thin atoms tag args)
    else if tag != "R" then
      rules := rules.push (← base thin root rules.size atoms tag args)
    else
      let id := if args.isEmpty then root ++ `empty else root ++ .mkSimple s!"c{rules.size}"
      let r ← derive thin atoms rules id args tail
      rules := rules.push r

end Triangle.Strict.Tenth.Emit
