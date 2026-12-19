import WitnessEleven
import HitsEleven
import Gates

/-! Proof-producing elaborator. The input is untrusted. The first
part names propositions. The next part names lemmas or applies
earlier proofs under assumptions. Every new declaration is a theorem
with its full proof term submitted to the Lean kernel. -/
open Lean
namespace Triangle.Strict.Order11.Emit

def boolLit (d : Nat) : Expr :=
  mkConst (if d == 0 then ``Bool.false else ``Bool.true)

def lst (ns : List Nat) : Expr :=
  let N := mkConst ``Nat
  ns.foldr (fun i l => mkApp3 (mkConst ``List.cons [.zero]) N (mkNatLit i) l)
    (mkApp (mkConst ``List.nil [.zero]) N)

def atom (arr : Array Expr) (tag : String) (args : List Nat) : Expr :=
  match tag,args with
  | "E",[i,j] => app ``Board.arc #[mkNatLit i,mkNatLit j]
  | "T",[i,j] => app ``Board.via #[mkNatLit i,mkNatLit j]
  | "N",[i,j] => app ``Board.gap #[mkNatLit i,mkNatLit j]
  | "C",[i,j,n] => mkApp4 (mkConst ``Opt.pending) param (mkNatLit i) (mkNatLit j) (mkNatLit n)
  | "A",[i,j] => mkApp2 (mkConst ``And) arr[i]! arr[j]!
  | "H",d::k::i::s => app ``Board.heavy #[boolLit d,mkNatLit k,lst s,mkNatLit i]
  | _,_ => mkConst ``False

def sameNat (i : Nat) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit i)
structure Rule where
  term : Expr
  skip : Nat := 11
  deriving Inhabited

def base (root : Name) (idx : Nat) (arr : Array Expr) (tag : String) (a : List Nat) : CoreM Rule := do
  let args := (a.map mkNatLit).toArray
  let out ← match tag,a with
    | "loop",[i,_] => pure (app ``Board.loop #[mkNatLit i])
    | "diag",[i,_] => pure (app ``Board.diag #[mkNatLit i])
    | "asym",_ => pure (app ``Board.anti args)
    | "step",_ => pure (app ``Board.step args)
    | "tri",_ => pure (app ``Board.tri args)
    | "path",_ => pure (app ``Board.path (args.push sameTrue))
    | "two",_ => pure (app ``Board.two args)
    | "square",_ => pure (app ``Board.square args)
    | "dn",_ => pure (app ``Board.dn args)
    | "up",_ => pure (app ``Board.up args)
    | "neutrals",_ => pure (app ``Board.neutrals args)
    | "miss1",_ => pure (app ``Board.miss1 args)
    | "miss2",_ => pure (app ``Board.miss2 args)
    | "diagonal",_ => pure (app ``Board.missingSelf args)
    | "pin",[j] => pure (mkApp3 (mkConst ``Opt.pin) param (mkNatLit j) sameTrue)
    | "less",[i,j,n,x,y] | "zero",[i,j,n,x,y] | "one",[i,j,n,x,y] =>
      let p := app ``Board.arc #[mkNatLit x, mkNatLit y]
      let q := app ``Board.arc #[mkNatLit (swap i j x), mkNatLit (swap i j y)]
      let t := mkApp4 (mkConst ``Opt.pending) param (mkNatLit i) (mkNatLit j) (mkNatLit (n+1))
      let f := mkApp3 (mkConst (if tag == "less" then ``less else if tag == "one" then ``one else ``zero)) p q t
      if n == 0 then
        pure (mkApp f (mkApp5 (mkConst ``Opt.start) param (mkNatLit i) (mkNatLit j) sameTrue sameTrue))
      else pure f
    | "fst",[i,j] => pure (mkApp2 (mkConst ``Board.left) arr[i]! arr[j]!)
    | "snd",[i,j] => pure (mkApp2 (mkConst ``Board.right) arr[i]! arr[j]!)
    | "bound",ns => proveBound (root ++ .mkSimple s!"w{idx}") ns
    | "hit",d::k::s =>
      pure (app ``Board.hit #[boolLit d,mkNatLit k,lst s,sameNat (3*k+1),sameTrue])
    | "cost",d::k::i::xs =>
      pure (app ``Board.cost #[boolLit d,mkNatLit k,lst (xs.drop k),mkNatLit i,
        lst (xs.take k),sameNat k])
    | _,_ => throwError "unknown lemma {tag}"
  return ⟨out, if tag == "dn" || tag == "up" || tag == "neutrals" then a[1]! else 11⟩

end Triangle.Strict.Order11.Emit
