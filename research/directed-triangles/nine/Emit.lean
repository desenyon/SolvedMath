import Rules
import Lean.Elab.Command

/-! Proof-producing elaborator. The input is untrusted. The first
part names propositions. The next part names lemmas or applies
earlier proofs under assumptions. Every new declaration is a theorem
with its full proof term submitted to the Lean kernel. -/
open Lean
namespace Triangle.Strict.Nine.Emit

def param : Expr := mkBVar 0

def boolLit (d : Nat) : Expr :=
  mkConst (if d == 0 then ``Bool.false else ``Bool.true)

def lst (ns : List Nat) : Expr :=
  let N := mkConst ``Nat
  ns.foldr (fun i l => mkApp3 (mkConst ``List.cons [.zero]) N (mkNatLit i) l)
    (mkApp (mkConst ``List.nil [.zero]) N)

def app (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst n) param) args

def atom (arr : Array Expr) (tag : String) (args : List Nat) : Expr :=
  match tag,args with
  | "E",[i,j] => app ``Board.arc #[mkNatLit i,mkNatLit j]
  | "T",[i,j] => app ``Board.via #[mkNatLit i,mkNatLit j]
  | "A",[i,j] => mkApp2 (mkConst ``And) arr[i]! arr[j]!
  | "H",d::k::i::s => app ``Board.heavy #[boolLit d,mkNatLit k,lst s,mkNatLit i]
  | _,_ => mkConst ``False

def sameNat (i : Nat) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit i)
def sameTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

structure Rule where
  term : Expr
  skip : Nat := 9
  deriving Inhabited

def base (arr : Array Expr) (tag : String) (a : List Nat) : CoreM Rule := do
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
    | "fst",[i,j] => pure (mkApp2 (mkConst ``Board.left) arr[i]! arr[j]!)
    | "snd",[i,j] => pure (mkApp2 (mkConst ``Board.right) arr[i]! arr[j]!)
    | "fix",[i] =>
      let edges := #[``Board.ab,``Board.ac,``Board.bc,``Board.bd,``Board.de,
        ``Board.ea,``Board.fb,``Board.cg,``Board.gf]
      let E := #[(0,1),(0,2),(1,2),(1,3),(3,4),(4,0),(5,1),(2,6),(6,5)]
      let (u,v) := E[i]!
      let P := app ``Board.arc #[mkNatLit u,mkNatLit v]
      pure (mkLambda `h .default (mkNot P) (mkApp (mkBVar 0)
        (mkApp (mkConst edges[i]!) (mkBVar 1))))
    | "hit",d::k::s =>
      pure (app ``Board.hit #[boolLit d,mkNatLit k,lst s,sameNat (3*k+1),sameTrue])
    | "cost",d::k::i::xs =>
      pure (app ``Board.cost #[boolLit d,mkNatLit k,lst (xs.drop k),mkNatLit i,
        lst (xs.take k),sameNat k])
    | _,_ => throwError "unknown lemma {tag}"
  return ⟨out, if tag == "dn" || tag == "up" then a[1]! else 9⟩

end Triangle.Strict.Nine.Emit
