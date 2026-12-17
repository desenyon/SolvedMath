import WitnessTerm

/-! Proof-producing elaborator. The input is untrusted. The first
part names propositions. The next part names lemmas or applies
earlier proofs under assumptions. Every new declaration is a theorem
with its full proof term submitted to the Lean kernel. -/
open Lean
namespace Triangle.Strict.Tenth.Emit

def boolLit (d : Nat) : Expr :=
  mkConst (if d == 0 then ``Bool.false else ``Bool.true)

def lst (ns : List Nat) : Expr :=
  let N := mkConst ``Nat
  ns.foldr (fun i l => mkApp3 (mkConst ``List.cons [.zero]) N (mkNatLit i) l)
    (mkApp (mkConst ``List.nil [.zero]) N)

def atom (thin : Bool) (arr : Array Expr) (tag : String) (args : List Nat) : Expr :=
  match tag,args with
  | "E",[i,j] => app thin ``Board.arc #[mkNatLit i,mkNatLit j]
  | "T",[i,j] => app thin ``Board.via #[mkNatLit i,mkNatLit j]
  | "A",[i,j] => mkApp2 (mkConst ``And) arr[i]! arr[j]!
  | "H",d::k::i::s => app thin ``Board.heavy #[boolLit d,mkNatLit k,lst s,mkNatLit i]
  | _,_ => mkConst ``False

def sameNat (i : Nat) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit i)
structure Rule where
  term : Expr
  skip : Nat := 10
  deriving Inhabited

def base (thin : Bool) (root : Name) (idx : Nat) (arr : Array Expr) (tag : String) (a : List Nat) : CoreM Rule := do
  let args := (a.map mkNatLit).toArray
  let out ← match tag,a with
    | "loop",[i,_] => pure (app thin ``Board.loop #[mkNatLit i])
    | "diag",[i,_] => pure (app thin ``Board.diag #[mkNatLit i])
    | "asym",_ => pure (app thin ``Board.anti args)
    | "step",_ => pure (app thin ``Board.step args)
    | "tri",_ => pure (app thin ``Board.tri args)
    | "path",_ => pure (app thin ``Board.path (args.push sameTrue))
    | "two",_ => pure (app thin ``Board.two args)
    | "square",_ => pure (app thin ``Board.square args)
    | "dn",_ | "up",_ =>
      let head := kind thin ++ .mkSimple tag
      pure (mkAppN (mkApp (mkConst head) param) (if thin then args.push sameTrue else args))
    | "fst",[i,j] => pure (mkApp2 (mkConst ``Board.left) arr[i]! arr[j]!)
    | "snd",[i,j] => pure (mkApp2 (mkConst ``Board.right) arr[i]! arr[j]!)
    | "anchor",[i] =>
      pure (mkApp (mkConst (kind thin ++ .mkSimple s!"pin{i}")) param)
    | "bound",ns => proveBound thin (root ++ .mkSimple s!"w{idx}") ns
    | "hit",d::k::s =>
      pure (app thin ``Board.hit #[boolLit d,mkNatLit k,lst s,sameNat (3*k+1),sameTrue])
    | "cost",d::k::i::xs =>
      pure (app thin ``Board.cost #[boolLit d,mkNatLit k,lst (xs.drop k),mkNatLit i,
        lst (xs.take k),sameNat k])
    | _,_ => throwError "unknown lemma {tag}"
  return ⟨out, if tag == "dn" || tag == "up" then a[1]! else 10⟩

end Triangle.Strict.Tenth.Emit
