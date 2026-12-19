import ScoresEleven
import Lean.Elab.Command

/-! Produce a checked application of the signed test to eleven
integer weights and eleven masks. Witness declarations have no
graph hypotheses beyond the indicated incidence literals. -/
open Lean
namespace Triangle.Strict.Order11.Emit

def kind := ``Opt

def param := mkBVar 0

def project (v : Expr) :=
  mkApp (mkConst ``Opt.toBoard) v

def app (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst n) (project param)) args

def sameTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Nonnegative n is encoded by 2n and negative -n by 2n+1. -/
def integer (a : Nat) : Expr :=
  if a % 2 == 1 then mkApp (mkConst ``Int.negSucc) (mkNatLit (a/2-1))
  else mkApp (mkConst ``Int.ofNat) (mkNatLit (a/2))

def proveBound (name : Name) (args : List Nat) : CoreM Expr := do
  unless args.length == 22 do throwError "bad witness length"
  let nums := (args.take 11).toArray
  let some pos := nums.findIdx? (fun z => z != 0 && z % 2 == 0)
    | throwError "signed witness has no positive weight"
  let weights := nums.map integer
  let w := mkAppN (mkConst ``Board.weights) weights
  let masks := (args.drop 11).toArray
  let mut inputs : Array Expr := #[]
  for i in [:11] do
    for j in [:11] do
      let z := nums[j]!
      let present := masks[i]!.testBit j
      if i != j && z != 0 && present == (z%2 == 1) then
        let e := (app ``Board.arc #[mkNatLit i,mkNatLit j]).liftLooseBVars 0 inputs.size
        inputs := inputs.push (if present then e else mkNot e)
  let b := project (mkBVar inputs.size)
  let mut proof := mkApp5 (mkConst ``Board.signed) b w (mkNatLit pos) sameTrue sameTrue
  let mut count := inputs.size
  for i in [:11] do
    let mut bounds : Array Expr := #[]
    let mut facts : Array Expr := #[]
    let idx := mkNatLit i
    for j in [:11] do
      let z := nums[j]!
      let present := masks[i]!.testBit j
      let q := weights[j]!
      let t := mkNatLit j
      bounds := bounds.push (if present then q else integer 0)
      let p ← if i == j then
          pure (mkApp3 (mkConst ``Board.diagonal) b idx q)
        else if z != 0 && present == (z%2 == 1) then do
          count := count - 1
          let head := if present then ``Board.on else ``Board.off
          pure (mkApp5 (mkConst head) b idx t q (mkBVar count))
        else
          let head := if present then ``Board.plus else ``Board.minus
          pure (mkApp5 (mkConst head) b idx t q sameTrue)
      facts := facts.push p
    let row := mkAppN (mkApp3 (mkConst ``Board.row) b w idx) bounds
    proof := mkApp proof (mkAppN (mkApp row sameTrue) facts)
  let mut type := mkConst ``False
  for t in inputs.reverse do
    type := mkForall `h .default t type
    proof := mkLambda `h .default t proof
  let B := mkConst kind
  addDecl (.thmDecl {name, levelParams := [], type := mkForall `b .default B type, value := mkLambda `b .default B proof})
  return mkApp (mkConst name) param

end Triangle.Strict.Order11.Emit
