module
public import K.Test
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace Orbit
abbrev Vec := Fin 2 → G
abbrev Rows (n : ℕ) := Fin n → Vec
def bin (a b : G) : Vec := fun i => if i.val = 0 then a else b
def u := bin o zed
def v := bin zed o
def w := bin o o
def x := bin o (1,1)
def uv (i : Fin 3) := if i.val = 0 then u else if i.val = 1 then w else x
def bv (i : Fin 6) := if i.val < 3 then u else if i.val = 3 then v else if i.val = 4 then w else x
def mv (i : Fin 3) := if i.val < 2 then u else v
def nv (i : Fin 3) := if i.val = 0 then u else if i.val = 1 then w else bin o (2,0)
def cv (i : Fin 3) (j : Fin 2) := bar (uv i j)

def basis (a b : Vec) (d : D) : G :=
  let p := (finProdFinEquiv (m:=2) (n:=2)).symm d
  times (a p.1) (b p.2)

def data {n : ℕ} (l r : Rows 3) (y : Rows n) (i : Fin (3*n)) : Form :=
  let p := (finProdFinEquiv (m:=3) (n:=n)).symm i
  fun d => (basis (l p.1) (y p.2) d,bar (basis (r p.1) (y p.2) d))

def report {n : ℕ} (l r : Rows 3) (y : Rows n) : Bool × G :=
  let b := build _ (data l r y)
  (ascending 0 b, acc b)

end Orbit
