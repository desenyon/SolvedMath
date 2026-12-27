module
public import Init
@[expose] public section
namespace Plane
def sf : Nat → Nat := Nat.rec 1 (fun i s => (i+1)*s)
def d : Int := 10000000000
def lo : Int := 6076252185
def w (u : Nat) : Int := ↑(2^(39-u)*(sf 39 / sf u) : Nat)
def hh : Nat → Int × Int := Nat.rec (0,0) fun i z =>
  if i < 2 then (0,0) else if i = 2 then (6,-12) else
  (z.2 - 2*(z.1-sf i)+(i-1:Nat)*sf i,6*(z.1-sf i))
def hval (near : Bool) (k : Nat) (t : Int) :=
  if near then (hh k).1 * d + (hh k).2 * t
  else if k = 3 then -2*d else if k = 2 then -1600000000 else 0
def isum (f : Nat → Int) : Nat → Int := Nat.rec 0 fun i s => s + f i
def penalty (e u : Nat) : Int :=
  2*d*w u*((2:Int)^(u+e+1)*sf (u+e)*w 0-isum (fun z => sf (u+z+e)*w z) 40)
def cell (near : Bool) (e u v : Nat) (t : Int) : Int :=
  if near && e == 0 && (u == 0 || v == 0) then 0 else
  let i := 2*u+e
  let k := u+v+e
  let b : Int := if u = v then (if i = 0 then 0 else -(sf i:Int))
                 else ↑((u-v+(v-u))*sf (k-1))
  (b*d-(-1:Int)^e*hval near k t)*w u*w v +
  if u = v then sf (i+1)*t*w u*w u - penalty e u else 0

structure Cert where
  a : Nat → Int
  b : Nat → Int
  c : Nat → Int

def outer (P : Cert) (u v : Nat) : Int :=
  P.a u * P.a v + P.b u * P.b v + P.c u * P.c v

def residual (near : Bool) (e : Nat) (P : Cert) (t : Int) (u v : Nat) :=
  cell near e u v t - outer P u v

def ok (M : Nat → Nat → Int) (u : Nat) : Bool :=
  decide (isum (fun v => ↑(M u v).natAbs) 40 ≤ 2 * M u u)

def batch (M : Nat → Nat → Int) : Nat → Bool := Nat.rec true fun i b => b && ok M i

def valid (near : Bool) (e : Nat) (P : Cert) : Bool :=
  batch (residual near e P lo) 40 && batch (residual near e P (lo+1)) 40

end Plane
