module
public import L.Grid
public import L.Residual
public import L.CompactRule
@[expose] public section
namespace Lag.Pack
open Cert

abbrev DB := D Box
abbrev CB := Cx DB

def num (n : ℕ) : Box := Ball.exactNat n
instance : Zero Box := ⟨num 0⟩
instance : Neg Box := ⟨fun b => 0-b⟩
def frac (m n : ℕ) : Box := Ball.bump (Ball.plain (m*scale/n)) 1
def fixed (m n : ℕ) : Box := Ball.plain (m*scale/n)
def wide (n : ℕ) : Box := Ball.bump 0 (n*scale)
def band (i m n : ℕ) : Box := Ball.plain m + Ball.atom i n
def times (w : Box) (a : DB) : DB := ⟨w*a.v,w*a.w⟩
def lump (m : ℕ) : DB := ⟨wide m,wide m⟩

abbrev Table := (DB × DB) × DB × DB

def adjust (u x c w j r : DB) (i : ℕ) (S : Table) : Table :=
  let d := frac 1 (i+1)
  let A := S.1.1
  let B := S.1.2
  let P := S.2.1
  let Q := S.2.2
  let h := u*c
  if Layers.parity i then
    ((D.fix (num 1) + times d (u*A-x*B-r),times d (A+B)),
      times d (h*P-w*Q+B),times d (P+c*Q))
  else
    ((times d (A-x*B) - j,times d (A+u*B)),
      times d (c*P-w*Q+B),times d (P+h*Q))

def process (u x c w j r : DB) (i : ℕ) : ℕ → Table
  | 0 => ((lump 16,lump 16),lump 16,lump 16)
  | n+1 => adjust u x c w j r i (process u x c w j r (i+1) n)

def halfDD (u x : DB) (odd : Bool) (i : ℕ) (S : DB × DB) : DB × DB :=
  let d := frac 1 ((2*i+1)*(2*i+2))
  let k := if odd then frac 1 (2*i+1) else num 1
  (D.fix k - times d (x*S.1), times d (S.1 + u*S.2))
def dd (u x : DB) (odd : Bool) (i : ℕ) : ℕ → DB × DB
  | 0 => (lump 4,lump 4)
  | n+1 => halfDD u x odd i (dd u x odd (i+1) n)

def jetJ (u x : DB) := (dd u x true 0 12).2 / (dd u x false 0 12).2

def mer (u x : Box) : Box :=
  let h := jetJ ⟨u,num 1⟩ (D.fix x)
  let k := jetJ (D.fix u) ⟨x,num 2⟩
  (-k.w)/(h.v+num 2*u*h.w)

def baseJet (u x t : Box) :=
  let r := mer u x
  let U : DB := ⟨u,num 2*u*r⟩
  let X : DB := ⟨x,num 2⟩
  let S := dd U X true 0 12
  let h := (dd U X false 0 12).2
  let j := (S.2/h).v
  let J : DB := ⟨j,-j*r⟩
  let k := times (fixed 1 16) J
  let d := times (num 1-t) X
  let c := D.fix (num 1) - k*d
  let w := times t X
  let y := S.1/h
  let P := process U X c w J y 0 36
  let f : CB := ⟨D.fix (num 1)+U*k*k*d,-(times (fixed 1 8) J)⟩
  let L := Cx.times (w*U) f (Cx.mk P.2.1 P.2.2)
  let H := Cx.real (D.fix (num 2)) - Cx.act d L
  let Z := Cx.times (w*U) L H
  (r,j,S.1.v,L,H,Z)

end Lag.Pack
