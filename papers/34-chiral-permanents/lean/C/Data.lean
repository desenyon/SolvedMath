module
public import C.Eval

@[expose] public section
namespace Chir

def low : Fin 25 → Fin 14 → ℤ := (fun j =>
  if j.val = 0 then (fun i => if i.val = 1 then 1 else if i.val = 2 then 4 else if i.val = 3 then 1 else if i.val = 4 then 4 else if i.val = 5 then 1 else if i.val = 6 then 1 else if i.val = 7 then 1 else if i.val = 8 then 4 else if i.val = 10 then 4 else if i.val = 11 then 4 else if i.val = 12 then 4 else if i.val = 13 then 16 else 0) else
  if j.val = 1 then (fun i => if i.val = 1 then 1 else if i.val = 2 then -1 else if i.val = 3 then 1 else if i.val = 4 then -1 else if i.val = 6 then -4 else if i.val = 7 then 1 else if i.val = 8 then -1 else if i.val = 9 then -4 else if i.val = 11 then -16 else if i.val = 12 then 4 else if i.val = 13 then -4 else 0) else
  if j.val = 2 then (fun i => if i.val = 1 then -2 else if i.val = 3 then -2 else if i.val = 5 then 4 else if i.val = 7 then -2 else if i.val = 9 then -4 else if i.val = 10 then 16 else if i.val = 12 then -8 else 0) else
  if j.val = 3 then (fun i => if i.val = 5 then -1 else if i.val = 6 then 2 else if i.val = 9 then -4 else if i.val = 10 then -4 else if i.val = 11 then 8 else 0) else
  if j.val = 4 then (fun i => if i.val = 5 then 1 else if i.val = 9 then -16 else if i.val = 10 then 4 else 0) else
  if j.val = 5 then (fun i => if i.val = 0 then -4 else if i.val = 3 then -4 else if i.val = 4 then -16 else if i.val = 5 then 1 else if i.val = 6 then 1 else if i.val = 7 then 1 else if i.val = 8 then 4 else if i.val = 10 then -1 else if i.val = 11 then -1 else if i.val = 12 then -1 else if i.val = 13 then -4 else 0) else
  if j.val = 6 then (fun i => if i.val = 0 then 1 else if i.val = 3 then -4 else if i.val = 4 then 4 else if i.val = 6 then -4 else if i.val = 7 then 1 else if i.val = 8 then -1 else if i.val = 9 then 1 else if i.val = 11 then 4 else if i.val = 12 then -1 else if i.val = 13 then 1 else 0) else
  if j.val = 7 then (fun i => if i.val = 3 then 8 else if i.val = 5 then 4 else if i.val = 7 then -2 else if i.val = 9 then 1 else if i.val = 10 then -4 else if i.val = 12 then 2 else 0) else
  if j.val = 8 then (fun i => if i.val = 5 then -1 else if i.val = 6 then 2 else if i.val = 9 then 1 else if i.val = 10 then 1 else if i.val = 11 then -2 else 0) else
  if j.val = 9 then (fun i => if i.val = 5 then 1 else if i.val = 9 then 4 else if i.val = 10 then -1 else 0) else
  if j.val = 10 then (fun i => if i.val = 0 then -4 else if i.val = 1 then 4 else if i.val = 2 then 16 else if i.val = 5 then -2 else if i.val = 6 then -2 else if i.val = 7 then -2 else if i.val = 8 then -8 else 0) else
  if j.val = 11 then (fun i => if i.val = 0 then 1 else if i.val = 1 then 4 else if i.val = 2 then -4 else if i.val = 6 then 8 else if i.val = 7 then -2 else if i.val = 8 then 2 else 0) else
  if j.val = 12 then (fun i => if i.val = 1 then -8 else if i.val = 5 then -8 else if i.val = 7 then 4 else 0) else
  if j.val = 13 then (fun i => if i.val = 5 then 2 else if i.val = 6 then -4 else 0) else
  if j.val = 14 then (fun i => if i.val = 5 then -2 else 0) else
  if j.val = 15 then (fun i => if i.val = 0 then -4 else if i.val = 1 then -1 else if i.val = 2 then -4 else if i.val = 3 then 2 else if i.val = 4 then 8 else 0) else
  if j.val = 16 then (fun i => if i.val = 0 then 1 else if i.val = 1 then -1 else if i.val = 2 then 1 else if i.val = 3 then 2 else if i.val = 4 then -2 else 0) else
  if j.val = 17 then (fun i => if i.val = 1 then 2 else if i.val = 3 then -4 else 0) else
  if j.val = 18 then (fun _ => 0) else
  if j.val = 19 then (fun _ => 0) else
  if j.val = 20 then (fun i => if i.val = 0 then -16 else if i.val = 1 then 1 else if i.val = 2 then 4 else 0) else
  if j.val = 21 then (fun i => if i.val = 0 then 4 else if i.val = 1 then 1 else if i.val = 2 then -1 else 0) else
  if j.val = 22 then (fun i => if i.val = 1 then -2 else 0) else
  if j.val = 23 then (fun _ => 0) else
  if j.val = 24 then (fun _ => 0) else
  fun _ => 0)
def up : Fin 25 → Fin 11 → ℤ := (fun j =>
  if j.val = 0 then (fun i => if i.val = 3 then 1 else if i.val = 7 then 1 else if i.val = 8 then 1 else if i.val = 9 then 1 else 0) else
  if j.val = 1 then (fun i => if i.val = 3 then -4 else if i.val = 4 then -1 else if i.val = 5 then -1 else if i.val = 6 then -1 else if i.val = 9 then -4 else 0) else
  if j.val = 2 then (fun i => if i.val = 4 then -1 else if i.val = 5 then -1 else if i.val = 6 then -1 else if i.val = 7 then 4 else if i.val = 8 then 4 else 0) else
  if j.val = 3 then (fun i => if i.val = 3 then 2 else if i.val = 4 then -1 else if i.val = 5 then -1 else if i.val = 6 then -1 else if i.val = 7 then -1 else if i.val = 8 then -1 else if i.val = 9 then 2 else 0) else
  if j.val = 4 then (fun i => if i.val = 4 then -4 else if i.val = 5 then -4 else if i.val = 6 then -4 else if i.val = 7 then 1 else if i.val = 8 then 1 else 0) else
  if j.val = 5 then (fun i => if i.val = 0 then -1 else if i.val = 1 then -1 else if i.val = 2 then -1 else if i.val = 7 then -4 else if i.val = 9 then -4 else 0) else
  if j.val = 6 then (fun i => if i.val = 1 then 4 else if i.val = 2 then -1 else if i.val = 5 then 4 else if i.val = 6 then -1 else if i.val = 9 then 16 else if i.val = 10 then 1 else 0) else
  if j.val = 7 then (fun i => if i.val = 0 then -4 else if i.val = 2 then 2 else if i.val = 5 then 4 else if i.val = 6 then -1 else if i.val = 7 then -16 else if i.val = 10 then 1 else 0) else
  if j.val = 8 then (fun i => if i.val = 0 then 1 else if i.val = 1 then -2 else if i.val = 5 then 4 else if i.val = 6 then -1 else if i.val = 7 then 4 else if i.val = 9 then -8 else if i.val = 10 then 1 else 0) else
  if j.val = 9 then (fun i => if i.val = 0 then -1 else if i.val = 5 then 16 else if i.val = 6 then -4 else if i.val = 7 then -4 else if i.val = 10 then 4 else 0) else
  if j.val = 10 then (fun i => if i.val = 0 then -1 else if i.val = 1 then -1 else if i.val = 2 then -1 else if i.val = 3 then 4 else if i.val = 8 then 4 else 0) else
  if j.val = 11 then (fun i => if i.val = 1 then 4 else if i.val = 2 then -1 else if i.val = 3 then -16 else if i.val = 4 then -4 else if i.val = 6 then 2 else if i.val = 10 then 1 else 0) else
  if j.val = 12 then (fun i => if i.val = 0 then -4 else if i.val = 2 then 2 else if i.val = 4 then -4 else if i.val = 6 then 2 else if i.val = 8 then 16 else if i.val = 10 then 1 else 0) else
  if j.val = 13 then (fun i => if i.val = 0 then 1 else if i.val = 1 then -2 else if i.val = 3 then 8 else if i.val = 4 then -4 else if i.val = 6 then 2 else if i.val = 8 then -4 else if i.val = 10 then 1 else 0) else
  if j.val = 14 then (fun i => if i.val = 0 then -1 else if i.val = 4 then -16 else if i.val = 6 then 8 else if i.val = 8 then 4 else if i.val = 10 then 4 else 0) else
  if j.val = 15 then (fun i => if i.val = 0 then -1 else if i.val = 1 then -1 else if i.val = 2 then -1 else if i.val = 3 then -1 else if i.val = 7 then 2 else if i.val = 8 then -1 else if i.val = 9 then 2 else 0) else
  if j.val = 16 then (fun i => if i.val = 1 then 4 else if i.val = 2 then -1 else if i.val = 3 then 4 else if i.val = 4 then 1 else if i.val = 5 then -2 else if i.val = 9 then -8 else if i.val = 10 then 1 else 0) else
  if j.val = 17 then (fun i => if i.val = 0 then -4 else if i.val = 2 then 2 else if i.val = 4 then 1 else if i.val = 5 then -2 else if i.val = 7 then 8 else if i.val = 8 then -4 else if i.val = 10 then 1 else 0) else
  if j.val = 18 then (fun i => if i.val = 0 then 1 else if i.val = 1 then -2 else if i.val = 3 then -2 else if i.val = 4 then 1 else if i.val = 5 then -2 else if i.val = 7 then -2 else if i.val = 8 then 1 else if i.val = 9 then 4 else if i.val = 10 then 1 else 0) else
  if j.val = 19 then (fun i => if i.val = 0 then -1 else if i.val = 4 then 4 else if i.val = 5 then -8 else if i.val = 7 then 2 else if i.val = 8 then -1 else if i.val = 10 then 4 else 0) else
  if j.val = 20 then (fun i => if i.val = 0 then -4 else if i.val = 1 then -4 else if i.val = 2 then -4 else if i.val = 3 then 1 else if i.val = 8 then 1 else 0) else
  if j.val = 21 then (fun i => if i.val = 1 then 16 else if i.val = 2 then -4 else if i.val = 3 then -4 else if i.val = 4 then -1 else if i.val = 10 then 4 else 0) else
  if j.val = 22 then (fun i => if i.val = 0 then -16 else if i.val = 2 then 8 else if i.val = 4 then -1 else if i.val = 8 then 4 else if i.val = 10 then 4 else 0) else
  if j.val = 23 then (fun i => if i.val = 0 then 4 else if i.val = 1 then -8 else if i.val = 3 then 2 else if i.val = 4 then -1 else if i.val = 8 then -1 else if i.val = 10 then 4 else 0) else
  if j.val = 24 then (fun i => if i.val = 0 then -4 else if i.val = 4 then -4 else if i.val = 8 then 1 else if i.val = 10 then 16 else 0) else
  fun _ => 0)

def decode (k : ℕ) : Bits 11 := fun i => k.testBit i.val
def isum : (n : ℕ) → (Fin n → ℤ) → ℤ
| 0,_ => 0
| n+1,f => f 0 + isum n (fun j => f j.succ)

def offset (v : Bits 11) (i : Fin 25) : ℤ :=
  isum 11 fun j => up i j * sgn (v j)

def cert (k : ℕ) := tab low (offset (decode k))

end Chir
