module
public import K.Values
public import K.Join

@[expose] public section
noncomputable section
namespace Orbit
open Matrix
open scoped Kronecker ComplexOrder

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem copies {m n : ℕ} (U : Sq m) (V : Sq n) (hu : U.PosSemidef) (hv : V.PosSemidef)
    {a b c p q : ℝ} (ha : 0 < a)
    (aa : (U ⊗ₖ U).permanent = a) (ata : (Uᵀ ⊗ₖ U).permanent = a)
    (ab : (U ⊗ₖ V).permanent = b) (atb : (Uᵀ ⊗ₖ V).permanent = c)
    (bb : (V ⊗ₖ V).permanent = p) (btb : (Vᵀ ⊗ₖ V).permanent = q) (k : ℕ) :
    ∃ (d : ℕ) (P : Sq d) (w : ℝ), d = n + k*m ∧ P.PosSemidef ∧ 0 < w ∧
      (P ⊗ₖ P).permanent = ↑(w * p * (b^2)^k) ∧
      (Pᵀ ⊗ₖ P).permanent = ↑(w * q * (c^2)^k) ∧
      (U ⊗ₖ P).permanent = ↑(a^k*b) ∧ (Uᵀ ⊗ₖ P).permanent = ↑(a^k*c) := by
  induction k with
  | zero => exact ⟨n,V,1,by simp,hv,by norm_num,by simpa using bb,
      by simpa using btb,by simpa using ab,by simpa using atb⟩
  | succ k ih =>
    obtain ⟨d,P,w,hd,hp,hw,s,t,x,y⟩ := ih
    refine ⟨m+d,append U P,a*(a^k)^2*w,by rw [hd,Nat.succ_mul]; omega,
      append_psd hu hp,mul_pos (mul_pos ha (pow_pos (pow_pos ha _) _)) hw,?_,?_,?_,?_⟩
    · rw [append_self,aa,x,s]
      push_cast
      ring
    · rw [append_twist,ata,y,t]
      push_cast
      ring
    · rw [append_right,aa,x]
      push_cast
      ring
    · rw [append_right,ata,y]
      push_cast
      ring

theorem tiny (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (P : Sq n), 0 < n ∧ P.PosSemidef ∧
      0 < (P ⊗ₖ P).permanent.re ∧ 0 < (Pᵀ ⊗ₖ P).permanent.re ∧
      (P ⊗ₖ P).permanent.re < ε * (Pᵀ ⊗ₖ P).permanent.re := by
  obtain ⟨p,hp,f⟩ := bb
  obtain ⟨q,hq,g⟩ := btb
  let b : ℝ := 1012180975876915200
  let c : ℝ := 1012181006333952000
  have hb : 0 < b := by norm_num [b]
  have hc : 0 < c := by norm_num [c]
  have lt : b^2/c^2 < 1 := by rw [div_lt_one (pow_pos hc _)]; norm_num [b,c]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos (mul_pos he hq) hp) lt
  obtain ⟨n,P,w,hn,hP,hw,X,Y,_⟩ := copies A B A_psd B_psd
    (a:=430137600) (b:=b) (c:=c) (by norm_num)
    (by simpa using aa) (by simpa using ata) (by simpa [b] using ab) (by simpa [c] using atb) f g k
  refine ⟨n,P,by omega,hP,?_⟩
  rw [X,Y,Complex.ofReal_re,Complex.ofReal_re]
  refine ⟨mul_pos (mul_pos hw hp) (pow_pos (pow_pos hb _) _),
    mul_pos (mul_pos hw hq) (pow_pos (pow_pos hc _) _),?_⟩
  rw [div_pow,div_lt_div_iff₀ (pow_pos (pow_pos hc _) _) hp] at hk
  calc
    _ = w * ((b^2)^k * p) := by ring
    _ < w * (ε * q * (c^2)^k) := mul_lt_mul_of_pos_left hk hw
    _ = _ := by ring
end Orbit
