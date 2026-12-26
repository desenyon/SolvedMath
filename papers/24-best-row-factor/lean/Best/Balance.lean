module
public import Best.Swap

@[expose] public section
noncomputable section
namespace Best
open Real Equiv Finset
variable {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]

def spanR (x : I → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun z : I × I => x z.1 - x z.2

omit [LinearOrder I] in
theorem span_attain (x : I → ℝ) : ∃ i j, spanR x = x i - x j := by
  obtain ⟨⟨i,j⟩,_,h⟩ := exists_mem_eq_sup' (s:=univ) univ_nonempty
    (fun z : I × I => x z.1 - x z.2)
  exact ⟨i,j,h⟩

omit [LinearOrder I] in
theorem span_le {x : I → ℝ} {c : ℝ} (h : ∀ i j, x i - x j ≤ c) : spanR x ≤ c := by
  obtain ⟨i,j,e⟩ := span_attain x
  rw [e]; exact h i j

omit [LinearOrder I] in
theorem le_span (x : I → ℝ) (i j : I) : x i - x j ≤ spanR x :=
  le_sup' (fun z : I × I => x z.1 - x z.2) (mem_univ (i,j))

omit [LinearOrder I] in
theorem span_nn (x : I → ℝ) : 0 ≤ spanR x := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa using le_span x i i

omit [LinearOrder I] in
theorem continuous_span : Continuous (spanR (I:=I)) := by
  exact Continuous.finset_sup'_apply (f:=fun z : I × I => fun x : I → ℝ => x z.1 - x z.2)
    univ_nonempty fun z _ => (continuous_apply _).sub (continuous_apply _)

omit [Nonempty I] in
theorem continuous_U (j : I) : Continuous fun x : I → ℝ => U x j := by
  unfold U avg
  refine Continuous.div_const (continuous_finsetSum _ fun π _ => ?_) _
  exact Continuous.log (continuous_finsetSum _ fun t _ => (continuous_apply t).rexp)
    fun x => (mass_exp_pos x π j).ne'

omit [Nonempty I] in
theorem U_shift (x : I → ℝ) (j : I) (a : ℝ) :
    U (fun t => x t + a) j = U x j + a := by
  unfold U
  calc
    _ = avg (fun π : Perm I => log (mass (fun t => exp (x t)) π j) + a) := by
      congr 1; funext π
      simp only [mass,exp_add,←sum_mul]
      have hh := mass_exp_pos x π j
      unfold mass at hh
      rw [log_mul hh.ne' (exp_pos _).ne',log_exp]
    _ = _ := by rw [avg_add,avg_const]

theorem U_strict (x y : I → ℝ) {a : ℝ} (h : ∀ t, x t - y t ≤ a)
    (hs : ∃ t, x t - y t < a) (j : I) : U x j - U y j < a := by
  have step (π : Perm I) : term x j π ≤ term (fun t => y t + a) j π := by
    apply log_le_log (mass_exp_pos x π j)
    exact sum_le_sum fun i _ => exp_le_exp.mpr (by linarith [h i])
  obtain ⟨i,hi⟩ := hs
  obtain ⟨z,_,hz⟩ := exists_min_image univ id univ_nonempty (α:=I)
  let π := swap j z
  have hm : i ∈ tail π j := (in_tail _ _ _).mpr (by simpa [π] using hz (π i) (mem_univ _))
  have hh : term x j π < term (fun t => y t+a) j π := by
    apply log_lt_log (mass_exp_pos x π j)
    exact sum_lt_sum (fun t _ => exp_le_exp.mpr (by linarith [h t]))
      ⟨i,hm,exp_lt_exp.mpr (by linarith)⟩
  have hl : U x j < U (fun t => y t + a) j := avg_lt step ⟨π,hh⟩
  rw [U_shift] at hl
  linarith

def T (b x : I → ℝ) (j : I) := b j + U x j

theorem span_contract (b x y : I → ℝ) (h : 0 < spanR (x-y)) :
    spanR (T b x - T b y) < spanR (x-y) := by
  obtain ⟨i,j,eq⟩ := span_attain (T b x-T b y)
  obtain ⟨r,s,he⟩ := span_attain (x-y)
  have hne : (x-y) s < (x-y) r := by linarith
  obtain ⟨p,_,hp⟩ := exists_max_image univ (x-y) univ_nonempty
  obtain ⟨q,_,hq⟩ := exists_min_image univ (x-y) univ_nonempty
  have he₁ := U_strict x y (a:=(x-y) p) (fun t => hp t (mem_univ _))
    ⟨s,hne.trans_le (hp r (mem_univ _))⟩ i
  have he₂ := U_strict y x (a:=-((x-y) q))
    (fun t => by simp only [Pi.sub_apply] at *; linarith [hq t (mem_univ _)])
    ⟨r,by simp only [Pi.sub_apply] at *; linarith [hq s (mem_univ _)]⟩ j
  rw [eq]
  simp only [Pi.sub_apply,T]
  linarith [le_span (x-y) p q]

theorem span_bound (b x : I → ℝ) : spanR (T b x) ≤ spanR b + spanR x/2 := by
  apply span_le
  intro i j
  unfold T
  rcases le_total (x j) (x i) with h|h
  · linarith [le_span b i j, le_span x i j,(U_pair x h).2.1]
  · linarith [le_span b i j,span_nn x,(U_pair x h).1]

theorem balance (b : I → ℝ) : ∃ (x : I → ℝ) (c : ℝ), ∀ j, b j + U x j - x j = c := by
  obtain ⟨o⟩ := ‹Nonempty I›
  let d := 2 * spanR b
  have hd : 0 ≤ d := mul_nonneg (by norm_num) (span_nn _)
  let C := Set.Icc (fun _ : I => -d) (fun _ => d) ∩ {x | spanR x ≤ d}
  have comp : IsCompact C := isCompact_Icc.inter_right (isClosed_le continuous_span continuous_const)
  have ne : C.Nonempty := by
    exact ⟨fun _ => 0, ⟨fun _ => neg_nonpos.mpr hd, fun _ => hd⟩,
      span_le fun _ _ => by simpa using hd⟩
  have ct : Continuous (T b) := continuous_pi fun j => continuous_const.add (continuous_U j)
  obtain ⟨x,hx,hm⟩ := comp.exists_isMinOn ne
    (f:=fun t => spanR (T b t-t)) (continuous_span.comp (ct.sub continuous_id)).continuousOn
  have hz : spanR (T b x-x) ≤ 0 := by
    by_contra! hp
    let y := fun i => T b x i + (-T b x o)
    have ht : spanR (T b x) ≤ d := by
      have h : spanR x ≤ d := hx.2
      unfold d at *
      linarith [span_bound b x]
    have hy : y ∈ C := by
      unfold y
      refine ⟨⟨fun i => ?_,fun i => ?_⟩,span_le fun i j => ?_⟩
      · change -d ≤ T b x i + -T b x o; linarith [le_span (T b x) o i]
      · change T b x i + -T b x o ≤ d; linarith [le_span (T b x) i o]
      · linarith [le_span (T b x) i j]
    have eq : T b y - y = T b (T b x) - T b x := by
      funext i
      change b i + U (fun i => T b x i + (-T b x o)) i - (T b x i + -T b x o) =
        b i + U (T b x) i - T b x i
      rw [U_shift]; ring
    exact (span_contract b (T b x) x hp).not_ge (by rw [←eq]; exact hm hy)
  refine ⟨x,(T b x-x) o,fun j => ?_⟩
  change (T b x-x) j = _
  linarith [le_span (T b x-x) j o,le_span (T b x-x) o j]
end Best
