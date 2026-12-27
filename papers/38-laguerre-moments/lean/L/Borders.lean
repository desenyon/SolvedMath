module
public import L.Pilot
public import L.RampProof
@[expose] public section
noncomputable section
namespace Lag.Pack
open Cert Set

theorem boundary_rule {u x t : ℝ} {top : Bool}
    (hf : Foot top u x t) (hx : x < Real.pi^2) : smallRule u x t := by
  obtain ⟨ha,hb,he⟩ := hf.grid
  obtain ⟨s,hs,hu,hx',ht⟩ := assigned ha hb he
  have h : ramps top = true := by cases top;exact rampDown;exact rampUp
  have hi := rising_edge hf hx h
  dsimp only [ramps] at h
  exact boundary_ok hs hu hx' ht hf hi (Bool.and_eq_true_iff.mp h).1

theorem borders (u x t : ℝ) (h : admissible u x t) (k : Near u x t) : smallRule u x t := by
  obtain ⟨hu,hx,ht⟩ := h
  obtain ⟨ha,hb,he|he⟩ := k
  · exact boundary_rule (top:=false) ⟨⟨hu.1,ha⟩,⟨hb,hx.2.le⟩,show t ∈ Icc (0:ℝ) (1/256) from
      ⟨ht.1,he⟩⟩ hx.2
  exact boundary_rule (top:=true) ⟨⟨hu.1,ha⟩,⟨hb,hx.2.le⟩,show t ∈ Icc (255/256:ℝ) 1 from
    ⟨he,ht.2⟩⟩ hx.2
end Lag.Pack
