module
public import M.CertA
public import M.CertB
public import M.CertC
public import M.CertD
public import M.CertE
public import M.CertF
public import M.CertG
public import M.CertH

@[expose] public section
noncomputable section
namespace Modulus
open Cert Real
variable {m a : ℝ}

def kink (m : ℝ) := 853/2800-m/7

theorem caseA (hl : (9/1000) ≤ m) (hr : m ≤ (3/20)) :
    meets m m 0 := by
  have h := allA m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandA] at h
  exact h

theorem caseB (hl : (3/20) ≤ m) (hr : m ≤ (9/40)) :
    meets m (3/20) 0 := by
  have h := allB m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandB] at h
  exact h

theorem caseC (hl : (9/40) ≤ m) (hr : m ≤ (3/8)) :
    meets m (2*m/3) 0 := by
  have h := allC m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandC] at h
  convert h using 1; ring

theorem caseD (hl : (3/20) ≤ m) (hr : m ≤ (1/4)) :
    meets m m (lo m m) := by
  have h := allD m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandD] at h
  convert h using 1; unfold lo; ring

theorem caseE (hl : (1/4) ≤ m) (hr : m ≤ (3/8)) :
    meets m (1/4) (lo m (1/4)) := by
  have h := allE m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandE] at h
  convert h using 1; unfold lo; ring

theorem caseF (hl : (3/8) ≤ m) (hr : m ≤ (2/5)) :
    meets m (1/4) 0 := by
  have h := allF m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandF] at h
  exact h

theorem caseG (hl : (2/5) ≤ m) (hr : m ≤ (1)) :
    meets m (kink m) 0 := by
  have h := allG m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandG] at h
  convert h using 1; unfold kink; ring

theorem caseH (hl : (2/5) ≤ m) (hr : m ≤ (1)) :
    meets m (1/4) (hi m (1/4)) := by
  have h := allH m (by push_cast; exact hl) (by push_cast; exact hr)
  norm_num [Band.offset,Band.charge,bandH] at h
  convert h using 1; unfold hi line; ring

end Modulus
