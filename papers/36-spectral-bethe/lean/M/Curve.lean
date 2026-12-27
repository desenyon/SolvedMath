module
public import M.Log
@[expose] public section
namespace Spectral

set_option maxHeartbeats 3000000

theorem curve0 (m : ℝ) (hl : 0 ≤ m) (hu : m ≤ 1/3) :
    let t := m
    let H := h t (m*t)
    let p := P (b (m*t)) m
    0 ≤ 4*H*(1-169/270)-p^2 ∧
    0 ≤ p^2-4*H*(1-49/60) ∧
    0 ≤ (4*H-2*m*p)*(1-alpha m)-(4*H-p^2) ∧
    0 ≤ 4*H*delta m-(1-alpha m)^2*(4*H*(913/1000)+43/20*(4*H*(1-169/270)-p^2)) := by
  intro t H p
  let y := 3*m
  have hy : 0 ≤ y := by unfold y; linarith
  have ey : 0 ≤ 1-y := by unfold y; linarith
  have e0 : 0 ≤ 4*H*(1-169/270)-p^2 := by
    rw [show 4*H*(1-169/270)-p^2 = (10197 * (1-y)^4 + 41112 * y^1 * (1-y)^3 + 55681 * y^2 * (1-y)^2 + 25250 * y^3 * (1-y)^1) / 72900 by
      unfold p H t y P b h c
      ring]
    positivity
  have e1 : 0 ≤ p^2-4*H*(1-49/60) := by
    rw [show p^2-4*H*(1-49/60) = (8019 * y^1 * (1-y)^3 + 32796 * y^2 * (1-y)^2 + 45099 * y^3 * (1-y)^1 + 20806 * y^4) / 72900 by
      unfold p H t y P b h c
      ring]
    positivity
  have e2 : 0 ≤ (4*H-2*m*p)*(1-alpha m)-(4*H-p^2) := by
    unfold p H t P b h alpha c; apply le_of_eq; ring
  have e3 : 0 ≤ 4*H*delta m-(1-alpha m)^2*(4*H*(913/1000)+43/20*(4*H*(1-169/270)-p^2)) := by
    rw [show 4*H*delta m-(1-alpha m)^2*(4*H*(913/1000)+43/20*(4*H*(1-169/270)-p^2)) = (30064258323 * (1-y)^6 + 153186931836 * y^1 * (1-y)^5 + 297119429046 * y^2 * (1-y)^4 + 264848331444 * y^3 * (1-y)^3 + 100087278475 * y^4 * (1-y)^2 + 9602099480 * y^5 * (1-y)^1 + 416761956 * y^6) / 236196000000 by
      unfold p H t y P b h alpha delta c
      ring]
    positivity
  exact ⟨e0,e1,e2,e3⟩

theorem curve1 (m : ℝ) (hl : 1/3 ≤ m) (hu : m ≤ 1/2) :
    let t := 2*m^2 + (1-2*m)^2
    let H := h t (m*t)
    let p := P (b (m*t)) m
    0 ≤ 4*H*(1-1/2)-p^2 ∧
    0 ≤ p^2-4*H*(1-169/270) ∧
    0 ≤ (4*H-2*m*p)*(1-alpha m)-(4*H-p^2) ∧
    0 ≤ 4*H*(403/500)-(1-alpha m)^2*(4*H*(773/1000)+139/125*(4*H*(1-1/2)-p^2)) := by
  intro t H p
  let y := 6*m-2
  have hy : 0 ≤ y := by unfold y; linarith
  have ey : 0 ≤ 1-y := by unfold y; linarith
  have e0 : 0 ≤ 4*H*(1-1/2)-p^2 := by
    rw [show 4*H*(1-1/2)-p^2 = (219776 * (1-y)^6 + 926624 * y^1 * (1-y)^5 + 1467200 * y^2 * (1-y)^4 + 1033632 * y^3 * (1-y)^3 + 273159 * y^4 * (1-y)^2) / 1166400 by
      unfold p H t y P b h c
      ring]
    positivity
  have e1 : 0 ≤ p^2-4*H*(1-169/270) := by
    rw [show p^2-4*H*(1-169/270) = (404000 * y^1 * (1-y)^5 + 1945312 * y^2 * (1-y)^4 + 3711680 * y^3 * (1-y)^3 + 3497305 * y^4 * (1-y)^2 + 1620576 * y^5 * (1-y)^1 + 293760 * y^6) / 1166400 by
      unfold p H t y P b h c
      ring]
    positivity
  have e2 : 0 ≤ (4*H-2*m*p)*(1-alpha m)-(4*H-p^2) := by
    rw [show (4*H-2*m*p)*(1-alpha m)-(4*H-p^2) = (47872 * y^1 * (1-y)^5 + 180620 * y^2 * (1-y)^4 + 253506 * y^3 * (1-y)^3 + 156519 * y^4 * (1-y)^2 + 35640 * y^5 * (1-y)^1) / 1166400 by
      unfold p H t y P b h alpha c
      ring]
    positivity
  have e3 : 0 ≤ 4*H*(403/500)-(1-alpha m)^2*(4*H*(773/1000)+139/125*(4*H*(1-1/2)-p^2)) := by
    rw [show 4*H*(403/500)-(1-alpha m)^2*(4*H*(773/1000)+139/125*(4*H*(1-1/2)-p^2)) = (8150620816 * (1-y)^8 + 928944757624 * y^1 * (1-y)^7 + 6124322197300 * y^2 * (1-y)^6 + 17355439021212 * y^3 * (1-y)^5 + 26788763346399 * y^4 * (1-y)^4 + 24025331088180 * y^5 * (1-y)^3 + 12312849657600 * y^6 * (1-y)^2 + 3236147640000 * y^7 * (1-y)^1 + 311778720000 * y^8) / 4723920000000 by
      unfold p H t y P b h alpha c
      ring]
    positivity
  exact ⟨e0,e1,e2,e3⟩

end Spectral
