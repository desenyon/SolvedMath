module
public import L.Cliff
public section
namespace Lag.Pack
open Real Set
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem cliff_all : OnCliff ⟨0,21703509934080⟩ :=
  (join_cliff (join_cliff (join_cliff (cliff_ok ⟨0,2712938741760⟩ (by decide +kernel))
    (cliff_ok ⟨2712938741760,5425877483520⟩ (by decide +kernel)))
    (join_cliff (cliff_ok ⟨5425877483520,8138816225280⟩ (by decide +kernel))
    (cliff_ok ⟨8138816225280,10851754967040⟩ (by decide +kernel))))
    (join_cliff (join_cliff (cliff_ok ⟨10851754967040,13564693708800⟩ (by decide +kernel))
    (cliff_ok ⟨13564693708800,16277632450560⟩ (by decide +kernel)))
    (join_cliff (cliff_ok ⟨16277632450560,18990571192320⟩ (by decide +kernel))
    (cliff_ok ⟨18990571192320,21703509934080⟩ (by decide +kernel)))))

theorem slope_good {b : ℝ} (hb : b ∈ Ioo 0 π) : SlopeGood b := by
  apply cliff_all hb
  norm_num [Pane.Has,scale]
  constructor
  · positivity
  have h := (sq_lt_sq₀ hb.1.le pi_pos.le).mpr hb.2
  linarith [pi_limit]
end Lag.Pack
