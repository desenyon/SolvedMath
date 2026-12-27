module
public import L.Ramps
public section
namespace Lag.Pack
set_option maxRecDepth 160000
set_option maxHeartbeats 0
theorem rampDown : ramps false = true := by decide +kernel
theorem rampUp : ramps true = true := by decide +kernel
end Lag.Pack
