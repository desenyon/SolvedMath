module
public import K.Seed
@[expose] public section
namespace Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem cross_one : report uv uv bv = (true,1012180975876915200,0) := by decide +kernel
theorem cross_two : report cv cv bv = (true,1012181006333952000,0) := by decide +kernel
theorem cross_mix : report mv nv bv = (true,441700598292480,-298598400) := by decide +kernel
end Orbit
