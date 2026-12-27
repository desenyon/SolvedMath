module
public import K.Seed
@[expose] public section
namespace Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem small_one : report uv uv uv = (true,430137600,0) := by decide +kernel
theorem small_two : report cv cv uv = (true,430137600,0) := by decide +kernel
end Orbit
