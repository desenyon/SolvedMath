module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0512 : cert 512 = 0 := by decide +kernel
theorem calc0513 : cert 513 = 1461501637330902918203534077145254386396452356096 := by decide +kernel
theorem calc0514 : cert 514 = 0 := by decide +kernel
theorem calc0515 : cert 515 = 8727601658983512034963881984 := by decide +kernel
theorem calc0516 : cert 516 = 0 := by decide +kernel
theorem calc0517 : cert 517 = 1461501637330902918203106446495550477165874118656 := by decide +kernel
theorem calc0518 : cert 518 = 0 := by decide +kernel
theorem calc0519 : cert 519 = 1461501637330902918201989678015880797180391325696 := by decide +kernel
theorem calc0520 : cert 520 = 0 := by decide +kernel
theorem calc0521 : cert 521 = 1461501637330902918174726021100395084400763600896 := by decide +kernel
theorem calc0522 : cert 522 = 0 := by decide +kernel
theorem calc0523 : cert 523 = 1461501637330902918202467996297068971164562358272 := by decide +kernel
theorem calc0524 : cert 524 = 0 := by decide +kernel
theorem calc0525 : cert 525 = 1461501637330902918199853066925413538921309011968 := by decide +kernel
theorem calc0526 : cert 526 = 0 := by decide +kernel
theorem calc0527 : cert 527 = 54653778077622607691120640 := by decide +kernel

end Chir
