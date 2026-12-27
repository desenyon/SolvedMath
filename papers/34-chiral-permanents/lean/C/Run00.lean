module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0000 : cert 0 = 0 := by decide +kernel
theorem calc0001 : cert 1 = 262294827173212480421756928 := by decide +kernel
theorem calc0002 : cert 2 = 0 := by decide +kernel
theorem calc0003 : cert 3 = 1461501637330902918202756932411910632887159881728 := by decide +kernel
theorem calc0004 : cert 4 = 0 := by decide +kernel
theorem calc0005 : cert 5 = 219309397761924528850599936 := by decide +kernel
theorem calc0006 : cert 6 = 0 := by decide +kernel
theorem calc0007 : cert 7 = 30269470832433159752122368 := by decide +kernel
theorem calc0008 : cert 8 = 0 := by decide +kernel
theorem calc0009 : cert 9 = 1461501637330902918203035113522936735647244746752 := by decide +kernel
theorem calc0010 : cert 10 = 0 := by decide +kernel
theorem calc0011 : cert 11 = 4611792895963286940602597376 := by decide +kernel
theorem calc0012 : cert 12 = 0 := by decide +kernel
theorem calc0013 : cert 13 = 881327656003074953387704320 := by decide +kernel
theorem calc0014 : cert 14 = 0 := by decide +kernel
theorem calc0015 : cert 15 = 1286831295440142776376754176 := by decide +kernel

end Chir
