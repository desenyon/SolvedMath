module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0206 : cert 206 = 1461501637330902918127498799685042760309899526144 := by decide +kernel
theorem calc0207 : cert 207 = 9031571876340872601665536000 := by decide +kernel
theorem calc0221 : cert 221 = 779334262689390286591754240000 := by decide +kernel
theorem calc0222 : cert 222 = 1461501637330902918062932048515995496543321849856 := by decide +kernel
theorem calc0223 : cert 223 = 346552913807728791049469952000 := by decide +kernel
theorem calc0238 : cert 238 = 69469417256106290315129782272 := by decide +kernel
theorem calc0239 : cert 239 = 1461501637330902918145319524933570138420757397504 := by decide +kernel
theorem calc0255 : cert 255 = 62078790006009518030113996800 := by decide +kernel
theorem calc0256 : cert 256 = 1140883263402200495292416 := by decide +kernel
theorem calc0257 : cert 257 = 1461501637330902918202621098707225213202413387776 := by decide +kernel
theorem calc0258 : cert 258 = 1461501637330902918203376529637121693609329950720 := by decide +kernel
theorem calc0259 : cert 259 = 0 := by decide +kernel
theorem calc0260 : cert 260 = 22309124950152838656294912 := by decide +kernel
theorem calc0261 : cert 261 = 1461501637330902918203343817072592445172105609216 := by decide +kernel
theorem calc0262 : cert 262 = 1461501637330902918203643390858258903054589886464 := by decide +kernel
theorem calc0263 : cert 263 = 0 := by decide +kernel

end Chir
