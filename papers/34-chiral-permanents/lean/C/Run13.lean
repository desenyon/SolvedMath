module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0343 : cert 343 = 1461501637330902918198551938031484936485513199616 := by decide +kernel
theorem calc0344 : cert 344 = 0 := by decide +kernel
theorem calc0345 : cert 345 = 3524761367822230493255958528 := by decide +kernel
theorem calc0346 : cert 346 = 1461501637330902918201046460505183959935463981056 := by decide +kernel
theorem calc0347 : cert 347 = 1461501637330902918197855529358570048680242446336 := by decide +kernel
theorem calc0348 : cert 348 = 0 := by decide +kernel
theorem calc0349 : cert 349 = 8454977448661231074438807552 := by decide +kernel
theorem calc0350 : cert 350 = 19407901469951001415196344320 := by decide +kernel
theorem calc0351 : cert 351 = 1461501637330902918201008432092652576809016098816 := by decide +kernel
theorem calc0358 : cert 358 = 84104063404381438011122909184 := by decide +kernel
theorem calc0359 : cert 359 = 1461501637330902918201616511861208699616651902976 := by decide +kernel
theorem calc0360 : cert 360 = 36018830908805403176236744704 := by decide +kernel
theorem calc0361 : cert 361 = 1461501637330902917928525713118308255265483390976 := by decide +kernel
theorem calc0362 : cert 362 = 43171243959467285029689753600 := by decide +kernel
theorem calc0363 : cert 363 = 113312590711292195487350784000 := by decide +kernel
theorem calc0364 : cert 364 = 70269348023753012809398484992 := by decide +kernel

end Chir
