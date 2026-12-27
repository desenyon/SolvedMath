module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0017 : cert 17 = 1461501637330902918130397411952374324547630923776 := by decide +kernel
theorem calc0018 : cert 18 = 2514599954794325904992501760 := by decide +kernel
theorem calc0019 : cert 19 = 0 := by decide +kernel
theorem calc0020 : cert 20 = 382115401775307383151525888 := by decide +kernel
theorem calc0021 : cert 21 = 1461501637330902918172835270555232345339908325376 := by decide +kernel
theorem calc0022 : cert 22 = 1461501637330902918172051398619626226668040880128 := by decide +kernel
theorem calc0023 : cert 23 = 0 := by decide +kernel
theorem calc0024 : cert 24 = 1461501637330902918201781062196875239738182729728 := by decide +kernel
theorem calc0025 : cert 25 = 0 := by decide +kernel
theorem calc0026 : cert 26 = 1461501637330902918193498426975109955715072000000 := by decide +kernel
theorem calc0027 : cert 27 = 1461501637330902918147367332386591792856171544576 := by decide +kernel
theorem calc0028 : cert 28 = 1461501637330902918201847555846000432843979751424 := by decide +kernel
theorem calc0029 : cert 29 = 0 := by decide +kernel
theorem calc0030 : cert 30 = 27302124439342126727688093696 := by decide +kernel
theorem calc0031 : cert 31 = 1461501637330902918185406684581377619743920357376 := by decide +kernel
theorem calc0034 : cert 34 = 3525661972264856471432331264 := by decide +kernel

end Chir
