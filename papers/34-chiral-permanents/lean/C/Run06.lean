module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0124 : cert 124 = 1461501637330902918177470725512096840198488326144 := by decide +kernel
theorem calc0125 : cert 125 = 145918747925812994144993280000 := by decide +kernel
theorem calc0126 : cert 126 = 28485171003003876682309304320 := by decide +kernel
theorem calc0127 : cert 127 = 1461501637330902918153038911096599079632530046976 := by decide +kernel
theorem calc0136 : cert 136 = 12024292173410928787030278144 := by decide +kernel
theorem calc0137 : cert 137 = 71469016471073225174723592192 := by decide +kernel
theorem calc0138 : cert 138 = 8912279349583256976957112320 := by decide +kernel
theorem calc0139 : cert 139 = 52980070052221048162363637760 := by decide +kernel
theorem calc0140 : cert 140 = 26065486400607413560997314560 := by decide +kernel
theorem calc0141 : cert 141 = 41908880794166180424078852096 := by decide +kernel
theorem calc0142 : cert 142 = 1461501637330902918175654131758040659403326095360 := by decide +kernel
theorem calc0143 : cert 143 = 19808027141613840794134773760 := by decide +kernel
theorem calc0153 : cert 153 = 1806844303633162014828789760000 := by decide +kernel
theorem calc0154 : cert 154 = 256892144337204482313572843520 := by decide +kernel
theorem calc0155 : cert 155 = 1621807691001109035142348800000 := by decide +kernel
theorem calc0156 : cert 156 = 1461501637330902918164644491383089643067862417408 := by decide +kernel

end Chir
