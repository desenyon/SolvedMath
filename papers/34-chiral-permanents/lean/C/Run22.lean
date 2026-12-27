module
public import C.Data

@[expose] public section
namespace Chir
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem calc0607 : cert 607 = 1461501637330902918203638990526058785660496510976 := by decide +kernel
theorem calc0614 : cert 614 = 0 := by decide +kernel
theorem calc0615 : cert 615 = 10593986299982826985073147904 := by decide +kernel
theorem calc0616 : cert 616 = 0 := by decide +kernel
theorem calc0617 : cert 617 = 1461501637330902918063506113044328636511030345728 := by decide +kernel
theorem calc0618 : cert 618 = 6883138906097436194255142912 := by decide +kernel
theorem calc0619 : cert 619 = 3054062658889173206147530752 := by decide +kernel
theorem calc0620 : cert 620 = 0 := by decide +kernel
theorem calc0621 : cert 621 = 1461501637330902918182115700653727600010516758528 := by decide +kernel
theorem calc0622 : cert 622 = 22564646194115681975128817664 := by decide +kernel
theorem calc0623 : cert 623 = 1461501637330902918199424899152299047182848229376 := by decide +kernel
theorem calc0631 : cert 631 = 126695519163747034390855680000 := by decide +kernel
theorem calc0632 : cert 632 = 9560199501567549857001897984 := by decide +kernel
theorem calc0633 : cert 633 = 556338930400737382220431360000 := by decide +kernel
theorem calc0634 : cert 634 = 2859140721103403542124691456 := by decide +kernel
theorem calc0635 : cert 635 = 0 := by decide +kernel

end Chir
