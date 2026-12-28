module
public import N.Verify

@[expose] public section
namespace Stars
open Finset

namespace L
def cols : Array (Bool) := #[
    true, false, false, false, false, true, true, true,
    false, true, false, false, false, true, false, true,
    true, true, false, true, true, false, false, true,
    false, true, true, false, false, true, false, true,
    true, false, false, true, false, true, true, false,
    false, true, false, true, true, false, false, true,
    false, true, true, false, false, true, false, true,
    true, false, false, true, false, true, true, false,
    false, true, false, true, true, false, false, true,
    false, true, true, false, false, true, false, true,
    false, true, false, true, false, true, false, true,
    false, true, false, true, false, true, false, true,
    false, true, false, true]
def rev : Array (Bool) := #[
    false, false, false, false, false, true, true, true,
    true, true, false, false, false, false, false, true,
    true, true, true, true, true, true, true, true,
    false, true, true, true, true, true, false, true,
    true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true,
    false, true, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true,
    false, true, false, true, true, true, false, true,
    false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true,
    true, true, true, true]
def depth : Array (ℕ) := #[
    2, 6, 5, 4, 3, 2, 4, 3,
    3, 2, 4, 3, 3, 2, 4, 3,
    3, 5, 7, 6, 6, 2, 4, 3,
    3, 1, 3, 2, 2, 1, 3, 2,
    2, 1, 3, 2, 2, 1, 3, 2,
    2, 1, 3, 2, 2, 0, 0, 4,
    3, 3, 3, 3, 5, 6, 7, 8,
    4, 5, 6, 7, 4, 5, 6, 7,
    3, 4, 5, 6, 4, 5, 6, 7,
    2, 1, 2, 3, 2, 1, 2, 3,
    2, 1, 2, 3, 2, 1, 2, 3,
    2, 1, 2, 3, 0, 0]
def inverse : Array (E) := #[
    18, 1, 2, 3, 4, 10, 24, 21,
    22, 11, 30, 27, 28, 12, 36, 33,
    34, 8, 42, 39, 40, 14, 48, 45,
    46, 90, 54, 51, 52, 92, 60, 57,
    58, 94, 66, 63, 64, 96, 72, 69,
    70, 98, 78, 75, 76, 0, 0, 0,
    19, 15, 16, 17, 5, 20, 23, 25,
    6, 26, 29, 31, 7, 32, 35, 37,
    13, 38, 41, 43, 9, 44, 47, 49,
    50, 91, 53, 55, 56, 93, 59, 61,
    62, 95, 65, 67, 68, 97, 71, 73,
    74, 99, 77, 79, 0, 0]

def f (e : E) := cols[e.val]?.getD false
def r (e : E) := rev[e.val]?.getD false
def index (b : Bool) (v : V) := (if b then 47 else 0) + v.val
def h (b : Bool) (v : V) := depth[index b v]?.getD 0
def back (b : Bool) (v : V) := inverse[index b v]?.getD 0

theorem size : (keep G s).card = 90 := by decide +kernel

theorem trees : Trees G s := verify s f r h back size (by decide +kernel)
