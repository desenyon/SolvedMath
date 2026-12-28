module
public import N.Verify

@[expose] public section
namespace Stars
open Finset

namespace R
def cols : Array (Bool) := #[
    true, false, false, false, false, false, true, true,
    true, true, true, false, false, false, false, false,
    true, true, true, true, true, false, false, true,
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
    false, false, false, false, false, false, false, false,
    false, false, true, true, true, true, true, false,
    false, false, false, false, false, true, true, true,
    false, true, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true,
    true, true, false, true, false, true, true, true,
    false, true, true, true, true, true, false, true,
    true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true,
    false, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true,
    true, true, false, false, false, false, false, false,
    false, false, false, false]
def depth : Array (ℕ) := #[
    2, 6, 5, 4, 3, 1, 3, 2,
    2, 1, 3, 2, 2, 1, 3, 2,
    2, 1, 3, 2, 2, 1, 3, 2,
    2, 6, 8, 7, 7, 2, 4, 3,
    3, 2, 4, 3, 3, 2, 4, 3,
    3, 2, 4, 3, 3, 0, 0, 4,
    3, 3, 3, 3, 2, 1, 2, 3,
    2, 1, 2, 3, 2, 1, 2, 3,
    2, 1, 2, 3, 2, 1, 2, 3,
    3, 4, 5, 6, 4, 5, 6, 7,
    4, 5, 6, 7, 5, 6, 7, 8,
    4, 5, 6, 7, 0, 0]
def inverse : Array (E) := #[
    5, 1, 2, 3, 4, 80, 24, 21,
    22, 82, 30, 27, 28, 84, 36, 33,
    34, 86, 42, 39, 40, 88, 48, 45,
    46, 15, 54, 51, 52, 11, 60, 57,
    58, 12, 66, 63, 64, 13, 72, 69,
    70, 14, 78, 75, 76, 0, 0, 0,
    6, 7, 8, 9, 20, 81, 23, 25,
    26, 83, 29, 31, 32, 85, 35, 37,
    38, 87, 41, 43, 44, 89, 47, 49,
    10, 50, 53, 55, 16, 56, 59, 61,
    17, 62, 65, 67, 18, 68, 71, 73,
    19, 74, 77, 79, 0, 0]

def f (e : E) := cols[e.val]?.getD false
def r (e : E) := rev[e.val]?.getD false
def index (b : Bool) (v : V) := (if b then 47 else 0) + v.val
def h (b : Bool) (v : V) := depth[index b v]?.getD 0
def back (b : Bool) (v : V) := inverse[index b v]?.getD 0

theorem size : (keep G t).card = 90 := by decide +kernel

theorem trees : Trees G t := verify t f r h back size (by decide +kernel)
