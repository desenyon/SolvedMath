import SignedRows

/-! The fixed edge and ordering implications used in the two traces. -/
namespace Triangle.Strict.Tenth
namespace Wide

variable (b : Wide)

theorem pin0 : ¬b.arc 0 1 → False :=
  fun h => h b.out1

theorem pin1 : ¬b.arc 0 2 → False :=
  fun h => h b.out2

theorem pin2 : ¬b.arc 0 3 → False :=
  fun h => h b.out3

theorem pin3 : ¬b.arc 0 4 → False :=
  fun h => h b.out4

theorem pin4 : ¬b.arc 8 0 → False :=
  fun h => h b.in8

theorem pin5 : ¬b.arc 9 0 → False :=
  fun h => h b.in9

theorem pin7 : b.arc 0 6 → False :=
  (mem_neutral.mp b.n6).2.1

theorem pin6 : b.arc 6 0 → False :=
  (mem_neutral.mp b.n6).2.2

theorem pin9 : b.arc 0 7 → False :=
  (mem_neutral.mp b.n7).2.1

theorem pin8 : b.arc 7 0 → False :=
  (mem_neutral.mp b.n7).2.2

theorem pin10 : b.arc 2 1 → False :=
  b.s21

theorem pin11 : b.arc 3 1 → False :=
  b.s31

theorem pin12 : b.arc 3 2 → False :=
  b.s32

theorem pin13 : b.arc 4 2 → False :=
  b.s42

theorem pin14 : b.arc 4 3 → False :=
  b.s43

theorem pin15 : b.arc 7 6 → False :=
  b.s76

theorem pin16 : b.arc 9 8 → False :=
  b.s98

theorem pin17 : b.arc 4 1 → ¬b.arc 1 2 → False :=
  fun e h => h (b.cycle e).1

theorem pin18 : b.arc 4 1 → ¬b.arc 2 3 → False :=
  fun e h => h (b.cycle e).2.1

theorem pin19 : b.arc 4 1 → ¬b.arc 3 4 → False :=
  fun e h => h (b.cycle e).2.2

theorem pin20 : b.arc 5 0 → b.arc 5 8 → False :=
  fun e => (b.lastIn e).1

theorem pin21 : b.arc 5 0 → b.arc 5 9 → False :=
  fun e => (b.lastIn e).2

theorem pin22 : ¬b.arc 0 5 → ¬b.arc 5 0 → b.arc 5 6 → False :=
  fun e h => (b.lastN e h).1

theorem pin23 : ¬b.arc 0 5 → ¬b.arc 5 0 → b.arc 5 7 → False :=
  fun e h => (b.lastN e h).2

end Wide

namespace Thin

variable (b : Thin)

theorem pin0 : ¬b.arc 0 1 → False :=
  fun h => h b.single.edge

theorem pin1 : ¬b.arc 1 2 → False :=
  fun h => h b.out2

theorem pin2 : ¬b.arc 1 3 → False :=
  fun h => h b.out3

theorem pin3 : ¬b.arc 1 4 → False :=
  fun h => h b.out4

theorem pin4 : ¬b.arc 1 5 → False :=
  fun h => h b.out5

theorem pin5 : ¬b.arc 6 0 → False :=
  fun h => h b.in6

theorem pin6 : ¬b.arc 7 0 → False :=
  fun h => h b.in7

theorem pin7 : ¬b.arc 8 0 → False :=
  fun h => h b.in8

theorem pin8 : ¬b.arc 9 0 → False :=
  fun h => h b.in9

theorem pin9 : b.arc 0 2 → False :=
  fun e => (by decide : (2:ℕ) ≠ 1) (b.inj (by decide) (by decide) ((b.single _).mp e))

theorem pin11 : b.arc 0 3 → False :=
  fun e => (by decide : (3:ℕ) ≠ 1) (b.inj (by decide) (by decide) ((b.single _).mp e))

theorem pin13 : b.arc 0 4 → False :=
  fun e => (by decide : (4:ℕ) ≠ 1) (b.inj (by decide) (by decide) ((b.single _).mp e))

theorem pin15 : b.arc 0 5 → False :=
  fun e => (by decide : (5:ℕ) ≠ 1) (b.inj (by decide) (by decide) ((b.single _).mp e))

theorem pin33 : ¬b.arc 6 2 → False :=
  fun h => h b.cross

theorem pin34 : ¬b.arc 2 3 → False :=
  fun h => h b.step1

theorem pin35 : ¬b.arc 3 4 → False :=
  fun h => h b.step2

theorem pin36 : b.arc 8 7 → False :=
  b.s87

theorem pin37 : b.arc 9 7 → False :=
  b.s97

theorem pin38 : b.arc 9 8 → False :=
  b.s98

end Thin
end Triangle.Strict.Tenth
