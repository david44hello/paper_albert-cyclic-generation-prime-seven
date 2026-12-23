-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Symbol calculus. A symbol is extended by zero off the units. -/

public section
namespace AlbertCyclicSeven

variable {L A : Type*} [Field L] [AddCommGroup A]

/-- The identities used for an additive Steinberg symbol. -/
structure IsSymbol (S : L → L → A) : Prop where
  mul : ∀ {x y : L}, x ≠ 0 → y ≠ 0 → ∀ z, S (x * y) z = S x z + S y z
  skew : ∀ x y, S x y = -S y x
  stein : ∀ x, S x (1 - x) = 0
  diag : ∀ x, S x x = S x (-1)
  zero : ∀ y, S 0 y = 0

namespace IsSymbol
variable {S : L → L → A} (s : IsSymbol S)
include s

theorem mul_right {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (z : L) :
    S z (x * y) = S z x + S z y := by
  rw [s.skew, s.mul hx hy, s.skew x, s.skew y]
  abel

theorem div {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (z : L) :
    S (x / y) z = S x z - S y z := by
  rw [eq_sub_iff_add_eq, ← s.mul (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem div_right {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (z : L) :
    S z (x / y) = S z x - S z y := by
  rw [s.skew, s.div hx hy, s.skew x, s.skew y]
  abel

theorem zero_right (x : L) : S x 0 = 0 := by
  rw [s.skew, s.zero, neg_zero]

/-- The Steinberg cancellation for one linear factor in the rational function. -/
theorem factor (hm : ∀ z, S (-1) z = 0) {x y : L}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    S (x - y) (x / y) = S y x := by
  have hq : 1 - x / y ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact hne (by simpa using (div_eq_iff hy).mp he.symm)
  have hq' : S (1 - x / y) (x / y) = 0 := by rw [s.skew, s.stein, neg_zero]
  have he : x - y = (-1) * (1 - x / y) * y := by field_simp; ring
  have hd : S y y = 0 := by rw [s.diag, s.skew, hm, neg_zero]
  rw [he, s.mul (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hq) hy,
    s.mul (neg_ne_zero.mpr one_ne_zero) hq, hm, hq', s.div_right hx hy,
    hd, zero_add, zero_add, sub_zero]

end IsSymbol

/-- Symbol identities in the quotient by symbols with a ground field entry. -/
structure Relative (F : Subfield L) (S : L → L → A) : Prop extends IsSymbol S where
  base : ∀ {x}, x ∈ F → ∀ y, S x y = 0
  two : ∀ a : A, a + a = 0 → a = 0

namespace Relative
variable {F : Subfield L} {S : L → L → A} (s : Relative F S)
include s

theorem right {x : L} (hx : x ∈ F) (y : L) : S y x = 0 := by
  rw [s.skew, s.base hx, neg_zero]

theorem neg (x y : L) : S (-x) y = S x y := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  rw [← neg_one_mul x, s.toIsSymbol.mul (neg_ne_zero.mpr one_ne_zero) hx,
    s.base (F.neg_mem F.one_mem), zero_add]

theorem drop {i : L} (hi : i ^ 2 ∈ F) (y : L) : S i y = 0 := by
  by_cases h : i = 0
  · rw [h, s.zero]
  apply s.two
  rw [← s.mul h h, ← sq, s.base hi]

theorem sign {i t : L} (hi : i ∉ F) (hi2 : i ^ 2 ∈ F)
    (ht : t ∈ F) (y : L) : S (t + i) y = -S (t - i) y := by
  have hm : t - i ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have hp : t + i ≠ 0 := by
    intro he
    exact hi ((eq_neg_of_add_eq_zero_right he).symm ▸ F.neg_mem ht)
  rw [eq_neg_iff_add_eq_zero, ← s.mul hp hm, ← sq_sub_sq, s.base (F.sub_mem (F.pow_mem ht 2) hi2)]

end Relative
end AlbertCyclicSeven
