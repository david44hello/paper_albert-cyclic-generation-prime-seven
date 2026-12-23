-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.MilnorK2
public import AlbertCyclicSeven.Proofs.Symbol
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! From the tensor presentation to the symbol identities over the integers. -/

@[expose] public section
namespace AlbertCyclicSeven

open TensorProduct

variable {L A : Type*} [Field L] [AddCommGroup A]

theorem symbol_mul (x y z : Lˣ) : symbol (x * y) z = symbol x z + symbol y z := by
  unfold symbol
  rw [show Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y from rfl,
    add_tmul, QuotientAddGroup.mk_add]

theorem symbol_mul_right (x y z : Lˣ) : symbol z (x * y) = symbol z x + symbol z y := by
  unfold symbol
  rw [show Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y from rfl,
    tmul_add, QuotientAddGroup.mk_add]

theorem symbol_stein (x y : Lˣ) (h : (x : L) + y = 1) : symbol x y = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨x, y, h, rfl⟩

/-- Testing all symbols suffices for an additive homomorphism out of the quotient. -/
theorem symbol_ext (φ : MilnorK2 L →+ A) (h : ∀ x y, φ (symbol x y) = 0)
    (z : MilnorK2 L) : φ z = 0 := by
  induction z using QuotientAddGroup.induction_on with
  | _ z =>
    induction z using TensorProduct.inductionOn with
    | tmul x y => exact h x.toMul y.toMul
    | add x y hx hy => rw [QuotientAddGroup.mk_add, map_add, hx, hy, zero_add]

/-- The symbol on units extended by zero. The extension lets the zero cases
be stated without auxiliary nonvanishing arguments. -/
noncomputable def sym0 (x y : L) : MilnorK2 L :=
  open Classical in
  if hx : x ≠ 0 then
    if hy : y ≠ 0 then symbol (Units.mk0 x hx) (Units.mk0 y hy) else 0
  else 0

theorem sym0_units (x y : Lˣ) : sym0 (x : L) (y : L) = symbol x y := by
  unfold sym0
  rw [dite_eq_left x.ne_zero, dite_eq_left y.ne_zero]
  exact congrArg₂ symbol (Units.ext rfl) (Units.ext rfl)

theorem sym0_zero (x : L) : sym0 0 x = 0 := by simp [sym0]
theorem sym0_zero_right (x : L) : sym0 x 0 = 0 := by simp [sym0]

theorem sym0_mul {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (z : L) :
    sym0 (x * y) z = sym0 x z + sym0 y z := by
  by_cases hz : z = 0
  · rw [hz, sym0_zero_right, sym0_zero_right, sym0_zero_right, zero_add]
  simpa only [← sym0_units, Units.val_mul, Units.val_mk0] using
    symbol_mul (Units.mk0 x hx) (Units.mk0 y hy) (Units.mk0 z hz)

theorem sym0_mul_right {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (z : L) :
    sym0 z (x * y) = sym0 z x + sym0 z y := by
  by_cases hz : z = 0
  · rw [hz, sym0_zero, sym0_zero, sym0_zero, zero_add]
  simpa only [← sym0_units, Units.val_mul, Units.val_mk0] using
    symbol_mul_right (Units.mk0 x hx) (Units.mk0 y hy) (Units.mk0 z hz)

theorem sym0_stein (x : L) : sym0 x (1 - x) = 0 := by
  by_cases hx : x = 0
  · rw [hx, sym0_zero]
  by_cases hy : 1 - x = 0
  · rw [hy, sym0_zero_right]
  rw [sym0, dite_eq_left hx, dite_eq_left hy]
  exact symbol_stein _ _ (by simp)

theorem sym0_one (x : L) : sym0 1 x = 0 := by
  have h := sym0_mul one_ne_zero one_ne_zero x
  rw [one_mul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem sym0_diag (x : L) : sym0 x x = sym0 x (-1) := by
  by_cases hx : x = 0
  · rw [hx, sym0_zero, sym0_zero]
  by_cases h1 : x = 1
  · rw [h1, sym0_one, sym0_one]
  have hi := inv_ne_zero hx
  have hin : 1 - x⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp h1))
  have h := sym0_mul hx hi (1 - x⁻¹)
  rw [mul_inv_cancel₀ hx, sym0_one, sym0_stein, add_zero] at h
  have he : x * (1 - x⁻¹) = (-1) * (1 - x) := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx, neg_one_mul, neg_sub]
  have eq := congrArg (sym0 x) he
  rw [sym0_mul_right hx hin, h.symm, add_zero,
    sym0_mul_right (neg_ne_zero.mpr one_ne_zero) (sub_ne_zero.mpr (Ne.symm h1)),
    sym0_stein, add_zero] at eq
  exact eq

theorem sym0_skew (x y : L) : sym0 x y = -sym0 y x := by
  by_cases hx : x = 0
  · rw [hx, sym0_zero, sym0_zero_right, neg_zero]
  by_cases hy : y = 0
  · rw [hy, sym0_zero, sym0_zero_right, neg_zero]
  have h := sym0_diag (x * y)
  rw [sym0_mul hx hy, sym0_mul_right hx hy, sym0_mul_right hx hy, sym0_mul hx hy,
    sym0_diag x, sym0_diag y, add_assoc, ← add_assoc (sym0 x y)] at h
  exact eq_neg_iff_add_eq_zero.mpr (add_right_cancel ((add_left_cancel h).trans (zero_add _).symm))

theorem sym0_isSymbol (φ : MilnorK2 L →+ A) : IsSymbol (fun x y => φ (sym0 x y)) where
  mul hx hy z := by rw [sym0_mul hx hy, map_add]
  skew x y := by rw [sym0_skew, map_neg]
  stein x := by rw [sym0_stein, map_zero]
  diag x := by rw [sym0_diag]
  zero x := by rw [sym0_zero, map_zero]

end AlbertCyclicSeven
