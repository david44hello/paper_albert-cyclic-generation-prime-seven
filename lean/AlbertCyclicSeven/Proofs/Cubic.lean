-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! The trace-zero triple and its cyclic rotations. -/

@[expose] public section
namespace AlbertCyclicSeven

variable {L : Type*} [Field L]

/-- The cyclic parameter of a trace-zero triple. -/
noncomputable def cubicParam (u v : L) : L := (u - v) / (u + v)

theorem cubicParam_eq {u v w : L} (hs : u + v + w = 0) :
    cubicParam u v = (v - u) / w := by
  unfold cubicParam
  rw [eq_neg_of_add_eq_zero_left hs, div_neg, ← neg_div, neg_sub]

theorem cubicParam_parts {u v w : L} (hs : u + v + w = 0) (hw : w ≠ 0) :
    cubicParam u v - 1 = 2 * v / w ∧
    cubicParam u v + 1 = -(2 * u) / w ∧
    cubicParam u v - 3 = 2 * (v - w) / w ∧
    cubicParam u v + 3 = 2 * (w - u) / w := by
  rw [cubicParam_eq hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · linear_combination -hs
  · linear_combination hs
  · linear_combination -hs
  · linear_combination hs

/-- The exclusions and the two ratios used in the symbol calculation. -/
theorem cubicParam_ratios {u v w : L} (h2 : (2 : L) ≠ 0) (hs : u + v + w = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    let b := cubicParam u v
    b ≠ 0 ∧ b - 1 ≠ 0 ∧ b + 1 ≠ 0 ∧ b - 3 ≠ 0 ∧ b + 3 ≠ 0 ∧
    (b - 1) / (b + 1) = -(v / u) ∧ (b - 3) / (b + 3) = (v - w) / (w - u) := by
  obtain ⟨hm, hp, hm', hp'⟩ := cubicParam_parts hs hw
  dsimp only
  rw [hm, hp, hm', hp', cubicParam_eq hs]
  refine ⟨div_ne_zero (sub_ne_zero.mpr huv.symm) hw,
    div_ne_zero (mul_ne_zero h2 hv) hw, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero h2 hu)) hw,
    div_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr hvw)) hw,
    div_ne_zero (mul_ne_zero h2 (sub_ne_zero.mpr hwu)) hw, ?_, ?_⟩
  · field_simp
  · field_simp [sub_ne_zero.mpr hwu]

/-- The three elementary symmetric expressions. The proof permits repeated
parameters, including in characteristic three. -/
theorem cubicParam_symmetric {u v w : L} (hs : u + v + w = 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    let b := cubicParam u v
    let b' := cubicParam v w
    let b'' := cubicParam w u
    let T := b + b' + b''
    b * b' + b' * b'' + b'' * b = -9 ∧
    b * b' * b'' = -T ∧ b * (b ^ 2 - 9) = T * (b ^ 2 - 1) := by
  have hs' : v + w + u = 0 := by linear_combination hs
  have hs'' : w + u + v = 0 := by linear_combination hs
  dsimp only
  have he : w = -(u + v) := eq_neg_of_add_eq_zero_right hs
  have hp : cubicParam u v * cubicParam v w + cubicParam v w * cubicParam w u +
      cubicParam w u * cubicParam u v = -9 := by
    rw [cubicParam_eq hs, cubicParam_eq hs', cubicParam_eq hs'']
    field_simp
    rw [he]
    ring
  have hq : cubicParam u v * cubicParam v w * cubicParam w u =
      -(cubicParam u v + cubicParam v w + cubicParam w u) := by
    rw [cubicParam_eq hs, cubicParam_eq hs', cubicParam_eq hs'']
    field_simp
    ring
  refine ⟨hp, hq, ?_⟩
  linear_combination hq - cubicParam u v * hp

end AlbertCyclicSeven
