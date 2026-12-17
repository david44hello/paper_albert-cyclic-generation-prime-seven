-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Symbol
public import AlbertCyclicSeven.Proofs.Cubic

/-! Expansion at opposite pairs of roots. Products are cross-multiplied, so
the specialization in characteristic three needs no division by a pole. -/

public section
namespace AlbertCyclicSeven.Relative

variable {L A : Type*} [Field L] [AddCommGroup A]
  {F : Subfield L} {S : L → L → A} (s : Relative F S)

private theorem outside {i t a : L} (hi : i ∉ F) (ht : t ∈ F)
    (ha : a ∈ F) (ha0 : a ≠ 0) : t - i * a ≠ 0 := by
  intro he
  exact hi (((div_eq_iff ha0).mpr (sub_eq_zero.mp he)) ▸ F.div_mem ht ha)

include s

theorem linearFactor {t z c : L}
    (htz : t ≠ z) (ht : t - c ≠ 0) (hz : z - c ≠ 0) :
    S (t - z) (z - c) = S (t - c) (z - c) + S (t - z) (t - c) := by
  have he := s.toIsSymbol.factor (s.base (F.neg_mem F.one_mem)) ht hz
    (fun h => htz (sub_left_injective h))
  rw [sub_sub_sub_cancel_right, s.toIsSymbol.div_right ht hz, s.skew (z - c)] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  abel

theorem oppositeFactors {i t b a : L} (hi : i ∉ F) (hi2 : i ^ 2 ∈ F)
    (ht : t ∈ F) (ht0 : t ≠ 0) (ha : a ∈ F) (htz : t ≠ i * b)
    (hm : b - a ≠ 0) (hp : b + a ≠ 0) :
    S (t - i * b) ((i * b - i * a) * (i * b + i * a)) =
      S (t / a - i) ((b - a) / (b + a)) := by
  have hi0 : i ≠ 0 := fun h => hi (h.symm ▸ F.zero_mem)
  have h1 : i * b - i * a ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hi0 hm
  have h2 : i * b + i * a ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hi0 hp
  have ht1 : t - i * a ≠ 0 := by
    by_cases ha0 : a = 0
    · simpa [ha0] using ht0
    exact outside hi ht ha ha0
  have ht2 : t + i * a ≠ 0 := by
    by_cases ha0 : a = 0
    · simpa [ha0] using ht0
    simpa only [mul_neg, sub_neg_eq_add] using
      outside hi ht (F.neg_mem ha) (neg_ne_zero.mpr ha0)
  have hplus := s.linearFactor (c := -(i * a)) htz
    (by rwa [sub_neg_eq_add]) (by rwa [sub_neg_eq_add])
  rw [sub_neg_eq_add, sub_neg_eq_add] at hplus
  have hn : S (t - i * b) ((t - i * a) * (t + i * a)) = 0 := by
    rw [mul_comm (t - i * a), ← sq_sub_sq, mul_pow]
    exact s.right (F.sub_mem (F.pow_mem ht 2) (F.mul_mem hi2 (F.pow_mem ha 2))) _
  rw [s.toIsSymbol.mul_right ht1 ht2] at hn
  rw [s.toIsSymbol.mul_right h1 h2, s.linearFactor htz ht1 h1, hplus,
    add_add_add_comm, hn, add_zero]
  by_cases ha0 : a = 0
  · rw [ha0, mul_zero, sub_zero, add_zero, s.base ht, s.base ht, zero_add, div_zero,
      zero_sub, s.neg, s.drop hi2]
  have hta : t / a ∈ F := F.div_mem ht ha
  have hm' : t / a - i ≠ 0 := sub_ne_zero.mpr (by rintro rfl; contradiction)
  have hp' : t / a + i ≠ 0 := fun e => hi
    ((eq_neg_of_add_eq_zero_right e).symm ▸ F.neg_mem hta)
  have hm'' : t - i * a = (t / a - i) * a := by rw [sub_mul, div_mul_cancel₀ _ ha0]
  have hp'' : t + i * a = (t / a + i) * a := by rw [add_mul, div_mul_cancel₀ _ ha0]
  have hdrop (z : L) : S z i = 0 := by rw [s.skew, s.drop hi2, neg_zero]
  rw [hm'', hp'', ← mul_sub, ← mul_add, s.mul hm' ha0, s.mul hp' ha0, s.base ha,
    s.base ha, add_zero, add_zero, s.toIsSymbol.mul_right hi0 hm, hdrop, zero_add,
    s.toIsSymbol.mul_right hi0 hp, hdrop, zero_add, s.sign hi hi2 hta,
    s.toIsSymbol.div_right hm hp, sub_eq_add_neg _ (S _ _)]

/-- The symbol relation, including the zero-parameter case. In characteristic
three the second first-entry parameter is zero by totalized division. -/
theorem factorRelation {i t b T : L} (hi : i ∉ F) (hi2 : i ^ 2 ∈ F)
    (ht : t ∈ F) (htz : t ≠ i * b) (hT : T ∈ F) (hb : b ≠ 0)
    (hm : b - 1 ≠ 0) (hp : b + 1 ≠ 0) (hm' : b - 3 ≠ 0) (hp' : b + 3 ≠ 0)
    (he : b * (b ^ 2 - 9) = T * (b ^ 2 - 1)) :
    S (t - i) ((b - 1) / (b + 1)) = S (t / 3 - i) ((b - 3) / (b + 3)) := by
  by_cases ht0 : t = 0
  · rw [ht0, zero_div, zero_sub, s.neg, s.neg, s.drop hi2, s.drop hi2]
  have hi0 : i ≠ 0 := fun h => hi (h.symm ▸ F.zero_mem)
  have hz := mul_ne_zero hi0 hb
  have hz' := s.linearFactor (c := 0) htz (by simpa only [sub_zero] using ht0) (by simpa only [sub_zero] using hz)
  simp only [sub_zero, s.base ht, s.right ht, add_zero] at hz'
  have h1 := s.oppositeFactors hi hi2 ht ht0 F.one_mem htz hm hp
  rw [div_one] at h1
  have h3 := s.oppositeFactors hi hi2 ht ht0 (show (3 : L) ∈ F from ofNat_mem F 3) htz hm' hp'
  rw [← h1, ← h3]
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, zero_mul, show b ^ 2 - 9 = (b - 3) * (b + 3) by ring] at he
    exact mul_ne_zero hb (mul_ne_zero hm' hp') he
  have hn (a : L) (hm₁ : b - a ≠ 0) (hp₁ : b + a ≠ 0) :
      (i * b - i * a) * (i * b + i * a) ≠ 0 := by
    rw [← mul_sub, ← mul_add]
    exact mul_ne_zero (mul_ne_zero hi0 hm₁) (mul_ne_zero hi0 hp₁)
  have hc : (i * T) * ((i * b - i * 1) * (i * b + i * 1)) =
      (i * b) * ((i * b - i * 3) * (i * b + i * 3)) := by
    linear_combination -i ^ 3 * he
  have hc' := congrArg (S (t - i * b)) hc
  rw [s.toIsSymbol.mul_right (mul_ne_zero hi0 hT0) (hn 1 hm hp),
    s.toIsSymbol.mul_right hz (hn 3 hm' hp'), s.toIsSymbol.mul_right hi0 hT0, s.right hT,
    s.skew _ i, s.drop hi2, neg_zero, hz', zero_add, zero_add, zero_add] at hc'
  exact hc'

end AlbertCyclicSeven.Relative
