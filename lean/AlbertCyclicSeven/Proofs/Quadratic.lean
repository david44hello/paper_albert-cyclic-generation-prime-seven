-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.SmallDegree
public import AlbertCyclicSeven.Proofs.Setting
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Reduction to pairs of entries from the quadratic and cubic subfields. -/

public section
namespace AlbertCyclicSeven

variable {F L A : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup A]

namespace SexticSetting

variable (q : SexticSetting F L)

theorem outside : q.i ∉ (algebraMap F L).fieldRange := by
  rintro ⟨a, ha⟩
  exact q.i_not_mem (ha ▸ q.M.algebraMap_mem a)

theorem degreeOver (h6 : Module.finrank F L = 6) (K : IntermediateField F L)
    (hk : Module.finrank F K ≠ 1) : Module.finrank K L ≤ 3 := by
  have e := Module.finrank_mul_finrank F K L
  rw [h6] at e
  have hn : Module.finrank F K ≠ 0 := by intro h; rw [h, zero_mul] at e; contradiction
  have h2 : 2 ≤ Module.finrank F K := by omega
  have he := Nat.mul_le_mul_right (Module.finrank K L) h2
  omega

theorem norm_mem {a b : L} (ha : a ∈ (algebraMap F L).fieldRange)
    (hb : b ∈ (algebraMap F L).fieldRange) :
    (a + b * q.i) * (a - b * q.i) ∈ (algebraMap F L).fieldRange := by
  rw [← sq_sub_sq, mul_pow, q.i_sq]
  exact sub_mem (pow_mem ha 2) (mul_mem (pow_mem hb 2) ⟨q.d, rfl⟩)

theorem conj {a b : L} (ha : a ∈ (algebraMap F L).fieldRange)
    (hb : b ∈ (algebraMap F L).fieldRange) : q.τ (a + b * q.i) = a - b * q.i := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  rw [map_add, map_mul, q.τ.commutes, q.τ.commutes, q.τ_i, mul_neg, sub_eq_add_neg]

theorem affineForm {x : L} (hx : x ∈ IntermediateField.adjoin F {q.i}) :
    ∃ a ∈ (algebraMap F L).fieldRange, ∃ b ∈ (algebraMap F L).fieldRange,
      x = a + b * q.i := by
  let K := (algebraMap F L).fieldRange
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0, K.zero_mem, 1, K.one_mem, by ring⟩
  | algebraMap x => exact ⟨_, ⟨x, rfl⟩, 0, K.zero_mem, by ring⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h₁
    obtain ⟨c, hc, d, hd, rfl⟩ := h₂
    exact ⟨a + c, K.add_mem ha hc, b + d, K.add_mem hb hd, by ring⟩
  | inv x _ h =>
    by_cases h0 : x = 0
    · exact ⟨0, K.zero_mem, 0, K.zero_mem, by simp [h0]⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    have hc := (map_ne_zero_iff _ q.τ.injective).mpr h0
    rw [q.conj ha hb] at hc
    have hn := q.norm_mem ha hb
    refine ⟨_, K.div_mem ha hn, _, K.div_mem (K.neg_mem hb) hn, ?_⟩
    rw [div_mul_eq_mul_div, ← add_div, neg_mul, ← sub_eq_add_neg,
      mul_comm (a + b * q.i), div_mul_eq_div_div, div_self hc, one_div]
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h₁
    obtain ⟨c, hc, d, hd, rfl⟩ := h₂
    have hi2 : q.i ^ 2 ∈ K := ⟨q.d, q.i_sq.symm⟩
    exact ⟨_, K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) hi2),
      _, K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc), by ring⟩

end SexticSetting
namespace Relative

variable {S : L → L → A} (s : Relative (algebraMap F L).fieldRange S)
  (q : SexticSetting F L) (h6 : Module.finrank F L = 6)

include s

theorem cubicZero (x y : q.M) :
    S (algebraMap q.M L x) (algebraMap q.M L y) = 0 := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F q.M by
    rw [q.finrank_M]; decide)
  refine (s.toIsSymbol.comp (algebraMap q.M L)).small (le_of_eq q.finrank_M) ?_ x y
  intro a z
  rw [← IsScalarTower.algebraMap_apply]
  exact s.base ⟨a, rfl⟩ _

include h6 in
theorem conjugate (x y : L) : S x y + S (q.τ x) (q.τ y) = 0 := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F L by omega)
  have hdeg := SexticSetting.degreeOver h6 q.M (by rw [q.finrank_M]; decide)
  let := FiniteDimensional.right F q.M L
  have pair := s.toIsSymbol.add (s.toIsSymbol.comp q.τ.toRingEquiv.toRingHom)
  refine pair.small hdeg ?_ x y
  intro a z
  change S (a : L) z + S (q.τ (a : L)) (q.τ z) = 0
  rw [q.τ_fix]
  by_cases hz : z = 0
  · rw [hz, map_zero, s.toIsSymbol.zero_right, zero_add]
  rw [← s.toIsSymbol.mul_right hz ((map_ne_zero_iff _ q.τ.injective).mpr hz)]
  exact s.cubicZero q a ⟨_, q.mul_τ_mem z⟩

theorem quadraticCubic
    (h : ∀ (t : F) (m : q.M), S (algebraMap F L t - q.i) (m : L) = 0)
    {x : L} (hx : x ∈ IntermediateField.adjoin F {q.i}) (m : q.M) :
    S x (m : L) = 0 := by
  let K := (algebraMap F L).fieldRange
  obtain ⟨a, ha, b, hb, rfl⟩ := q.affineForm hx
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul, add_zero, s.base ha]
  obtain ⟨t, ht⟩ := K.div_mem (K.neg_mem ha) hb
  have ht0 : algebraMap F L t - q.i ≠ 0 := sub_ne_zero.mpr
    (fun he => q.outside ⟨t, he⟩)
  have he : a + b * q.i = (-b) * (algebraMap F L t - q.i) := by
    rw [ht]
    field_simp
    ring
  rw [he, s.mul (neg_ne_zero.mpr hb0) ht0, s.base (K.neg_mem hb), h, zero_add]

include h6 in
/-- Lemma 2.2 in quotient form. It suffices to kill all the indicated pairs. -/
theorem reducePairs
    (h : ∀ (t : F) (m : q.M), S (algebraMap F L t - q.i) (m : L) = 0)
    (x y : L) : S x y = 0 := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F L by omega)
  let N := IntermediateField.adjoin F ({q.i} : Set L)
  have hn : Module.finrank F N ≠ 1 := by
    intro he
    apply q.outside
    exact IntermediateField.mem_bot.mp
      (IntermediateField.finrank_adjoin_simple_eq_one_iff.mp he)
  let := FiniteDimensional.right F N L
  refine s.toIsSymbol.small (SexticSetting.degreeOver h6 N hn) ?_ x y
  intro a z
  change S (a : L) z = 0
  have ha : (a : L) ∈ N := a.property
  by_cases ha0 : (a : L) = 0
  · rw [ha0, s.zero]
  by_cases hz : z = 0
  · rw [hz, s.toIsSymbol.zero_right]
  have hnorm : (a : L) * q.τ a ∈ (algebraMap F L).fieldRange := by
    obtain ⟨b, hb, c, hc, he⟩ := q.affineForm ha
    rw [he, q.conj hb hc]
    exact q.norm_mem hb hc
  have hneg := s.base hnorm (q.τ z)
  rw [s.mul ha0 ((map_ne_zero_iff _ q.τ.injective).mpr ha0)] at hneg
  have hconj := s.conjugate q h6 a z
  have he : S (a : L) (q.τ z) = S a z := add_right_cancel (hneg.trans hconj.symm)
  have hzero := s.quadraticCubic q h ha ⟨_, q.mul_τ_mem z⟩
  change S (a : L) (z * q.τ z) = 0 at hzero
  rw [s.toIsSymbol.mul_right hz ((map_ne_zero_iff _ q.τ.injective).mpr hz), he] at hzero
  exact s.two _ hzero

end Relative
end AlbertCyclicSeven
