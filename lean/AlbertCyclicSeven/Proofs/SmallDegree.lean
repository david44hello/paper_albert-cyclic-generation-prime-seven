-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Milnor
public import AlbertCyclicSeven.Proofs.Planes

/-! Integral descent through extensions of degree at most three. -/

public section
namespace AlbertCyclicSeven

variable {D E A : Type*} [Field D] [Field E] [AddCommGroup A]

namespace IsSymbol
variable {S : E → E → A} (s : IsSymbol S)
include s

theorem comp (j : D →+* E) : IsSymbol (fun x y => S (j x) (j y)) where
  mul hx hy z := by
    rw [map_mul, s.mul ((map_ne_zero_iff _ j.injective).mpr hx)
      ((map_ne_zero_iff _ j.injective).mpr hy)]
  skew _ _ := s.skew _ _
  stein x := by rw [map_sub, map_one, s.stein]
  diag x := by rw [map_neg, map_one, s.diag]
  zero x := by rw [map_zero, s.zero]

theorem add {T : E → E → A} (t : IsSymbol T) :
    IsSymbol (fun x y => S x y + T x y) where
  mul hx hy z := by rw [s.mul hx hy, t.mul hx hy, add_add_add_comm]
  skew x y := by rw [s.skew, t.skew]; abel
  stein x := by rw [s.stein, t.stein, zero_add]
  diag x := by rw [s.diag, t.diag]
  zero x := by rw [s.zero, t.zero, zero_add]

theorem affine {K : Subfield E} (hbase : ∀ x ∈ K, ∀ y, S x y = 0)
    (x : E) {a b : E} (ha : a ∈ K) (hb : b ∈ K) : S x (a + b * x) = 0 := by
  have right (z : E) (hz : z ∈ K) : S x z = 0 := by rw [s.skew, hbase _ hz, neg_zero]
  by_cases hx : x = 0
  · rw [hx, s.zero]
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul, add_zero, right a ha]
  by_cases ha0 : a = 0
  · rw [ha0, zero_add, s.mul_right hb0 hx, right b hb, s.diag,
      right _ (K.neg_mem K.one_mem), zero_add]
  have he : a + b * x = a * (1 - (-b / a) * x) := by field_simp; ring
  rw [he]
  by_cases hz : 1 - (-b / a) * x = 0
  · rw [hz, mul_zero, s.zero_right]
  have ht := s.stein ((-b / a) * x)
  rw [s.mul (div_ne_zero (neg_ne_zero.mpr hb0) ha0) hx,
    hbase _ (K.div_mem (K.neg_mem hb) ha), zero_add] at ht
  rw [s.mul_right ha0 hz, right _ ha, zero_add, ht]

/-- In an extension of degree at most three a symbol pairing vanishing on
the ground field vanishes everywhere. -/
theorem small [Algebra D E] [FiniteDimensional D E] (hdeg : Module.finrank D E ≤ 3)
    (hbase : ∀ a : D, ∀ y, S (algebraMap D E a) y = 0) (x y : E) : S x y = 0 := by
  by_cases hx : x ∈ Set.range (algebraMap D E)
  · obtain ⟨a, rfl⟩ := hx
    exact hbase a y
  by_cases hy : y = 0
  · rw [hy, s.zero_right]
  have haff (a b : D) : S x (algebraMap D E a + algebraMap D E b * x) = 0 := by
    refine s.affine (K := (algebraMap D E).fieldRange) ?_ x ⟨a, rfl⟩ ⟨b, rfl⟩
    rintro _ ⟨z, rfl⟩
    exact hbase z
  obtain ⟨a, b, c, d, hn, he⟩ :=
    affineRatio hdeg (x := x) (fun z e => hx ⟨z, e.symm⟩) y
  have h := haff a b
  rw [he, s.mul_right hy hn, haff, add_zero] at h
  exact h

end IsSymbol

variable [Algebra D E]

theorem sym0_base {φ : MilnorK2 E →+ A}
    (hbase : ∀ (a : Dˣ) (z : Eˣ), φ (symbol (Units.map (algebraMap D E : D →* E) a) z) = 0)
    (a : D) (y : E) : φ (sym0 (algebraMap D E a) y) = 0 := by
  by_cases ha : a = 0
  · rw [ha, map_zero, sym0_zero, map_zero]
  by_cases hy : y = 0
  · rw [hy, sym0_zero_right, map_zero]
  have h := hbase (Units.mk0 a ha) (Units.mk0 y hy)
  rw [← sym0_units] at h
  exact h

theorem small_symbols [FiniteDimensional D E] (hdeg : Module.finrank D E ≤ 3)
    (φ : MilnorK2 E →+ A)
    (hbase : ∀ (a : Dˣ) (z : Eˣ), φ (symbol (Units.map (algebraMap D E : D →* E) a) z) = 0)
    (x : MilnorK2 E) : φ x = 0 := by
  refine symbol_ext φ ?_ x
  intro a z
  rw [← sym0_units]
  exact (sym0_isSymbol φ).small hdeg (sym0_base hbase) a z

/-- Lemma 2.1. -/
theorem lemma_2_1_proof {D E : Type*} [Field D] [Field E] [Algebra D E] [FiniteDimensional D E]
    (hdeg : Module.finrank D E ≤ 3) :
    AddSubgroup.closure
      {x : MilnorK2 E | ∃ (a : Dˣ) (z : Eˣ),
        x = symbol (Units.map (algebraMap D E : D →* E) a) z} = ⊤ := by
  let K := AddSubgroup.closure
    {x : MilnorK2 E | ∃ (a : Dˣ) (z : Eˣ),
      x = symbol (Units.map (algebraMap D E : D →* E) a) z}
  apply top_unique
  intro x _
  apply (QuotientAddGroup.eq_zero_iff x).mp
  refine small_symbols hdeg (QuotientAddGroup.mk' K) ?_ x
  intro a z
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨a, z, rfl⟩

end AlbertCyclicSeven
