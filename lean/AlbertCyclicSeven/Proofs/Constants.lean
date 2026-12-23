-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Base change of finite constants and restriction of automorphisms. -/

public section
namespace AlbertCyclicSeven.Constants

open IntermediateField Polynomial

variable {F L K : Type*} [Field F] [Field L] [Field K]
  [Algebra K L] [Algebra F L]

/-- A separable splitting field stays such after adjoining its image to a
larger ground field. -/
theorem galois (P : Type*) [Field P] [Algebra P K] [Algebra P F] [Algebra P L]
    [IsScalarTower P K L] [IsScalarTower P F L] [FiniteDimensional P K] [IsGalois P K]
    (h : adjoin F (Set.range (algebraMap K L)) = ⊤) : IsGalois F L := by
  obtain ⟨f, hsep, hsplit⟩ := IsGalois.is_separable_splitting_field P K
  rw [isSplittingField_iff_intermediateField] at hsplit
  let j := IsScalarTower.toAlgHom P K L
  suffices IsSplittingField F L (f.map (algebraMap P F)) from
    IsGalois.of_separable_splitting_field (p := f.map (algebraMap P F)) hsep.map
  rw [isSplittingField_iff_intermediateField, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  refine ⟨hsplit.1.of_algHom j, ?_⟩
  have he : (f.map (algebraMap P F)).rootSet L = f.rootSet L := by simp
  rw [he, ← hsplit.1.image_rootSet j]
  let T := adjoin F (j '' f.rootSet K)
  have ht : adjoin P (f.rootSet K) ≤ (T.restrictScalars P).comap j := by
    apply adjoin_le_iff.mpr
    intro x hx
    exact subset_adjoin F (j '' f.rootSet K) ⟨x, hx, rfl⟩
  rw [hsplit.2] at ht
  apply top_unique
  rw [← h]
  apply adjoin_le_iff.mpr
  rintro _ ⟨x, rfl⟩
  exact ht (show x ∈ (⊤ : IntermediateField P K) from trivial)

theorem restriction (P : Type*) [Field P] [Algebra P K] [Algebra P F] [Algebra P L]
    [IsScalarTower P K L] [IsScalarTower P F L] [Normal P K]
    (h : adjoin F (Set.range (algebraMap K L)) = ⊤) :
    ∃ r : (L ≃ₐ[F] L) →* (K ≃ₐ[P] K), Function.Injective r ∧
      ∀ (g : L ≃ₐ[F] L) (x : K), algebraMap K L (r g x) = g (algebraMap K L x) := by
  let r : (L ≃ₐ[F] L) →* (K ≃ₐ[P] K) :=
    (AlgEquiv.restrictNormalHom K).comp (AlgEquiv.restrictScalarsHom P)
  have hr (g : L ≃ₐ[F] L) (x : K) : algebraMap K L (r g x) = g (algebraMap K L x) :=
    (g.restrictScalars P).restrictNormal_commutes K x
  refine ⟨r, ?_, hr⟩
  intro g j he
  ext x
  have hx : x ∈ adjoin F (Set.range (algebraMap K L)) := h.symm ▸ mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← hr g, ← hr j, he]
  | algebraMap x => rw [g.commutes, j.commutes]
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | inv _ _ ha => rw [map_inv₀, map_inv₀, ha]
  | mul _ _ _ _ ha hb => rw [map_mul, map_mul, ha, hb]

theorem fixed_powers {g : L ≃ₐ[F] L} {x : L} (hx : g x = x) :
    x ∈ fixedField (Subgroup.zpowers g) := by
  apply (mem_fixedField_iff _ _).mpr
  intro f hf
  exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer (L ≃ₐ[F] L) x)
    (show g ∈ MulAction.stabilizer _ x from hx)) hf

/-- An order-six automorphism has a nonzero anti-invariant in the fixed
field of its square. -/
theorem anti [FiniteDimensional F L] (g : L ≃ₐ[F] L) (hg : orderOf g = 6) :
    ∃ i : L, i ≠ 0 ∧ g i = -i := by
  let H := Subgroup.zpowers (g ^ 2)
  have he : g ∉ H := by
    intro h
    have hc := Subgroup.card_le_of_le (Subgroup.zpowers_le_of_mem h)
    change Nat.card (Subgroup.zpowers g) ≤ Nat.card (Subgroup.zpowers (g ^ 2)) at hc
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, hg] at hc
    contradiction
  have hn : ¬ ∀ x ∈ fixedField H, g x = x := by
    rw [← IntermediateField.mem_fixingSubgroup_iff, fixingSubgroup_fixedField]
    exact he
  push Not at hn
  obtain ⟨x, hx, hx'⟩ := hn
  have heq : g (g x) = x := by
    rw [← AlgEquiv.mul_apply, ← sq]
    exact (mem_fixedField_iff H x).mp hx _ (Subgroup.mem_zpowers _)
  exact ⟨x - g x, sub_ne_zero.mpr (Ne.symm hx'), by rw [map_sub, heq, neg_sub]⟩

end AlbertCyclicSeven.Constants
