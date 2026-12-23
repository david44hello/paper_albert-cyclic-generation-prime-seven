-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Orbit

public section
namespace AlbertCyclicSeven

/-- A nonidentity automorphism in degree three provides the Galois property. -/
theorem cubicGalois {F M : Type*} [Field F] [Field M] [Algebra F M]
    [FiniteDimensional F M] (hM : Module.finrank F M = 3)
    {σ : M ≃ₐ[F] M} (hs : σ ≠ 1) : IsGalois F M := by
  let G := (⊤ : Subgroup (M ≃ₐ[F] M))
  have hd := Module.finrank_dvd_finrank_left F (IntermediateField.fixedField G) M
  rw [IntermediateField.finrank_fixedField_eq_card, hM] at hd
  have hd' : Nat.card (M ≃ₐ[F] M) ∣ 3 := by simpa [G] using hd
  have : Nontrivial (M ≃ₐ[F] M) := ⟨σ, 1, hs⟩
  apply IsGalois.of_card_aut_eq_finrank
  rw [hM]
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd').resolve_left
    (by rw [Nat.card_eq_fintype_card]; exact ne_of_gt Fintype.one_lt_card)

/-- Lemma 3.1. -/
theorem lemma_3_1_proof {F M : Type*} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (h3 : Module.finrank F M = 3) (h2 : (2 : F) ≠ 0) (σ : M ≃ₐ[F] M) (hσ : σ ≠ 1)
    (u : M) (htr : Algebra.trace F M u = 0) (huF : u ∉ Set.range (algebraMap F M)) :
    (u ≠ 0 ∧ σ u ≠ 0 ∧ σ (σ u) ≠ 0 ∧ u ≠ σ u ∧ σ u ≠ σ (σ u) ∧ σ (σ u) ≠ u ∧
        u + σ u + σ (σ u) = 0) ∧
      ((u - σ u) / (u + σ u) ≠ 0 ∧ (u - σ u) / (u + σ u) ≠ 1 ∧
        (u - σ u) / (u + σ u) ≠ -1 ∧ (u - σ u) / (u + σ u) ≠ 3 ∧
        (u - σ u) / (u + σ u) ≠ -3) ∧
      (∃ t : F, t ≠ 0 ∧ algebraMap F M t =
        (u - σ u) / (u + σ u) + σ ((u - σ u) / (u + σ u)) +
          σ (σ ((u - σ u) / (u + σ u)))) ∧
      (u - σ u) / (u + σ u) * σ ((u - σ u) / (u + σ u)) +
          σ ((u - σ u) / (u + σ u)) * σ (σ ((u - σ u) / (u + σ u))) +
          σ (σ ((u - σ u) / (u + σ u))) * ((u - σ u) / (u + σ u)) = -9 ∧
      (u - σ u) / (u + σ u) * σ ((u - σ u) / (u + σ u)) * σ (σ ((u - σ u) / (u + σ u))) =
        -((u - σ u) / (u + σ u) + σ ((u - σ u) / (u + σ u)) +
          σ (σ ((u - σ u) / (u + σ u)))) ∧
      (u - σ u) / (u + σ u) * (((u - σ u) / (u + σ u)) ^ 2 - 9) =
        ((u - σ u) / (u + σ u) + σ ((u - σ u) / (u + σ u)) +
          σ (σ ((u - σ u) / (u + σ u)))) * (((u - σ u) / (u + σ u)) ^ 2 - 1) := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F M by omega)
  have h2' : (2 : M) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F M).injective).mpr h2
  obtain ⟨h0, h1, h2'', h01, h12, h20⟩ := cubicDistinct h3 hσ huF
  have ht := cubicTrace h3 hσ htr
  obtain ⟨hb, hm, hp, hm', hp', _, _⟩ := cubicParam_ratios h2' ht h0 h1 h2'' h01 h12 h20
  have he := cubicParam_symmetric ht h0 h1 h2''
  obtain ⟨t, ht'⟩ := cubicSum h3 hσ u
  have ht0 : t ≠ 0 := by
    intro hz
    have eq := he.2.2
    rw [← ht', hz, map_zero, zero_mul,
      show cubicParam u (σ u) ^ 2 - 9 =
        (cubicParam u (σ u) - 3) * (cubicParam u (σ u) + 3) by ring] at eq
    exact mul_ne_zero hb (mul_ne_zero hm' hp') eq
  refine ⟨⟨h0, h1, h2'', h01, h12, h20, ht⟩,
    ⟨hb, sub_ne_zero.mp hm, fun h => hp (eq_neg_iff_add_eq_zero.mp h),
      sub_ne_zero.mp hm', fun h => hp' (eq_neg_iff_add_eq_zero.mp h)⟩, ⟨t, ht0, ?_⟩, ?_⟩
  · simpa only [map_div₀, map_add, map_sub, cubicThird h3] using! ht'
  · simpa only [map_div₀, map_add, map_sub, cubicThird h3] using! he

end AlbertCyclicSeven
