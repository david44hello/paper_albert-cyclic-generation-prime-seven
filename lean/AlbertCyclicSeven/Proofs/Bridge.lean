-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Setting
public import AlbertCyclicSeven.Proofs.Constants
public import Mathlib.Tactic.Ring

/-!
# Section 2: the data for a sextic extension by finite constants
-/

public section

namespace AlbertCyclicSeven

open IntermediateField

namespace Constants

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L] [IsCyclic (L ≃ₐ[F] L)]

/-- The fixed field of the involution is cubic. The chosen anti-invariant
provides the quadratic constant, whose square is already in the ground field. -/
theorem assemble (k' : Subfield L) [Finite k'] (hdeg : Module.finrank F L = 6)
    (h2 : (2 : L) ≠ 0) (g : L ≃ₐ[F] L) (hg : Subgroup.zpowers g = ⊤)
    (i : L) (hi : i ≠ 0) (hik : i ∈ k') (hgi : g i = -i) :
    Nonempty (SexticSetting F L) := by
  have ho : orderOf g = 6 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, IsGalois.card_aut_eq_finrank, hdeg]
  let τ := g ^ 3
  have hτ : orderOf τ = 2 := by rw [show τ = g ^ 3 from rfl, orderOf_pow, ho]; decide
  have hτi : τ i = -i := by
    dsimp only [τ]
    rw [show 3 = 2 + 1 from rfl, pow_succ, sq, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      hgi, map_neg, hgi, neg_neg, hgi]
  have hne : τ i ≠ i := by
    rw [hτi]
    intro h
    apply mul_ne_zero h2 hi
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h.symm
  let H := Subgroup.zpowers τ
  let M := fixedField H
  have hM : Module.finrank F M = 3 := by
    have h := Module.finrank_mul_finrank F M L
    have h' : Module.finrank M L = 2 := by
      rw [finrank_fixedField_eq_card, Nat.card_zpowers, hτ]
    rw [h', hdeg] at h
    omega
  have hfix (x : L) (hx : x ∈ M) : τ x = x :=
    (mem_fixedField_iff H x).mp hx _ (Subgroup.mem_zpowers τ)
  have hmem (x : L) : x * τ x ∈ M := by
    apply fixed_powers
    have he : τ ^ 2 = 1 := hτ ▸ pow_orderOf_eq_one τ
    rw [map_mul, ← AlgEquiv.mul_apply, ← sq, he, AlgEquiv.one_apply, mul_comm]
  have hgal : IsGalois F M := IsGalois.of_fixedField_normal_subgroup H
  have hc : Nat.card (M ≃ₐ[F] M) = 3 := by rw [IsGalois.card_aut_eq_finrank, hM]
  have hn : Nontrivial (M ≃ₐ[F] M) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hc]; decide)
  obtain ⟨σ, hσ⟩ := exists_ne (1 : M ≃ₐ[F] M)
  have hsq : i ^ 2 ∈ Set.range (algebraMap F L) := by
    have h := fixed_powers (g := g) (x := i ^ 2) (by rw [map_pow, hgi, neg_sq])
    rw [hg, IsGalois.fixedField_top] at h
    exact IntermediateField.mem_bot.mp h
  obtain ⟨d, hd⟩ := hsq
  let k := k'.comap (algebraMap F L)
  have hfin : Finite k := by
    let f : k → k' := fun x => ⟨algebraMap F L x, x.property⟩
    exact Finite.of_injective f fun x y h =>
      Subtype.ext ((algebraMap F L).injective (congrArg Subtype.val h))
  have hdmem : d ∈ k := by
    change algebraMap F L d ∈ k'
    rw [hd]
    exact k'.pow_mem hik 2
  have hns (x : F) (_ : x ∈ k) (he : x * x = d) : False := by
    have hs : algebraMap F L x ^ 2 = i ^ 2 := by rw [sq, ← map_mul, he, hd]
    apply hne
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rw [← h, τ.commutes]
    · rw [show i = -(algebraMap F L x) by rw [h, neg_neg], map_neg, τ.commutes]
  exact ⟨⟨k, hfin, d, hdmem, hns, i, hd.symm, M, fun h => hne (hfix i h), hM, σ, hσ,
    τ, fun x => hfix x x.property, hmem, hτi⟩⟩

end Constants

theorem Constants.build {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (k' : Subfield L) [Finite k']
    (K : Type*) [Field K] [Algebra K L] [Finite K]
    (he : Set.range (algebraMap K L) = (k' : Set L))
    (hL : IntermediateField.adjoin F (k' : Set L) = ⊤) (hdeg : Module.finrank F L = 6) :
    Nonempty (SexticSetting F L) := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F L by omega)
  have : CharP L p := charP_of_injective_algebraMap' F p
  have : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  let := ZMod.algebra F p
  let := ZMod.algebra L p
  let := ZMod.algebra K p
  have : IsScalarTower (ZMod p) F L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsScalarTower (ZMod p) K L :=
    IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := K) (A := L) (Subsingleton.elim _ _)
  have h : adjoin F (Set.range (algebraMap K L)) = ⊤ := by rwa [he]
  have : IsGalois F L := Constants.galois (ZMod p) h
  obtain ⟨r, hinj, hr⟩ := Constants.restriction (ZMod p) h
  have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_injective r hinj
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp this
  have ho : orderOf (r g) = 6 := by
    rw [orderOf_injective r hinj, orderOf_eq_card_of_zpowers_eq_top hg,
      IsGalois.card_aut_eq_finrank, hdeg]
  obtain ⟨a, ha, hga⟩ := Constants.anti _ ho
  have h2 : (2 : L) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime L Nat.prime_two hp
  refine Constants.assemble k' hdeg h2 g hg (algebraMap K L a)
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ha) (show algebraMap K L a ∈ k' by
      change algebraMap K L a ∈ (k' : Set L)
      rw [← he]
      exact ⟨a, rfl⟩) ?_
  rw [← hr, hga, map_neg]

/-- Section 2: if `F` has odd characteristic `p` and `L = F k'` for a finite subfield `k'` of `L`
with `[L : F] = 6`, then the data of `SexticSetting F L` exist. -/
theorem exists_sexticSetting {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (k' : Subfield L) [Finite k']
    (hL : IntermediateField.adjoin F (k' : Set L) = ⊤) (hdeg : Module.finrank F L = 6) :
    Nonempty (SexticSetting F L) := by
  refine Constants.build p hp k' k' ?_ hL hdeg
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end AlbertCyclicSeven
