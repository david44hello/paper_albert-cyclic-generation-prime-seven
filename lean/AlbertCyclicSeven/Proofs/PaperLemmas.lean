-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Action
public import AlbertCyclicSeven.Proofs.Bridge
public import AlbertCyclicSeven.Proofs.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The numbered symbol identities in the quotient by the ground-field symbols. -/

@[expose] public section
namespace AlbertCyclicSeven
namespace Descent

open IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Restriction to the constants gives a cyclic Galois group. -/
theorem cyclic (p : ℕ) [Fact p.Prime] [CharP F p]
    (K : Type*) [Field K] [Algebra K L] [Finite K]
    (h : adjoin F (Set.range (algebraMap K L)) = ⊤) :
    IsGalois F L ∧ IsCyclic (L ≃ₐ[F] L) := by
  have : CharP L p := charP_of_injective_algebraMap' F p
  have : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  let := ZMod.algebra F p
  let := ZMod.algebra L p
  let := ZMod.algebra K p
  have : IsScalarTower (ZMod p) F L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsScalarTower (ZMod p) K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨r, hinj, _⟩ := Constants.restriction (ZMod p) h
  exact ⟨Constants.galois (ZMod p) h, isCyclic_of_injective r hinj⟩

/-- Every cubic intermediate field in this cyclic extension is the same.
The anti-invariant quadratic line is unique as well. -/
theorem compareChoices (p : ℕ) [Fact p.Prime] [CharP F p]
    (k' : Subfield L) [Finite k'] (hL : adjoin F (k' : Set L) = ⊤)
    (hdeg : Module.finrank F L = 6) (q : SexticSetting F L)
    (M : IntermediateField F L) (hM : Module.finrank F M = 3)
    (i : L) (hiF : i ∉ Set.range (algebraMap F L))
    (hi2 : i ^ 2 ∈ Set.range (algebraMap F L)) :
    q.M = M ∧ i ∉ M ∧ ∃ a : F, a ≠ 0 ∧ algebraMap F L a * i = q.i := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F L by omega)
  have hr : Set.range (algebraMap k' L) = (k' : Set L) := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  obtain ⟨hg, hc⟩ := cyclic p k' (F := F) (L := L) (by rwa [hr])
  have hM' : q.M = M := by
    have hfix : q.M.fixingSubgroup = M.fixingSubgroup := by
      rw [IsCyclic.subgroup_eq_iff_index_eq, ← finrank_eq_fixingSubgroup_index,
        ← finrank_eq_fixingSubgroup_index, q.finrank_M, hM]
    exact (IsGalois.fixedField_fixingSubgroup q.M).symm.trans
      ((congrArg fixedField hfix).trans (IsGalois.fixedField_fixingSubgroup M))
  obtain ⟨g, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
  have hfixed (x : L) (h : g x = x) : x ∈ Set.range (algebraMap F L) := by
    have hm := Constants.fixed_powers h
    rw [hgen, IsGalois.fixedField_top] at hm
    exact IntermediateField.mem_bot.mp hm
  have hneg (x : L) (hx : x ∉ Set.range (algebraMap F L))
      (hs : x ^ 2 ∈ Set.range (algebraMap F L)) : g x = -x := by
    obtain ⟨d, hd⟩ := hs
    have he : g x ^ 2 = x ^ 2 := by rw [← map_pow, ← hd, g.commutes]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (fun e => hx (hfixed x e))
  obtain ⟨a, ha⟩ := hfixed (q.i / i) (by
    rw [map_div₀, hneg q.i q.outside ⟨q.d, q.i_sq.symm⟩, hneg i hiF hi2, neg_div_neg_eq])
  have hi0 : i ≠ 0 := fun h => hiF ⟨0, (map_zero _).trans h.symm⟩
  have he := (eq_div_iff hi0).mp ha
  have hiM : q.i ∉ M := hM' ▸ q.i_not_mem
  refine ⟨hM', fun h => hiM (he ▸ M.mul_mem (M.algebraMap_mem a) h), a, ?_, he⟩
  intro h
  rw [h, map_zero, zero_mul] at he
  exact hiM (he ▸ M.zero_mem)

variable {ℓ : ℕ}

/-- The first set of generators in (1). -/
def groundSymbols (F L : Type*) [Field F] [Field L] [Algebra F L] (ℓ : ℕ) :
    Set (MilnorK2Mod L ℓ) :=
  {x | ∃ (a : Fˣ) (z : Lˣ), x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}

noncomputable def project (N : AddSubgroup (MilnorK2Mod L ℓ)) :
    MilnorK2 L →+ (MilnorK2Mod L ℓ ⧸ N) :=
  (QuotientAddGroup.mk' N).comp (QuotientAddGroup.mk' (multiplesSubgroup L ℓ))

theorem relative (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (N : AddSubgroup (MilnorK2Mod L ℓ))
    (hN : groundSymbols F L ℓ ⊆ N) :
    Relative (algebraMap F L).fieldRange (fun x y => project N (sym0 x y)) := by
  refine ⟨sym0_isSymbol (A := MilnorK2Mod L ℓ ⧸ N) (project N), ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine sym0_base (A := MilnorK2Mod L ℓ ⧸ N) (φ := project N) ?_ a
    intro b z
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact hN ⟨b, z, rfl⟩
  · intro a ha
    exact cancelSmall hℓ N (n := 2) (by decide) (by omega) a (by rwa [two_nsmul])

theorem project_symbol (N : AddSubgroup (MilnorK2Mod L ℓ)) (x y : Lˣ) :
    QuotientAddGroup.mk' N (symbolMod ℓ x y) = project N (sym0 (x : L) (y : L)) := by
  rw [sym0_units]
  rfl

private theorem rescale {A : Type*} [AddCommGroup A] {S : L → L → A}
    (s : Relative (algebraMap F L).fieldRange S) {a t : F} {i x y : L}
    (h : x = algebraMap F L a * (algebraMap F L t - i)) (ha : algebraMap F L a ≠ 0)
    (ht : algebraMap F L t - i ≠ 0) :
    S x y = S (algebraMap F L t - i) y := by
  rw [h, s.mul ha ht, s.base ⟨a, rfl⟩, zero_add]

theorem reduce (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (N : AddSubgroup (MilnorK2Mod L ℓ))
    (hN : groundSymbols F L ℓ ⊆ N)
    (hdeg : Module.finrank F L = 6) (q : SexticSetting F L)
    {M : IntermediateField F L} (hM : q.M = M) (i : L)
    (ha : ∃ a : F, a ≠ 0 ∧ algebraMap F L a * i = q.i)
    (hpairs : ∀ (t : F) (y z : Lˣ), (y : L) = algebraMap F L t - i →
        (z : L) ∈ M → symbolMod ℓ y z ∈ N) : N = ⊤ := by
  have s := relative hℓ hℓ3 N hN
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (multiplesSubgroup L ℓ) x
  apply (QuotientAddGroup.eq_zero_iff _).mp
  refine symbol_ext (A := MilnorK2Mod L ℓ ⧸ N) (project N) ?_ y
  intro y z
  rw [← sym0_units]
  refine s.reducePairs q hdeg ?_ y z
  intro t m
  obtain ⟨a, ha0, hai⟩ := ha
  let j := algebraMap F L
  have hja := (map_ne_zero_iff j j.injective).mpr ha0
  have hqt : j t - q.i ≠ 0 := sub_ne_zero.mpr (fun h => q.outside ⟨t, h⟩)
  have he : j t - q.i = j a * (j (t / a) - i) := by
    rw [map_div₀, mul_sub, mul_div_cancel₀ _ hja, hai]
  have hti : j (t / a) - i ≠ 0 := right_ne_zero_of_mul (he ▸ hqt)
  apply (rescale s he hja hti).trans
  by_cases hm : (m : L) = 0
  · rw [hm, sym0_zero_right, map_zero]
  have hmem : (m : L) ∈ M := hM ▸ m.property
  have h := (QuotientAddGroup.eq_zero_iff _).mpr
    (hpairs (t / a) (Units.mk0 _ hti) (Units.mk0 _ hm) rfl hmem)
  rw [← QuotientAddGroup.mk'_apply, project_symbol] at h
  exact h

end Descent

open Descent

/-- Lemma 2.2 in the presented group, for any choices of the two subfields. -/
theorem lemma_2_2_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hp : p ≠ 2) (k' : Subfield L) [Finite k']
    (hL : IntermediateField.adjoin F (k' : Set L) = ⊤) (hdeg : Module.finrank F L = 6)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (M : IntermediateField F L)
    (hM : Module.finrank F M = 3) (i : L) (hiF : i ∉ Set.range (algebraMap F L))
    (hi2 : i ^ 2 ∈ Set.range (algebraMap F L)) :
    (AddSubgroup.closure
        ({x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
            x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z} ∪
          {x : MilnorK2Mod L ℓ | ∃ (t : F) (y z : Lˣ),
            (y : L) = algebraMap F L t - i ∧ (z : L) ∈ M ∧ x = symbolMod ℓ y z}) = ⊤) ∧
      (∀ y z : Lˣ, (y : L) = -i → (z : L) ∈ M →
        symbolMod ℓ y z ∈ AddSubgroup.closure
          {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
            x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}) ∧
      (∀ (t : F) (y y' z : Lˣ), (y : L) = algebraMap F L t - i →
        (y' : L) = algebraMap F L (-t) - i → (z : L) ∈ M →
        symbolMod ℓ y' z + symbolMod ℓ y z ∈ AddSubgroup.closure
          {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
            x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}) := by
  obtain ⟨q⟩ := exists_sexticSetting p hp k' hL hdeg
  obtain ⟨he, _, ha⟩ := compareChoices p k' hL hdeg q M hM i hiF hi2
  let N := AddSubgroup.closure (groundSymbols F L ℓ)
  have s := relative (F := F) hℓ hℓ3 N AddSubgroup.subset_closure
  refine ⟨?_, ?_, ?_⟩
  · refine reduce hℓ hℓ3 _ ?_ hdeg q he i ha ?_
    · exact fun _ h => AddSubgroup.subset_closure (Or.inl h)
    · exact fun t y z hy hz => AddSubgroup.subset_closure (Or.inr ⟨t, y, z, hy, hz, rfl⟩)
  · intro y z hy _
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' N (symbolMod ℓ y z) = 0
    rw [project_symbol, hy, s.neg, s.drop hi2]
  · intro t y y' z hy hy' _
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' N (symbolMod ℓ y' z + symbolMod ℓ y z) = 0
    rw [map_add, project_symbol, project_symbol, hy, hy', map_neg, sub_eq_add_neg,
      ← neg_add_rev, add_comm i, s.neg, s.sign hiF hi2 ⟨t, rfl⟩, neg_add_cancel]

/-- Lemma 4.1, by expansion of the opposite factors in the quotient. -/
theorem lemma_4_1_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hp : p ≠ 2) (k' : Subfield L) [Finite k']
    (hL : IntermediateField.adjoin F (k' : Set L) = ⊤) (hdeg : Module.finrank F L = 6)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (M : IntermediateField F L)
    (hM : Module.finrank F M = 3) (i : L) (hiF : i ∉ Set.range (algebraMap F L))
    (hi2 : i ^ 2 ∈ Set.range (algebraMap F L)) (σ : M ≃ₐ[F] M) (hσ : σ ≠ 1) (u : M)
    (htr : Algebra.trace F M u = 0) (huF : u ∉ Set.range (algebraMap F M)) :
    (p ≠ 3 → ∀ (t : F) (x y z w : Lˣ), (x : L) = algebraMap F L t - i →
        (y : L) = ((((u - σ u) / (u + σ u) : M) : L) - 1) /
          ((((u - σ u) / (u + σ u) : M) : L) + 1) →
        (z : L) = algebraMap F L (t / 3) - i →
        (w : L) = ((((u - σ u) / (u + σ u) : M) : L) - 3) /
          ((((u - σ u) / (u + σ u) : M) : L) + 3) →
        symbolMod ℓ x y - symbolMod ℓ z w ∈ AddSubgroup.closure
          {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
            x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}) ∧
      (p = 3 → ∀ (t : F) (x y : Lˣ), (x : L) = algebraMap F L t - i →
        (y : L) = ((((u - σ u) / (u + σ u) : M) : L) - 1) /
          ((((u - σ u) / (u + σ u) : M) : L) + 1) →
        symbolMod ℓ x y ∈ AddSubgroup.closure
          {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
            x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}) := by
  obtain ⟨q⟩ := exists_sexticSetting p hp k' hL hdeg
  have hiM := (compareChoices p k' hL hdeg q M hM i hiF hi2).2.1
  have hi : i ∉ Set.range (algebraMap M L) := by
    rintro ⟨x, rfl⟩
    exact hiM x.property
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F M by omega)
  have := cubicGalois hM hσ
  have h2 : (2 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp
  have h2M : (2 : M) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F M).injective).mpr h2
  let N := AddSubgroup.closure (groundSymbols F L ℓ)
  have s := relative (F := F) hℓ hℓ3 N AddSubgroup.subset_closure
  let j := algebraMap M L
  let b := cubicParam u (σ u)
  obtain ⟨h0, h1, h2', h01, h12, h20⟩ := cubicDistinct hM hσ huF
  have ht := cubicTrace hM hσ htr
  obtain ⟨hb, hm, hp', hm', hp'', _, _⟩ := cubicParam_ratios h2M ht h0 h1 h2' h01 h12 h20
  have he := (cubicParam_symmetric ht h0 h1 h2').2.2
  have lift {x : M} (hx : x ≠ 0) : j x ≠ 0 := (map_ne_zero_iff _ j.injective).mpr hx
  have hrel (t : F) :
      project N (sym0 (algebraMap F L t - i) ((j b - 1) / (j b + 1))) =
        project N (sym0 (algebraMap F L (t / 3) - i) ((j b - 3) / (j b + 3))) := by
    rw [map_div₀ (algebraMap F L), map_ofNat]
    have htF : algebraMap F L t ∈ (algebraMap F L).fieldRange := ⟨t, rfl⟩
    exact s.factorRelation hiF hi2 htF (outside_mul hi htF hb)
      (ground_mem (L := L) (cubicSum hM hσ u)) (lift hb)
      (by simpa only [map_sub, map_one] using lift hm)
      (by simpa only [map_add, map_one] using lift hp')
      (by simpa only [map_sub, map_ofNat] using lift hm')
      (by simpa only [map_add, map_ofNat] using lift hp'')
      (by simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat] using congrArg j he)
  constructor
  · intro _ t x y z w hx hy hz hw
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' N (symbolMod ℓ x y - symbolMod ℓ z w) = 0
    rw [map_sub, project_symbol, project_symbol, hx, hy, hz, hw]
    exact sub_eq_zero.mpr (hrel t)
  · intro h3 t x y hx hy
    have hz : (3 : F) = 0 := by simpa only [h3, Nat.cast_ofNat] using CharP.cast_eq_zero F p
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' N (symbolMod ℓ x y) = 0
    rw [project_symbol, hx, hy]
    apply (hrel t).trans
    rw [hz, div_zero, map_zero, zero_sub, s.neg, s.drop hi2]

end AlbertCyclicSeven
