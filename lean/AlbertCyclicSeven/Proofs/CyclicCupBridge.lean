-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.Section6Inputs
public import AlbertCyclicSeven.Proofs.CyclicAlgebra
public import Mathlib.Tactic.NormNum.Prime
public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.Algebra.CrossedProduct.Inflation
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison

/-!
# Cyclic-algebra cup-product identification (`[GS, Propositions 4.7.1, 4.7.3, 3.4.9]`)

For a field `F` in which `7` is invertible, a unit `a ∈ Fˣ`, and a character
`ψ ∈ H¹(G_F, ℤ/7)`, we prove directly in Lean that the Brauer class
corresponding to `(a)_F ⌣ ψ ∈ H²(G_F, μ₇)` lies in `Subgroup.closure (cyclicAlgebraSevenClasses F)`:
* if `ψ = 0`, the class is `1`;
* if `ψ ≠ 0`, `ker ψ` cuts out a cyclic Galois extension `E / F` of degree `7` inside `Fˢ` with
  generator `γ`, and the explicit `1`-cochain `f(g) = β ^ (ψ g).val` (for `β⁷ = a` in `Fˢ`)
  exhibits `((a)_F ⌣ ψ) + cyclicTwoCocycle(E, γ, a) = d¹ f` in `Z²(G_F, (Fˢ)ˣ)`, so the Brauer
  class is literally `cyclicAlgebraClass F E hdeg γ hγ a⁻¹`.
-/

public section

namespace AlbertCyclicSeven

open TauCeti TauCeti.ContCohomology

local instance {K : Type} [Field K] : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The Kummer class `(a)_F ∈ H¹(G_F, μ₇)` inside `continuousCohomology 1`. -/
@[expose] noncomputable def kummerClassF (F : Type) [Field F] (h7 : IsUnit (7 : F)) (a : Fˣ) :
    continuousCohomology 1 (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (KummerCoeff F 7)) :=
  explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
    (Multiplicative.toAdd (kummerMap F 7 h7 a))

/-- Any continuous `1`-cocycle with values in the trivial `G`-module `TrivialZMod7 G` defines a
group homomorphism `G →* Multiplicative (ZMod 7)`. -/
def cocycleToCharHom {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (c : Z1 G (TrivialZMod7 G)) : G →* Multiplicative (ZMod 7) where
  toFun g := Multiplicative.ofAdd (c.1 g).val
  map_one' := by
    have hc := (mem_Z1_iff.mp c.2).2 1 1
    simp only [mul_one, TrivialZMod7.smul_eq, right_eq_add] at hc
    change Multiplicative.ofAdd (c.1 1).val = Multiplicative.ofAdd 0
    rw [hc]
    rfl
  map_mul' g h := by
    have hc := (mem_Z1_iff.mp c.2).2 g h
    simp only [TrivialZMod7.smul_eq] at hc
    change Multiplicative.ofAdd (c.1 (g * h)).val =
      Multiplicative.ofAdd ((c.1 g).val + (c.1 h).val)
    rw [hc]
    congr 1
    exact add_comm _ _

theorem continuous_cocycleToCharHom {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (c : Z1 G (TrivialZMod7 G)) :
    Continuous (cocycleToCharHom c) := by
  have hcont : Continuous c.1 := (mem_Z1_iff.mp c.2).1
  exact (continuous_of_discreteTopology (f := fun x : TrivialZMod7 G =>
    Multiplicative.ofAdd x.val)).comp hcont

/-- A nontrivial homomorphism `G →* Multiplicative (ZMod 7)` is surjective (since `7` is prime). -/
theorem cocycleToCharHom_surjective_of_ne_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (c : Z1 G (TrivialZMod7 G)) (hne : cocycleToCharHom c ≠ 1) :
    Function.Surjective (cocycleToCharHom c) := by
  have hbot : (cocycleToCharHom c).range ≠ ⊥ := by
    intro h
    apply hne
    ext g
    have hg : cocycleToCharHom c g ∈ (cocycleToCharHom c).range := ⟨g, rfl⟩
    rw [h, Subgroup.mem_bot] at hg
    exact hg
  have hcard : Nat.card (Multiplicative (ZMod 7)) = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hdvd : Nat.card (cocycleToCharHom c).range ∣ 7 := by
    have h := Subgroup.card_subgroup_dvd_card (cocycleToCharHom c).range
    rwa [hcard] at h
  have hgt : 1 < Nat.card (cocycleToCharHom c).range := by
    by_contra hle
    have hpos : 0 < Nat.card (cocycleToCharHom c).range := Nat.card_pos
    have heq1 : Nat.card (cocycleToCharHom c).range = 1 := by omega
    have hsub : Subsingleton (cocycleToCharHom c).range :=
      (Nat.card_eq_one_iff_unique.mp heq1).1
    apply hbot
    rw [eq_bot_iff]
    intro x hx
    have : (⟨x, hx⟩ : (cocycleToCharHom c).range) = 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  have h7 : Nat.card (cocycleToCharHom c).range = 7 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h1 | h7
    · omega
    · exact h7
  have htop : (cocycleToCharHom c).range = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [h7, hcard])
  intro y
  have hy : y ∈ (cocycleToCharHom c).range := by rw [htop]; trivial
  exact hy

/-- Every nontrivial continuous character `c : Z¹(G_F, ℤ/7)` cuts out a cyclic Galois subextension
`E / F` of degree `7` inside `Fˢ`, with a generator `γ` of `Gal(E / F)` matching `c`. -/
private theorem exists_cyclicSeven_of_cocycle (F : Type) [Field F]
    (c : Z1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))
    (hφ : cocycleToCharHom c ≠ 1) :
    ∃ (E : IntermediateField F (SeparableClosure F)) (_ : FiniteDimensional F E)
      (_ : IsGalois F E) (hdeg : Module.finrank F E = 7)
      (γ : E ≃ₐ[F] E) (hγ : Subgroup.zpowers γ = ⊤),
      ∀ g : AbsoluteGaloisGroup F,
        (cyclicExp F E hdeg hγ (AlgEquiv.restrictNormalHom E g)).val = (c.1 g).val.val := by
  set φ : AbsoluteGaloisGroup F →* Multiplicative (ZMod 7) := cocycleToCharHom c
  have hsurj : Function.Surjective φ := cocycleToCharHom_surjective_of_ne_one c hφ
  have hcontφ : Continuous φ := continuous_cocycleToCharHom c
  have hopen : IsOpen (φ.ker : Set (AbsoluteGaloisGroup F)) := by
    have : (φ.ker : Set (AbsoluteGaloisGroup F)) = φ ⁻¹' {1} := rfl
    rw [this]
    exact (isOpen_discrete _).preimage hcontφ
  obtain ⟨E, hfix⟩ : ∃ E : IntermediateField F (SeparableClosure F),
      E.fixingSubgroup = φ.ker :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨φ.ker, φ.ker.isClosed_of_isOpen hopen⟩⟩
  have hfinE : FiniteDimensional F E := by
    rw [← InfiniteGalois.isOpen_iff_finite, hfix]
    exact hopen
  have hgalE : IsGalois F E := by
    rw [← InfiniteGalois.normal_iff_isGalois, hfix]
    exact φ.normal_ker
  have hker_res : (AlgEquiv.restrictNormalHom E : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)).ker =
      φ.ker := by
    rw [← hfix]
    ext g
    simp only [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.ext_iff]
    constructor
    · intro hg x hx
      have h1 := AlgEquiv.restrictNormal_commutes g E ⟨x, hx⟩
      have h2 := congrArg Subtype.val (hg ⟨x, hx⟩)
      change ((AlgEquiv.restrictNormalHom E g ⟨x, hx⟩ : E) : SeparableClosure F) = x at h2
      simpa [AlgEquiv.restrictNormalHom_apply] using h1.symm.trans h2
    · intro hg x
      apply Subtype.ext
      have h1 := AlgEquiv.restrictNormal_commutes g E x
      change ((AlgEquiv.restrictNormalHom E g x : E) : SeparableClosure F) = x.1
      simpa [AlgEquiv.restrictNormalHom_apply] using h1.trans (hg x.1 x.2)
  have hsurj_res : Function.Surjective
      (AlgEquiv.restrictNormalHom E : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)) :=
    AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
  let eGal : (E ≃ₐ[F] E) ≃* Multiplicative (ZMod 7) :=
    (QuotientGroup.quotientKerEquivOfSurjective
        (AlgEquiv.restrictNormalHom E : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)) hsurj_res).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker_res).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj))
  have heGal_res : ∀ g : AbsoluteGaloisGroup F, eGal (AlgEquiv.restrictNormalHom E g) = φ g :=
    fun g => by
      simp only [eGal, MulEquiv.trans_apply]
      have h1 : (QuotientGroup.quotientKerEquivOfSurjective
          (AlgEquiv.restrictNormalHom E : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)) hsurj_res).symm
          (AlgEquiv.restrictNormalHom E g) = QuotientGroup.mk g := by
        apply (QuotientGroup.quotientKerEquivOfSurjective
          (AlgEquiv.restrictNormalHom E : AbsoluteGaloisGroup F →* (E ≃ₐ[F] E)) hsurj_res).injective
        rw [MulEquiv.apply_symm_apply]
        rfl
      rw [h1]
      rfl
  have hdeg : Module.finrank F E = 7 := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eGal.toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let γ : E ≃ₐ[F] E := eGal.symm (Multiplicative.ofAdd (1 : ZMod 7))
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    set m : ZMod 7 := Multiplicative.toAdd (eGal σ)
    refine ⟨(m.val : ℤ), ?_⟩
    apply eGal.injective
    rw [map_zpow, zpow_natCast, MulEquiv.apply_symm_apply]
    change Multiplicative.ofAdd (m.val • (1 : ZMod 7)) = eGal σ
    rw [nsmul_one, ZMod.natCast_zmod_val]
    rfl
  refine ⟨E, hfinE, hgalE, hdeg, γ, hγ, fun g => ?_⟩
  have hpow : γ ^ (c.1 g).val.val = AlgEquiv.restrictNormalHom E g := by
    apply eGal.injective
    rw [map_pow, MulEquiv.apply_symm_apply, heGal_res]
    change Multiplicative.ofAdd ((c.1 g).val.val • (1 : ZMod 7)) =
      Multiplicative.ofAdd (c.1 g).val
    rw [nsmul_one, ZMod.natCast_zmod_val]
  have heq := (cyclicExp_eq_iff F E hdeg hγ (i := ⟨(c.1 g).val.val, (c.1 g).val.val_lt⟩)).mpr hpow
  exact congrArg Fin.val heq

/-- Pointwise coboundary check in `Z²(G_F, (Fˢ)ˣ)`: the difference between the explicit cup
cocycle `(kummerCocycle hβ) ⌣ c` and the inflated cyclic `2`-cocycle `cyclicTwoCocycle ... a⁻¹`
is the coboundary `d¹ (g ↦ β ^ (c g).val.val)`. -/
private theorem explicitCup_sub_inflate_mem_B2 (F : Type) [Field F]
    (a : Fˣ) {β : (SeparableClosure F)ˣ}
    (hβ : β ^ 7 = Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)
    (c : Z1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))
    (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (hdeg : Module.finrank F E = 7) (γ : E ≃ₐ[F] E) (hγ : Subgroup.zpowers γ = ⊤)
    (hexp : ∀ g : AbsoluteGaloisGroup F,
      (cyclicExp F E hdeg hγ (AlgEquiv.restrictNormalHom E g)).val = (c.1 g).val.val) :
    explicitCoeff2 (AbsoluteGaloisGroup F) (KummerCoeff F 7) (kummerCoeffInclHom F 7)
        continuous_of_discreteTopology
        (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
          (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7) (kummerZMod7Bilin F)
          continuous_of_discreteTopology (kummerZMod7Bilin_equiv F)
          (kummerCocycleClass hβ)
          (c : H1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))) =
      H2pi (AbsoluteGaloisGroup F) (UnitsCoeff F)
        ((cyclicTwoCocycle F E hdeg γ hγ a⁻¹).inflateZ2 E) := by
  rw [kummerCocycleClass_def]
  have hpi : H1pi (AbsoluteGaloisGroup F) (KummerCoeff F 7)
      ⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩ =
      ((⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩ :
        Z1 (AbsoluteGaloisGroup F) (KummerCoeff F 7)) :
        H1 (AbsoluteGaloisGroup F) (KummerCoeff F 7)) := rfl
  rw [hpi, explicitCup11_mk, explicitCoeff2_mk]
  refine H2pi_eq_iff.mpr (mem_B2_iff'.mpr ?_)
  refine ⟨fun g => Additive.ofMul (β ^ (c.1 g).val.val), ?_, ?_⟩
  · exact (continuous_of_discreteTopology (f := fun x : TrivialZMod7 (AbsoluteGaloisGroup F) =>
      Additive.ofMul (β ^ x.val.val))).comp (mem_Z1_iff.mp c.2).1
  · intro g h
    apply Additive.toMul.injective
    have hLHS : Additive.toMul
        (g • (Additive.ofMul (β ^ (c.1 h).val.val) : UnitsCoeff F) -
          (Additive.ofMul (β ^ (c.1 (g * h)).val.val) : UnitsCoeff F) +
          (Additive.ofMul (β ^ (c.1 g).val.val) : UnitsCoeff F)) =
        (g • β) ^ (c.1 h).val.val * (β ^ (c.1 (g * h)).val.val)⁻¹ * β ^ (c.1 g).val.val := by
      have hsm : Additive.toMul (g • (Additive.ofMul (β ^ (c.1 h).val.val) : UnitsCoeff F)) =
          (g • β) ^ (c.1 h).val.val := by
        apply Units.ext
        change g ((β : SeparableClosure F) ^ (c.1 h).val.val) = (g β) ^ (c.1 h).val.val
        exact map_pow g (β : SeparableClosure F) (c.1 h).val.val
      rw [toMul_add, toMul_sub, hsm, toMul_ofMul, toMul_ofMul, div_eq_mul_inv]
    have hRHS_inf : Additive.toMul
        (((cyclicTwoCocycle F E hdeg γ hγ a⁻¹).inflateZ2 E :
            AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → UnitsCoeff F) (g, h)) =
        if (c.1 g).val.val + (c.1 h).val.val < 7 then 1
        else (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom a)⁻¹ := by
      rw [TwoCocycle.coe_inflateZ2, TwoCocycle.coe_toCocycles₂]
      dsimp only
      rw [TwoCocycle.inflate_toFun, toMul_ofMul, cyclicTwoCocycle_toFun, hexp g, hexp h]
      split_ifs
      · exact map_one _
      · rw [map_inv, map_inv]
        apply congrArg Inv.inv
        apply Units.ext
        exact E.val.commutes (a : F)
    rw [Pi.sub_apply, toMul_sub, hLHS, hRHS_inf]
    have hRHS_cup : Additive.toMul
        ((cocyclesMap2 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
            (AbsoluteGaloisGroup F) (UnitsCoeff F) (ContinuousMonoidHom.id (AbsoluteGaloisGroup F))
            (kummerCoeffInclHom F 7) continuous_of_discreteTopology
            (fun g m => MulActionHom.map_smul (kummerCoeffInclHom F 7).toMulActionHom g m)
            ⟨fun q => kummerZMod7Bilin F
              ((⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩ :
                Z1 (AbsoluteGaloisGroup F) (KummerCoeff F 7)).1 q.1) (q.1 • c.1 q.2),
              cup11_mem_Z2 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
                (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7)
                (kummerZMod7Bilin F) continuous_of_discreteTopology (kummerZMod7Bilin_equiv F)
                (kummerCocycle_mem_Z1 hβ) c.2⟩ :
            AbsoluteGaloisGroup F × AbsoluteGaloisGroup F → UnitsCoeff F) (g, h)) =
        (g • β * β⁻¹) ^ (c.1 h).val.val := by
      refine (congrArg Additive.toMul (cocyclesMap2_apply _ _ _ _ _ _ _ _ _ g h)).trans ?_
      change Additive.toMul ((kummerCoeffInclHom F 7)
        (kummerZMod7Bilin F (kummerCocycle hβ g) (g • c.1 h))) = _
      rw [TrivialZMod7.smul_eq]
      change Additive.toMul ((kummerCoeffInclHom F 7) ((c.1 h).val.val • kummerCocycle hβ g)) = _
      rw [map_nsmul, toMul_nsmul]
      have hincl : (kummerCoeffInclHom F 7) (kummerCocycle hβ g) =
          kummerCoeffIncl F 7 (kummerCocycle hβ g) :=
        congrArg (fun f : KummerCoeff F 7 →+ UnitsCoeff F => f (kummerCocycle hβ g))
          (kummerCoeffInclHom_toAddMonoidHom F 7)
      rw [hincl, toMul_kummerCoeffIncl, toMul_kummerCocycle]
    refine Eq.trans ?_ (congrArg (· / _) hRHS_cup.symm)
    have hmul_val : (c.1 (g * h)).val.val = ((c.1 g).val.val + (c.1 h).val.val) % 7 := by
      have hc := (mem_Z1_iff.mp c.2).2 g h
      simp only [TrivialZMod7.smul_eq] at hc
      have hval : (c.1 (g * h)).val = (c.1 g).val + (c.1 h).val := by
        rw [hc]
        exact add_comm _ _
      rw [hval, ZMod.val_add]
    have hg_lt : (c.1 g).val.val < 7 := (c.1 g).val.val_lt
    have hh_lt : (c.1 h).val.val < 7 := (c.1 h).val.val_lt
    rw [hmul_val, mul_pow, inv_pow, ← hβ]
    apply Units.ext
    have hβne : (β : SeparableClosure F) ≠ 0 := β.ne_zero
    split_ifs with hlt
    · rw [Nat.mod_eq_of_lt hlt, div_one]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp [hβne]
      rw [← pow_add, add_comm]
    · have hmod : ((c.1 g).val.val + (c.1 h).val.val) % 7 + 7 =
          (c.1 g).val.val + (c.1 h).val.val := by omega
      simp only [div_inv_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp [hβne]
      rw [← pow_add, ← pow_add, hmod]

/-- Explicit coboundary identity in `H²(G_F, (Fˢ)ˣ)`: when `c : Z¹(G_F, ℤ/7)` matches a cyclic
extension `E / F` with generator `γ`, the image of `(a)_F ⌣ c` equals the inflated class of
`cyclicTwoCocycle F E hdeg γ hγ a⁻¹`. -/
theorem h2KummerToUnits_cup_eq_inflateClass (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (a : Fˣ) (c : Z1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))
    (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E] [IsGalois F E]
    (hdeg : Module.finrank F E = 7) (γ : E ≃ₐ[F] E) (hγ : Subgroup.zpowers γ = ⊤)
    (hexp : ∀ g : AbsoluteGaloisGroup F,
      (cyclicExp F E hdeg hγ (AlgEquiv.restrictNormalHom E g)).val = (c.1 g).val.val) :
    (h2KummerToUnits F 7).hom
        ((kummerZMod7Pairing F).cup 1 1 (kummerClassF F h7 a)
          (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
            (TrivialZMod7 (AbsoluteGaloisGroup F))
            (c : H1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F))))) =
      (cyclicTwoCocycle F E hdeg γ hγ a⁻¹).inflateClass E := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map h7 a
  have hk : kummerClassF F h7 a =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
        (kummerCocycleClass hβ) := by
    unfold kummerClassF
    rw [kummerMap_eq_kummerCocycleClass h7 hβ]
  have hP : kummerZMod7Pairing F =
      ofDiscreteModulePairing (kummerZMod7Bilin F) (kummerZMod7Bilin_equiv F) := rfl
  have hcup : (ofDiscreteModulePairing (kummerZMod7Bilin F) (kummerZMod7Bilin_equiv F)).cup 1 1
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
          (kummerCocycleClass hβ))
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (TrivialZMod7 (AbsoluteGaloisGroup F))
          (c : H1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))) =
      explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
        (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
          (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7) (kummerZMod7Bilin F)
          continuous_of_discreteTopology (kummerZMod7Bilin_equiv F)
          (kummerCocycleClass hβ)
          (c : H1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))) :=
    explicitAddEquiv_cup11 _ _ _ _ _ _ (kummerCocycleClass hβ)
      (c : H1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))
  rw [hk, hP, hcup, h2KummerToUnits_explicitH2AddEquivContinuousCohomology,
    TwoCocycle.inflateClass_def]
  exact congrArg _ (explicitCup_sub_inflate_mem_B2 F a hβ c E hdeg γ hγ hexp)

/-- **Cyclic-algebra cup-product bridge (`[GS, Propositions 4.7.1, 4.7.3, 3.4.9]`):**
For `a ∈ Fˣ` and `ψ ∈ H¹(G_F, ℤ/7)`, the Brauer class corresponding to `(a)_F ⌣ ψ ∈ H²(G_F, μ₇)`
lies in `Subgroup.closure (cyclicAlgebraSevenClasses F)`. -/
theorem cyclicCupBridge (F : Type) [Field F] (h7 : IsUnit (7 : F)) (a : Fˣ)
    (ψ : continuousCohomology 1
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))) :
    ((brauerCohomologyEquiv F).symm ((h2KummerToUnits F 7).hom
      ((kummerZMod7Pairing F).cup 1 1 (kummerClassF F h7 a) ψ))).toMul ∈
        Subgroup.closure (cyclicAlgebraSevenClasses F) := by
  obtain ⟨ψ_exp, hψ_exp⟩ :=
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
      (TrivialZMod7 (AbsoluteGaloisGroup F))).surjective ψ
  induction ψ_exp using QuotientAddGroup.induction_on with | H c => ?_
  rw [← hψ_exp]
  by_cases hφ : cocycleToCharHom c = 1
  · have hc0 : c = 0 := by
      apply Subtype.ext
      funext g
      ext
      have hg := DFunLike.congr_fun hφ g
      exact Multiplicative.ofAdd.injective hg
    rw [hc0]
    have hq0 : ((0 : Z1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F))) :
        H1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F))) = 0 := rfl
    rw [hq0, map_zero, map_zero, map_zero, map_zero, toMul_zero]
    exact one_mem _
  · obtain ⟨E, hfinE, hgalE, hdeg, γ, hγ, hexp⟩ := exists_cyclicSeven_of_cocycle F c hφ
    have hcohom := h2KummerToUnits_cup_eq_inflateClass F h7 a c E hdeg γ hγ hexp
    rw [hcohom, ← brauerCohomologyEquiv_crossedProductClass E (cyclicTwoCocycle F E hdeg γ hγ a⁻¹),
      AddEquiv.symm_apply_apply, toMul_ofMul]
    exact Subgroup.subset_closure
      ⟨E, inferInstance, inferInstance, hfinE, hgalE, hdeg, γ, hγ, a⁻¹, rfl⟩

end AlbertCyclicSeven
