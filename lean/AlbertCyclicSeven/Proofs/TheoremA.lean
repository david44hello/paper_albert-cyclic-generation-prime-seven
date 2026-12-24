-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.StatementsDefs
public import AlbertCyclicSeven.Defs.Section6Inputs
public import AlbertCyclicSeven.Proofs.CyclicAlgebra
public import AlbertCyclicSeven.Proofs.CyclicAlgebraMatrix
public import AlbertCyclicSeven.Proofs.CyclicCupBridge
public import AlbertCyclicSeven.Proofs.SymbolAlgebraCohomology
public import AlbertCyclicSeven.Proofs.Assembly
public import AlbertCyclicSeven.Proofs.Cyclotomic
public import AlbertCyclicSeven.Proofs.Milnor
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ProjectionFormula

/-!
# Proof of Theorem A (Section 6: Descent to the Brauer group)

Combines:
* `theorem_A_K2_step_proof` (the Milnor `K₂` descent step),
* `closure_cyclicAlgebraSevenClasses_le_brauerTorsion` (every degree-7 cyclic algebra class is
  `7`-torsion),
* `cyclicCupBridge` (`[GS, Prop. 4.7.1, 4.7.3, 3.4.9]`, proved directly in Lean),
* `symbolAlgebra_brauerCohomology` (cohomological evaluation of `(z, a)_ζ`, proved directly in
  Lean),
* `TauCeti`'s proved `brauerCohomologyEquiv`, `h2KummerToUnits`, `explicitCor2_comp_res2`, and
  `explicitCup_projection11` (`[GS, Prop. 4.3.6, Cor. 4.4.9, Prop. 4.2.10, Prop. 3.4.10(3)]`), and
* the two published pure-Mathlib textbook inputs `CharSevenCyclicGeneration` (`[GS, Thm. 9.1.4]`)
  and `MerkurjevSuslinSeven` (`[GS, Thm. 8.6.5]`).
-/

public section

namespace AlbertCyclicSeven

open Polynomial TauCeti TauCeti.ContCohomology

local instance {K : Type} [Field K] : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- When `7` is invertible in `F`, the separable closure `Fˢ` contains a primitive `7`th root of
unity. -/
theorem exists_isPrimitiveRoot_seven_sepClosure (F : Type) [Field F] (h7 : IsUnit (7 : F)) :
    ∃ ζ : SeparableClosure F, IsPrimitiveRoot ζ 7 := by
  have h7S : (7 : SeparableClosure F) ≠ 0 := by
    have hu : IsUnit (7 : SeparableClosure F) := by
      simpa only [map_ofNat] using h7.map (algebraMap F (SeparableClosure F))
    exact hu.ne_zero
  set Φ : (SeparableClosure F)[X] := X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1
  have hfac : (X - 1 : (SeparableClosure F)[X]) * Φ = X ^ 7 - 1 := by
    simp only [Φ]
    ring
  have hsep7 : (X ^ 7 - 1 : (SeparableClosure F)[X]).Separable := by
    have h := Polynomial.separable_X_pow_sub_C (1 : SeparableClosure F) h7S one_ne_zero
    simpa using h
  have hsepΦ : Φ.Separable := Polynomial.Separable.of_dvd hsep7 ⟨X - 1, by rw [mul_comm, hfac]⟩
  have hdegΦ : Φ.natDegree = 6 := by
    simp only [Φ]
    compute_degree!
  have hne : Φ.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdegΦ; omega),
      hdegΦ]
    decide
  obtain ⟨ζ, hζroot⟩ := IsSepClosed.exists_root Φ hne hsepΦ
  have hpow : ζ ^ 7 = 1 := by
    have h := congrArg (Polynomial.eval ζ) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, hζroot.eq_zero, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  have hne1 : ζ ≠ 1 := by
    rintro rfl
    have hev : Φ.eval 1 = 7 := by
      simp only [Φ, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, one_pow]
      norm_num
    rw [hζroot.eq_zero] at hev
    exact h7S hev.symm
  refine ⟨ζ, ?_⟩
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl => ?_⟩
  have hord_dvd : orderOf ζ ∣ 7 := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hord_dvd with h1 | h7ord
  · exfalso
    exact hne1 (orderOf_eq_one_iff.mp h1)
  · rw [← h7ord]
    exact orderOf_dvd_of_pow_eq_one hl

/-- Restriction compatibility for Kummer classes (`[GS, Lemma 4.6.2]`): on the subgroup `U` fixing
`L ⊆ Fˢ`, the Kummer class of `a ∈ Fˣ` over `L` equals the restriction of the Kummer class of `a`
over `F`. -/
theorem explicitRes1_kummerMap (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (a : Fˣ) :
    fixingSubgroupKummerEquiv L.val h7
        (Additive.ofMul ((Units.map (algebraMap F L).toMonoidHom a : Lˣ) :
          powerClassQuotient Lˣ 7)) =
      explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F 7) L.val.fieldRange.fixingSubgroup
        (Multiplicative.toAdd (kummerMap F 7 h7 a)) := by
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map h7 a
  have hβL : (β : SeparableClosure F) ^ 7 =
      L.val (Units.map (algebraMap F L).toMonoidHom a : Lˣ) := by
    have h1 := congrArg (fun u : (SeparableClosure F)ˣ => (u : SeparableClosure F)) hβ
    simpa [Units.val_pow_eq_pow_val] using h1
  rw [fixingSubgroupKummerEquiv_ofMul_mk h7 hβL, kummerMap_eq_kummerCocycleClass h7 hβ,
    kummerCocycleClass_def]
  have hpi : H1pi (AbsoluteGaloisGroup F) (KummerCoeff F 7)
      ⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩ =
      ((⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩ :
        Z1 (AbsoluteGaloisGroup F) (KummerCoeff F 7)) :
        H1 (AbsoluteGaloisGroup F) (KummerCoeff F 7)) := rfl
  rw [hpi, explicitRes1_mk]
  apply congrArg (H1pi L.val.fieldRange.fixingSubgroup (KummerCoeff F 7))
  apply Subtype.ext
  funext h
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [toMul_subgroupKummerCocycle]
  rw [cocyclesMap1_apply]
  change (h : AbsoluteGaloisGroup F) • β * β⁻¹ = (kummerCocycle hβ h.1).toMul.1
  rw [toMul_kummerCocycle]

/-- Skew-symmetry in `MilnorK2Mod L ℓ`: `{z, a} = -{a, z}`. -/
theorem symbolMod_skew {L : Type*} [Field L] (ℓ : ℕ) (x y : Lˣ) :
    symbolMod ℓ x y = -symbolMod ℓ y x := by
  unfold symbolMod
  rw [← QuotientAddGroup.mk_neg]
  congr 1
  rw [← sym0_units, ← sym0_units, sym0_skew]

/-- Explicit `(1,1)` cup product formula for `kummerZMod7PairingSubgroup` on any locally compact
subgroup `U ≤ G_F`. -/
private theorem kummerZMod7PairingSubgroup_cup_explicit (F : Type) [Field F]
    (U : Subgroup (AbsoluteGaloisGroup F)) [LocallyCompactSpace U]
    (x : H1 U (KummerCoeff F 7)) (y : H1 U (TrivialZMod7 (AbsoluteGaloisGroup F))) :
    (kummerZMod7PairingSubgroup F U).cup 1 1
        (explicitH1AddEquivContinuousCohomology U (KummerCoeff F 7) x)
        (explicitH1AddEquivContinuousCohomology U (TrivialZMod7 (AbsoluteGaloisGroup F)) y) =
      explicitH2AddEquivContinuousCohomology U (KummerCoeff F 7)
        (explicitCup11 U (KummerCoeff F 7) (TrivialZMod7 (AbsoluteGaloisGroup F))
          (KummerCoeff F 7) (kummerZMod7Bilin F) continuous_of_discreteTopology
          (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k) x y) := by
  unfold kummerZMod7PairingSubgroup
  exact explicitAddEquiv_cup11 U (KummerCoeff F 7) (TrivialZMod7 (AbsoluteGaloisGroup F))
    (KummerCoeff F 7) (kummerZMod7Bilin F) (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k) x y

/-- Compatibility of `kummerCoeffMapSymm` with the `ζ ↦ 1` identifications of `μ₇(Lˢ)` and
`μ₇(Fˢ)` with `ℤ/7`. -/
private theorem kummerCoeffEquivTrivialZMod7_comp_mapSymm (F : Type) [Field F]
    (L : IntermediateField F (SeparableClosure F)) {ζ : L} (hζ : IsPrimitiveRoot ζ 7)
    (ω : KummerCoeff L 7) :
    (kummerCoeffEquivTrivialZMod7 F hζ (kummerCoeffMapSymm F 7 L L.val ω)).val =
      (kummerCoeffEquivTrivialZMod7L L hζ ω).val := by
  set k : ZMod 7 := (kummerCoeffEquivTrivialZMod7L L hζ ω).val
  have hω : ω = (kummerCoeffEquivTrivialZMod7L L hζ).symm ⟨k⟩ :=
    ((kummerCoeffEquivTrivialZMod7L L hζ).symm_apply_apply ω).symm
  have hmap : kummerCoeffMapSymm F 7 L L.val ω =
      (kummerCoeffEquivTrivialZMod7 F hζ).symm ⟨k⟩ := by
    rw [hω]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rw [toMul_kummerCoeffMapSymm, Units.coe_map]
    change (separableClosureRingEquiv F L L.val)
        ((((kummerCoeffEquivTrivialZMod7L L hζ).symm ⟨k⟩).toMul : (SeparableClosure L)ˣ) :
          SeparableClosure L) = _
    rw [kummerCoeffEquivTrivialZMod7L_symm_val L hζ k,
      separableClosureRingEquiv_algebraMap F L L.val (ζ ^ k.val)]
    unfold kummerCoeffEquivTrivialZMod7
    simp [map_pow]
  rw [hmap, AddEquiv.apply_symm_apply]

/-- Lifting `MerkurjevSuslinSeven L ζ hζ` to a surjective homomorphism
`K₂ᴹ(L)/7 →+ H2 (AbsoluteGaloisGroup L) (KummerCoeff L 7)` over an abstract field `L`. -/
private theorem merkurjevSuslinSeven_to_cohom_self (L : Type) [Field L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ 7) (hmsL : MerkurjevSuslinSeven L ζ hζ) :
    ∃ msHomL : MilnorK2Mod L 7 →+ H2 (AbsoluteGaloisGroup L) (KummerCoeff L 7),
      (∀ a z : Lˣ, msHomL (symbolMod 7 a z) =
        explicitCup11 (AbsoluteGaloisGroup L) (KummerCoeff L 7)
          (TrivialZMod7 (AbsoluteGaloisGroup L)) (KummerCoeff L 7)
          (kummerZMod7Bilin L) continuous_of_discreteTopology (kummerZMod7Bilin_equiv L)
          (Multiplicative.toAdd (kummerMap L 7 (isUnit_seven_of_isPrimitiveRoot hζ) a))
          (explicitMap1Equiv (AbsoluteGaloisGroup L) (KummerCoeff L 7)
            (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
            (ContinuousMulEquiv.refl (AbsoluteGaloisGroup L))
            (kummerCoeffEquivTrivialZMod7L L hζ)
            continuous_of_discreteTopology continuous_of_discreteTopology
            (fun g x => by
              change (kummerCoeffEquivTrivialZMod7L L hζ) (g • x) =
                g • (kummerCoeffEquivTrivialZMod7L L hζ) x
              rw [TrivialZMod7.smul_eq, absoluteGaloisGroup_fixes_kummerCoeff L hζ g x])
            (Multiplicative.toAdd (kummerMap L 7 (isUnit_seven_of_isPrimitiveRoot hζ) z)))) ∧
      Function.Surjective msHomL := by
  classical
  have h7L : IsUnit (7 : L) := isUnit_seven_of_isPrimitiveRoot hζ
  obtain ⟨φ, hφ0, hφadd, hφsym, hφsurj⟩ := hmsL
  -- Step 1: Turn `φ : MilnorK2Mod L 7 → CSA L` into an additive hom into `Additive (BrauerGroup L)`.
  let φ_Br : MilnorK2Mod L 7 →+ Additive (BrauerGroup.{0, 0} L) :=
    { toFun := fun x => Additive.ofMul (TauCeti.BrauerGroup.mk (φ x))
      map_zero' := by
        apply Additive.toMul.injective
        change TauCeti.BrauerGroup.mk (φ 0) = 1
        rw [← TauCeti.BrauerGroup.mk_base (K := L)]
        exact TauCeti.BrauerGroup.mk_eq_mk_iff.mpr hφ0
      map_add' := fun x y => by
        apply Additive.toMul.injective
        change TauCeti.BrauerGroup.mk (φ (x + y)) =
          TauCeti.BrauerGroup.mk (φ x) * TauCeti.BrauerGroup.mk (φ y)
        rw [← TauCeti.BrauerGroup.mk_tensorProduct]
        exact TauCeti.BrauerGroup.mk_eq_mk_iff.mpr (hφadd x y) }
  -- Step 2: Every element of `MilnorK2Mod L 7` is `7`-torsion, so `brauerCohomologyEquiv L ∘ φ_Br`
  -- factors uniquely through the injective map `h2KummerToUnits L 7`.
  have h7_mod : ∀ x : MilnorK2Mod L 7, (7 : ℕ) • x = 0 := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact AddSubgroup.subset_closure ⟨y, rfl⟩
  have hmem : ∀ x : MilnorK2Mod L 7,
      ∃ c : continuousCohomology 2
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (KummerCoeff L 7)),
      (h2KummerToUnits L 7).hom c = brauerCohomologyEquiv L (φ_Br x) := fun x => by
    apply (h2KummerToUnits_range h7L _).mpr
    have h7φ : (7 : ℕ) • φ_Br x = 0 := by
      rw [← map_nsmul φ_Br, h7_mod x, map_zero]
    rw [← map_nsmul (brauerCohomologyEquiv L), h7φ, map_zero]
  let msHomL_cc : MilnorK2Mod L 7 →+
      continuousCohomology 2
        (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (KummerCoeff L 7)) :=
    { toFun := fun x => (hmem (-x)).choose
      map_zero' := by
        apply h2KummerToUnits_injective h7L
        rw [(hmem (-0)).choose_spec, neg_zero, map_zero, map_zero, map_zero]
      map_add' := fun x y => by
        apply h2KummerToUnits_injective h7L
        rw [map_add, (hmem (-(x + y))).choose_spec, (hmem (-x)).choose_spec,
          (hmem (-y)).choose_spec, neg_add, map_add, map_add] }
  have hmsHomL_spec : ∀ x : MilnorK2Mod L 7,
      (h2KummerToUnits L 7).hom (msHomL_cc x) = brauerCohomologyEquiv L (φ_Br (-x)) :=
    fun x => (hmem (-x)).choose_spec
  have hmsHomL_sym : ∀ a z : Lˣ,
      msHomL_cc (symbolMod 7 a z) =
        (kummerZMod7Pairing L).cup 1 1 (kummerClassF L h7L a) (kummerCharL L h7L hζ z) := by
    intro a z
    apply h2KummerToUnits_injective h7L
    rw [hmsHomL_spec, ← symbolMod_skew 7 z a]
    have hbr : φ_Br (symbolMod 7 z a) =
        Additive.ofMul (TauCeti.BrauerGroup.mk (symbolAlgebraCSA L ζ hζ z a)) := by
      apply Additive.toMul.injective
      have hsym : IsBrauerEquivalent (φ (symbolMod 7 z a)) (symbolAlgebraCSA L ζ hζ z a) := by
        rw [← isBrauerEquivAlg_csa_iff, symbolAlgebraCSA_toAlgCat]
        exact hφsym z a
      exact TauCeti.BrauerGroup.mk_eq_mk_iff.mpr hsym
    rw [hbr]
    exact symbolAlgebra_brauerCohomology L ζ hζ z a
  have hmsHomL_surj : Function.Surjective msHomL_cc := by
    intro c
    set α : BrauerGroup.{0, 0} L :=
      ((brauerCohomologyEquiv L).symm ((h2KummerToUnits L 7).hom c)).toMul
    have h7c : (7 : ℕ) • (h2KummerToUnits L 7).hom c = 0 :=
      (h2KummerToUnits_range h7L _).mp ⟨c, rfl⟩
    have hα7 : α ^ 7 = 1 := by
      have h1 : (7 : ℕ) • Additive.ofMul α = 0 := by
        apply (brauerCohomologyEquiv L).injective
        rw [map_nsmul (brauerCohomologyEquiv L), map_zero]
        change (7 : ℕ) • brauerCohomologyEquiv L
          ((brauerCohomologyEquiv L).symm ((h2KummerToUnits L 7).hom c)) = 0
        rw [AddEquiv.apply_symm_apply]
        exact h7c
      have h2 := congrArg Additive.toMul h1
      simpa [toMul_nsmul] using h2
    obtain ⟨B, hB⟩ : ∃ B : CSA.{0, 0} L, TauCeti.BrauerGroup.mk B = α := by
      induction α using TauCeti.BrauerGroup.inductionOn with
      | h B => exact ⟨B, rfl⟩
    have hB7 : IsBrauerEquivAlg (algTensorPow B.toAlgCat 7) (AlgCat.of L L) :=
      (isBrauerEquivAlg_algTensorPow_iff L B 7).mpr (by rw [hB]; exact hα7)
    obtain ⟨x, hx⟩ := hφsurj B hB7
    refine ⟨-x, ?_⟩
    apply h2KummerToUnits_injective h7L
    rw [hmsHomL_spec, neg_neg]
    have hmk : φ_Br x = Additive.ofMul α := by
      apply Additive.toMul.injective
      exact (TauCeti.BrauerGroup.mk_eq_mk_iff.mpr hx).trans hB
    rw [hmk]
    change brauerCohomologyEquiv L
      ((brauerCohomologyEquiv L).symm ((h2KummerToUnits L 7).hom c)) = _
    exact AddEquiv.apply_symm_apply _ _
  let msHomL : MilnorK2Mod L 7 →+ H2 (AbsoluteGaloisGroup L) (KummerCoeff L 7) :=
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (KummerCoeff L 7)).symm.toAddMonoidHom.comp msHomL_cc
  refine ⟨msHomL, ?_, ?_⟩
  · intro a z
    change (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (KummerCoeff L 7)).symm (msHomL_cc (symbolMod 7 a z)) = _
    refine (congrArg (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (KummerCoeff L 7)).symm ((hmsHomL_sym a z).trans ?_)).trans
      ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
        (KummerCoeff L 7)).symm_apply_apply _)
    refine (congrArg ((kummerZMod7Pairing L).cup 1 1 (kummerClassF L h7L a))
      (kummerCharL_def L h7L hζ z)).trans ?_
    unfold kummerZMod7Pairing kummerClassF
    exact explicitAddEquiv_cup11 _ _ _ _ _ _ _ _
  · exact (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (KummerCoeff L 7)).symm.surjective.comp hmsHomL_surj

/-- Direct cocycle-level identification of the transported Kummer character on `U` with
`fixingSubgroupKummerEquivOfTrivial`, stated for an abstract extension `σ : L →ₐ[F] Fˢ`. -/
private theorem explicitMap1_kummerCharL_eq (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (L : Type) [Field L] [Algebra F L] (σ : L →ₐ[F] SeparableClosure F)
    {ζ : L} (hζ : IsPrimitiveRoot ζ 7)
    (eF : KummerCoeff F 7 ≃+ TrivialZMod7 (AbsoluteGaloisGroup F))
    (heF : ∀ ω : KummerCoeff L 7,
      (eF (kummerCoeffMapSymm F 7 L σ ω)).val = (kummerCoeffEquivTrivialZMod7L L hζ ω).val)
    (hfix : ∀ h : AbsoluteGaloisGroup F, h ∈ σ.fieldRange.fixingSubgroup →
      ∀ ξ : KummerCoeff F 7, h • ξ = ξ)
    (z : Lˣ) :
    explicitMap1 (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      σ.fieldRange.fixingSubgroup (TrivialZMod7 (AbsoluteGaloisGroup F))
      ((absoluteGaloisGroupEquivFixingSubgroup F L σ).symm :
        σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup L)
      (TrivialZMod7.toZMod.trans TrivialZMod7.toZMod.symm).toAddMonoidHom
      continuous_of_discreteTopology (fun _ _ => rfl)
      (explicitMap1Equiv (AbsoluteGaloisGroup L) (KummerCoeff L 7)
        (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
        (ContinuousMulEquiv.refl (AbsoluteGaloisGroup L))
        (kummerCoeffEquivTrivialZMod7L L hζ)
        continuous_of_discreteTopology continuous_of_discreteTopology
        (fun g x => by
          change (kummerCoeffEquivTrivialZMod7L L hζ) (g • x) =
            g • (kummerCoeffEquivTrivialZMod7L L hζ) x
          rw [TrivialZMod7.smul_eq, absoluteGaloisGroup_fixes_kummerCoeff L hζ g x])
        (Multiplicative.toAdd (kummerMap L 7 (isUnit_seven_of_isPrimitiveRoot hζ) z))) =
      fixingSubgroupKummerEquivOfTrivial σ h7 eF (fun _ _ => rfl) hfix
        (Additive.ofMul (z : powerClassQuotient Lˣ 7)) := by
  have h7L : IsUnit (7 : L) := isUnit_seven_of_isPrimitiveRoot hζ
  obtain ⟨β, hβ⟩ := exists_pow_eq_units_map h7L z
  set α : (SeparableClosure F)ˣ :=
    Units.map (separableClosureRingEquiv F L σ).toMonoidHom β
  have hα : (α : SeparableClosure F) ^ 7 = σ z := by
    change ((separableClosureRingEquiv F L σ) (β : SeparableClosure L)) ^ 7 = σ z
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hβ, Units.coe_map]
    exact separableClosureRingEquiv_algebraMap F L σ z
  have h_pt : ∀ h : σ.fieldRange.fixingSubgroup,
      kummerCoeffMapSymm F 7 L σ
        (kummerCocycle hβ ((absoluteGaloisGroupEquivFixingSubgroup F L σ).symm h)) =
      (subgroupKummerCocycle (N := σ.fieldRange.fixingSubgroup)
        (smul_pow_eq_of_mem_fixingSubgroup hα)).1 h := by
    intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [toMul_kummerCoeffMapSymm, toMul_kummerCocycle, toMul_subgroupKummerCocycle]
    apply Units.ext
    simp only [Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val, α]
    change (separableClosureRingEquiv F L σ)
        (((absoluteGaloisGroupEquivFixingSubgroup F L σ).symm h) (β : SeparableClosure L) *
          (β : SeparableClosure L)⁻¹) =
      (h : AbsoluteGaloisGroup F) ((separableClosureRingEquiv F L σ) (β : SeparableClosure L)) *
        ((separableClosureRingEquiv F L σ) (β : SeparableClosure L))⁻¹
    rw [map_mul, map_inv₀, absoluteGaloisGroupEquivFixingSubgroup_symm_apply,
      RingEquiv.apply_symm_apply]
  let U := σ.fieldRange.fixingSubgroup
  let cβ : Z1 (AbsoluteGaloisGroup L) (KummerCoeff L 7) :=
    ⟨kummerCocycle hβ, kummerCocycle_mem_Z1 hβ⟩
  let cα : Z1 U (KummerCoeff F 7) :=
    subgroupKummerCocycle (N := U) (smul_pow_eq_of_mem_fixingSubgroup hα)
  have h_L_eq : ∀ (g : AbsoluteGaloisGroup L) (x : KummerCoeff L 7),
      (kummerCoeffEquivTrivialZMod7L L hζ).toAddMonoidHom
          ((ContinuousMonoidHom.id (AbsoluteGaloisGroup L)) g • x) =
        g • (kummerCoeffEquivTrivialZMod7L L hζ).toAddMonoidHom x := fun g x => by
    change (kummerCoeffEquivTrivialZMod7L L hζ) (g • x) =
      g • (kummerCoeffEquivTrivialZMod7L L hζ) x
    rw [TrivialZMod7.smul_eq, absoluteGaloisGroup_fixes_kummerCoeff L hζ g x]
  have h_U_eq : ∀ (h : U) (ξ : KummerCoeff F 7), eF (h • ξ) = h • eF ξ := fun h ξ => by
    rw [Subgroup.smul_def, Subgroup.smul_def, hfix _ h.2, TrivialZMod7.smul_eq]
  have h_kumL : Multiplicative.toAdd (kummerMap L 7 h7L z) = (cβ : H1 _ _) :=
    (kummerMap_eq_kummerCocycleClass h7L hβ).trans (kummerCocycleClass_def hβ)
  have hLHS1 :=
    (explicitMap1Equiv_apply (AbsoluteGaloisGroup L) (KummerCoeff L 7)
      (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      (ContinuousMulEquiv.refl (AbsoluteGaloisGroup L))
      (kummerCoeffEquivTrivialZMod7L L hζ)
      continuous_of_discreteTopology continuous_of_discreteTopology h_L_eq
      (Multiplicative.toAdd (kummerMap L 7 h7L z))).trans
    ((congrArg _ h_kumL).trans
      (explicitMap1_mk (AbsoluteGaloisGroup L) (KummerCoeff L 7)
        (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
        (ContinuousMonoidHom.id (AbsoluteGaloisGroup L))
        (kummerCoeffEquivTrivialZMod7L L hζ).toAddMonoidHom
        continuous_of_discreteTopology h_L_eq cβ))
  have hLHS :=
    (congrArg (explicitMap1 (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      U (TrivialZMod7 (AbsoluteGaloisGroup F))
      ((absoluteGaloisGroupEquivFixingSubgroup F L σ).symm : U →ₜ* AbsoluteGaloisGroup L)
      (TrivialZMod7.toZMod.trans TrivialZMod7.toZMod.symm).toAddMonoidHom
      continuous_of_discreteTopology (fun _ _ => rfl)) hLHS1).trans
    (explicitMap1_mk (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      U (TrivialZMod7 (AbsoluteGaloisGroup F))
      ((absoluteGaloisGroupEquivFixingSubgroup F L σ).symm : U →ₜ* AbsoluteGaloisGroup L)
      (TrivialZMod7.toZMod.trans TrivialZMod7.toZMod.symm).toAddMonoidHom
      continuous_of_discreteTopology (fun _ _ => rfl) _)
  let fU : KummerCoeff F 7 →+[U] TrivialZMod7 (AbsoluteGaloisGroup F) :=
    { eF.toAddMonoidHom with map_smul' := h_U_eq }
  have hRHS :=
    (fixingSubgroupKummerEquivOfTrivial_apply σ h7 eF (fun _ _ => rfl) hfix
      (Additive.ofMul (z : powerClassQuotient Lˣ 7))).trans
    ((explicitCoeff1Equiv_apply U (KummerCoeff F 7) eF
        continuous_of_discreteTopology continuous_of_discreteTopology h_U_eq _).trans
      ((congrArg (explicitCoeff1 U (KummerCoeff F 7) fU continuous_of_discreteTopology)
          (fixingSubgroupKummerEquiv_ofMul_mk h7 hα)).trans
        (explicitCoeff1_mk U (KummerCoeff F 7) fU continuous_of_discreteTopology cα)))
  refine (hLHS.trans ?_).trans hRHS.symm
  apply congrArg (H1pi U (TrivialZMod7 (AbsoluteGaloisGroup F)))
  apply Subtype.ext
  funext h
  rw [cocyclesMap1_apply, cocyclesMap1_apply]
  refine Eq.trans ?_ (cocyclesMap1_apply U (KummerCoeff F 7) U
    (TrivialZMod7 (AbsoluteGaloisGroup F)) (ContinuousMonoidHom.id U) fU.toAddMonoidHom
    continuous_of_discreteTopology (fun g m => fU.map_smul g m) cα h).symm
  apply TrivialZMod7.ext
  change (kummerCoeffEquivTrivialZMod7L L hζ
      (kummerCocycle hβ ((absoluteGaloisGroupEquivFixingSubgroup F L σ).symm h))).val =
    (eF (cα.1 h)).val
  exact (heF _).symm.trans (congrArg (fun x => (eF x).val) (h_pt h))

/-- Transporting the pure-Mathlib Merkurjev–Suslin hypothesis `MerkurjevSuslinSeven L ζ hζ` into
the internal cohomological form `MerkurjevSuslinSevenCohom F h7 L ζ hζ` on
`U = L.val.fieldRange.fixingSubgroup`, via `symbolAlgebra_brauerCohomology` and
`explicitMap2_explicitCup11`. -/
theorem merkurjevSuslinSeven_to_cohom (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    [LocallyCompactSpace L.val.fieldRange.fixingSubgroup]
    (hmsL : MerkurjevSuslinSeven L ζ hζ) :
    MerkurjevSuslinSevenCohom F h7 L ζ hζ := by
  have h7L : IsUnit (7 : L) := isUnit_seven_of_isPrimitiveRoot hζ
  obtain ⟨msHomL, hmsHomL_sym, hmsHomL_surj⟩ :=
    merkurjevSuslinSeven_to_cohom_self L ζ hζ hmsL
  -- Step 3: Transport `msHomL` from `G_L` to `U = L.val.fieldRange.fixingSubgroup` via `explicitMap2Equiv`.
  let U := L.val.fieldRange.fixingSubgroup
  let eG : U ≃ₜ* AbsoluteGaloisGroup L := (absoluteGaloisGroupEquivFixingSubgroup F L L.val).symm
  let eM : KummerCoeff L 7 ≃+ KummerCoeff F 7 :=
    AddMonoidHom.toAddEquiv (kummerCoeffMapSymm F 7 L L.val) (kummerCoeffMap F 7 L L.val)
      (AddMonoidHom.ext (kummerCoeffMap_kummerCoeffMapSymm F 7 L L.val))
      (AddMonoidHom.ext (kummerCoeffMapSymm_kummerCoeffMap F 7 L L.val))
  let eZ : TrivialZMod7 (AbsoluteGaloisGroup L) ≃+ TrivialZMod7 (AbsoluteGaloisGroup F) :=
    TrivialZMod7.toZMod.trans TrivialZMod7.toZMod.symm
  let eH2 : H2 (AbsoluteGaloisGroup L) (KummerCoeff L 7) ≃+ H2 U (KummerCoeff F 7) :=
    explicitMap2Equiv (AbsoluteGaloisGroup L) (KummerCoeff L 7) U (KummerCoeff F 7) eG eM
      continuous_of_discreteTopology continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul F 7 L L.val)
  let msHom : MilnorK2Mod L 7 →+
      continuousCohomology 2 (ofDiscreteModule ℤ U (KummerCoeff F 7)) :=
    (explicitH2AddEquivContinuousCohomology U (KummerCoeff F 7)).toAddMonoidHom.comp
      (eH2.toAddMonoidHom.comp msHomL)
  refine ⟨msHom, ?_, ?_⟩
  · intro a z
    change explicitH2AddEquivContinuousCohomology U (KummerCoeff F 7)
        (eH2 (msHomL (symbolMod 7 a z))) = _
    refine (congrArg (fun x => explicitH2AddEquivContinuousCohomology U (KummerCoeff F 7) (eH2 x))
      (hmsHomL_sym a z)).trans ?_
    unfold kummerClassU kummerCharU
    refine Eq.trans ?_ (kummerZMod7PairingSubgroup_cup_explicit F U _ _).symm
    apply congrArg (explicitH2AddEquivContinuousCohomology U (KummerCoeff F 7))
    have hpair : ∀ (ω : KummerCoeff L 7) (k : TrivialZMod7 (AbsoluteGaloisGroup L)),
        kummerCoeffMapSymm F 7 L L.val (kummerZMod7Bilin L ω k) =
          kummerZMod7Bilin F (kummerCoeffMapSymm F 7 L L.val ω) (eZ.toAddMonoidHom k) := fun ω k => by
      change kummerCoeffMapSymm F 7 L L.val (k.val.val • ω) =
        k.val.val • kummerCoeffMapSymm F 7 L L.val ω
      exact map_nsmul (kummerCoeffMapSymm F 7 L L.val) k.val.val ω
    refine (explicitMap2Equiv_apply (AbsoluteGaloisGroup L) (KummerCoeff L 7) U (KummerCoeff F 7)
      eG eM continuous_of_discreteTopology continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul F 7 L L.val) _).trans ?_
    refine (explicitMap2_explicitCup11 (AbsoluteGaloisGroup L) (KummerCoeff L 7)
      (TrivialZMod7 (AbsoluteGaloisGroup L)) (KummerCoeff L 7)
      (kummerZMod7Bilin L) continuous_of_discreteTopology (kummerZMod7Bilin_equiv L)
      U (KummerCoeff F 7) (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7)
      (kummerZMod7Bilin F) continuous_of_discreteTopology
      (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k)
      (eG : U →ₜ* AbsoluteGaloisGroup L)
      (kummerCoeffMapSymm F 7 L L.val) eZ.toAddMonoidHom (kummerCoeffMapSymm F 7 L L.val)
      continuous_of_discreteTopology continuous_of_discreteTopology continuous_of_discreteTopology
      (kummerCoeffMapSymm_smul F 7 L L.val) (fun _ _ => rfl)
      (kummerCoeffMapSymm_smul F 7 L L.val) hpair _ _).trans ?_
    refine congrArg₂ (fun x y => explicitCup11 U (KummerCoeff F 7)
      (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7)
      (kummerZMod7Bilin F) continuous_of_discreteTopology
      (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k) x y) ?_ ?_
    · refine (congrArg (explicitMap1 (AbsoluteGaloisGroup L) (KummerCoeff L 7) U (KummerCoeff F 7)
          (eG : U →ₜ* AbsoluteGaloisGroup L) (kummerCoeffMapSymm F 7 L L.val)
          continuous_of_discreteTopology (kummerCoeffMapSymm_smul F 7 L L.val))
        (congrArg Multiplicative.toAdd (kummerIso_mk (K := L) (n := 7) h7L a).symm)).trans
        (fixingSubgroupKummerEquiv_apply L.val h7 (Additive.ofMul (a : powerClassQuotient Lˣ 7))).symm
    · exact explicitMap1_kummerCharL_eq F h7 L L.val hζ (kummerCoeffEquivTrivialZMod7 F hζ)
        (kummerCoeffEquivTrivialZMod7_comp_mapSymm F L hζ)
        (fixingSubgroup_fixes_kummerCoeff F hζ) z
  · exact (explicitH2AddEquivContinuousCohomology U (KummerCoeff F 7)).surjective.comp
      (eH2.surjective.comp hmsHomL_surj)

/-- Explicit form of `msHom {ι a, z}` on `H²(U, μ₇)`. -/
private theorem msHom_generator_explicit (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    [LocallyCompactSpace L.val.fieldRange.fixingSubgroup]
    (msHom : MilnorK2Mod L 7 →+
      continuousCohomology 2
        (ofDiscreteModule ℤ L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)))
    (hms_sym : ∀ a z : Lˣ, msHom (symbolMod 7 a z) =
      (kummerZMod7PairingSubgroup F L.val.fieldRange.fixingSubgroup).cup 1 1
        (kummerClassU F h7 L a) (kummerCharU F h7 L hζ z))
    (a : Fˣ) (z : Lˣ) :
    (explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)).symm
        (msHom (symbolMod 7 (Units.map (algebraMap F L : F →* L) a) z)) =
      explicitCup11 L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)
        (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7)
        (kummerZMod7Bilin F) continuous_of_discreteTopology
        (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k)
        (explicitRes1 (AbsoluteGaloisGroup F) (KummerCoeff F 7) L.val.fieldRange.fixingSubgroup
          (Multiplicative.toAdd (kummerMap F 7 h7 a)))
        (fixingSubgroupKummerEquivOfTrivial L.val h7 (kummerCoeffEquivTrivialZMod7 F hζ)
          (fun _ _ => rfl) (fixingSubgroup_fixes_kummerCoeff F hζ)
          (Additive.ofMul (z : powerClassQuotient Lˣ 7))) := by
  refine (congrArg (explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
    (KummerCoeff F 7)).symm (hms_sym (Units.map (algebraMap F L : F →* L) a) z)).trans ?_
  unfold kummerClassU kummerCharU
  refine (congrArg (explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
    (KummerCoeff F 7)).symm (kummerZMod7PairingSubgroup_cup_explicit F
      L.val.fieldRange.fixingSubgroup _ _)).trans ?_
  refine ((explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
    (KummerCoeff F 7)).symm_apply_apply _).trans ?_
  exact congrArg (fun x => explicitCup11 L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)
    (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7)
    (kummerZMod7Bilin F) continuous_of_discreteTopology
    (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k) x _)
    (explicitRes1_kummerMap F h7 L a)

/-- Core descent on a single generator `{a, z}` (`a ∈ Fˣ`, `z ∈ Lˣ`): applying `cor_{L/F}` to
`msHom {a, z}` lands in `Subgroup.closure (cyclicAlgebraSevenClasses F)` via the projection
formula (`explicitCup_projection11`) and `cyclicCupBridge`. -/
private theorem cor_ms_generator_mem (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    (hUopen : IsOpen (L.val.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup F)))
    [L.val.fieldRange.fixingSubgroup.FiniteIndex]
    [LocallyCompactSpace L.val.fieldRange.fixingSubgroup]
    (msHom : MilnorK2Mod L 7 →+
      continuousCohomology 2
        (ofDiscreteModule ℤ L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)))
    (hms_sym : ∀ a z : Lˣ, msHom (symbolMod 7 a z) =
      (kummerZMod7PairingSubgroup F L.val.fieldRange.fixingSubgroup).cup 1 1
        (kummerClassU F h7 L a) (kummerCharU F h7 L hζ z))
    (a : Fˣ) (z : Lˣ) :
    ((brauerCohomologyEquiv F).symm ((h2KummerToUnits F 7).hom
      (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
        (explicitCor2 (AbsoluteGaloisGroup F) (KummerCoeff F 7) L.val.fieldRange.fixingSubgroup hUopen
          ((explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)).symm
            (msHom (symbolMod 7 (Units.map (algebraMap F L : F →* L) a) z))))))).toMul ∈
      Subgroup.closure (cyclicAlgebraSevenClasses F) := by
  rw [msHom_generator_explicit F h7 L ζ hζ msHom hms_sym a z]
  rw [explicitCup_projection11 (G := AbsoluteGaloisGroup F) (M := KummerCoeff F 7)
    (N := TrivialZMod7 (AbsoluteGaloisGroup F)) (P := KummerCoeff F 7)
    (U := L.val.fieldRange.fixingSubgroup) (hU := hUopen) (μ := kummerZMod7Bilin F)
    (hμ := continuous_of_discreteTopology) (hequiv := kummerZMod7Bilin_equiv F)]
  set ψ_exp := explicitCor1 (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F))
    L.val.fieldRange.fixingSubgroup hUopen
    (fixingSubgroupKummerEquivOfTrivial L.val h7 (kummerCoeffEquivTrivialZMod7 F hζ)
      (fun _ _ => rfl) (fixingSubgroup_fixes_kummerCoeff F hζ)
      (Additive.ofMul (z : powerClassQuotient Lˣ 7)))
  have hcupF : (kummerZMod7Pairing F).cup 1 1 (kummerClassF F h7 a)
        (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
          (TrivialZMod7 (AbsoluteGaloisGroup F)) ψ_exp) =
      explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
        (explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
          (TrivialZMod7 (AbsoluteGaloisGroup F)) (KummerCoeff F 7) (kummerZMod7Bilin F)
          continuous_of_discreteTopology (kummerZMod7Bilin_equiv F)
          (Multiplicative.toAdd (kummerMap F 7 h7 a)) ψ_exp) := by
    unfold kummerZMod7Pairing kummerClassF
    exact explicitAddEquiv_cup11 _ _ _ _ _ _ _ _
  rw [← hcupF]
  exact cyclicCupBridge F h7 a
    (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
      (TrivialZMod7 (AbsoluteGaloisGroup F)) ψ_exp)

/-- Every element of `K₂ᴹ(L)/7` maps under `cor_{L/F} ∘ msHom` into the subgroup generated by
cyclic algebras of degree `7`, by induction on `theorem_A_K2_step_proof`. -/
private theorem cor_ms_all_mem (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp7 : p ≠ 7) (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤)
    (hUopen : IsOpen (L.val.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup F)))
    [L.val.fieldRange.fixingSubgroup.FiniteIndex]
    [LocallyCompactSpace L.val.fieldRange.fixingSubgroup]
    (msHom : MilnorK2Mod L 7 →+
      continuousCohomology 2
        (ofDiscreteModule ℤ L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)))
    (hms_sym : ∀ a z : Lˣ, msHom (symbolMod 7 a z) =
      (kummerZMod7PairingSubgroup F L.val.fieldRange.fixingSubgroup).cup 1 1
        (kummerClassU F h7 L a) (kummerCharU F h7 L hζ z))
    (w : MilnorK2Mod L 7) :
    ((brauerCohomologyEquiv F).symm ((h2KummerToUnits F 7).hom
      (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F) (KummerCoeff F 7)
        (explicitCor2 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
          L.val.fieldRange.fixingSubgroup hUopen
          ((explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
            (KummerCoeff F 7)).symm (msHom w)))))).toMul ∈
      Subgroup.closure (cyclicAlgebraSevenClasses F) := by
  let Φ : MilnorK2Mod L 7 →+ Additive (BrauerGroup.{0, 0} F) :=
    (brauerCohomologyEquiv F).symm.toAddMonoidHom.comp
      ((h2KummerToUnits F 7).hom.toAddMonoidHom.comp
        ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
            (KummerCoeff F 7)).toAddMonoidHom.comp
          ((explicitCor2 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
              L.val.fieldRange.fixingSubgroup hUopen).comp
            ((explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
                (KummerCoeff F 7)).symm.toAddMonoidHom.comp msHom))))
  change (Φ w).toMul ∈ Subgroup.closure (cyclicAlgebraSevenClasses F)
  have hw : w ∈ AddSubmonoid.closure
      {x : MilnorK2Mod L 7 | ∃ (z : Lˣ) (a : Fˣ),
        x = symbolMod 7 z (Units.map (algebraMap F L : F →* L) a)} := by
    rw [theorem_A_K2_step_proof p hp7 ζ hζ hL]
    trivial
  induction hw using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨z, a, rfl⟩
    rw [symbolMod_skew 7 z (Units.map (algebraMap F L : F →* L) a), map_neg, toMul_neg]
    exact Subgroup.inv_mem _ (cor_ms_generator_mem F h7 L ζ hζ hUopen msHom hms_sym a z)
  | zero =>
    rw [map_zero, toMul_zero]
    exact one_mem _
  | add x y _ _ hx hy =>
    rw [map_add, toMul_add]
    exact mul_mem hx hy

/-- Characteristic `p ≠ 7` descent: given `L = F(ζ) ⊆ Fˢ` and Merkurjev–Suslin on `L`, every
`α ∈ Br(F)[7]` lies in `Subgroup.closure (cyclicAlgebraSevenClasses F)`. -/
private theorem theorem_A_char_ne_seven (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp7 : p ≠ 7) (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤)
    (hmsL : MerkurjevSuslinSeven L ζ hζ) :
    brauerTorsion F 7 ≤ Subgroup.closure (cyclicAlgebraSevenClasses F) := by
  have hdvd6 : Module.finrank F L ∣ 6 := CyclotomicSeven.finrank_dvd_six hζ hL
  have hUeq : (galoisSubgroup F L L.val).toSubgroup = L.val.fieldRange.fixingSubgroup :=
    galoisSubgroup_toSubgroup F L L.val
  have hUopen : IsOpen (L.val.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup F)) := by
    rw [← hUeq]
    exact (galoisSubgroup F L L.val).isOpen
  have hUindex : L.val.fieldRange.fixingSubgroup.index = Module.finrank F L := by
    rw [← hUeq]
    exact galoisSubgroup_index F L L.val
  have : Finite (AbsoluteGaloisGroup F ⧸ L.val.fieldRange.fixingSubgroup) :=
    L.val.fieldRange.fixingSubgroup.quotient_finite_of_isOpen hUopen
  have : L.val.fieldRange.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : LocallyCompactSpace L.val.fieldRange.fixingSubgroup :=
    (L.val.fieldRange.fixingSubgroup.isClosed_of_isOpen hUopen).locallyCompactSpace
  obtain ⟨msHom, hms_sym, hms_surj⟩ := merkurjevSuslinSeven_to_cohom F h7 L ζ hζ hmsL
  intro α hα
  change α ^ 7 = 1 at hα
  have h7x : (7 : ℕ) • brauerCohomologyEquiv F (Additive.ofMul α) = 0 := by
    rw [← map_nsmul]
    have hpow : (7 : ℕ) • Additive.ofMul α = 0 := by
      apply Additive.toMul.injective
      simpa [toMul_nsmul] using hα
    rw [hpow, map_zero]
  obtain ⟨y_cc, hy_cc⟩ := (h2KummerToUnits_range h7 _).mpr h7x
  obtain ⟨y, hy⟩ := (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup F)
    (KummerCoeff F 7)).surjective y_cc
  obtain ⟨w, hw⟩ := hms_surj (explicitH2AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
    (KummerCoeff F 7) (explicitRes2 (AbsoluteGaloisGroup F) (KummerCoeff F 7)
      L.val.fieldRange.fixingSubgroup y))
  have hpow_n : α ^ (Module.finrank F L) ∈ Subgroup.closure (cyclicAlgebraSevenClasses F) := by
    have hm := cor_ms_all_mem F p hp7 h7 L ζ hζ hL hUopen msHom hms_sym w
    rw [hw, AddEquiv.symm_apply_apply, explicitCor2_comp_res2, hUindex,
      map_nsmul, map_nsmul, map_nsmul, hy, hy_cc, AddEquiv.symm_apply_apply,
      toMul_nsmul, toMul_ofMul] at hm
    exact hm
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r * Module.finrank F L) % 7 = 1 := by
    have hle : Module.finrank F L ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
    have hpos : 0 < Module.finrank F L := Module.finrank_pos
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank F L = n := ⟨_, rfl⟩
    rw [hn] at hdvd6 hle hpos ⊢
    interval_cases n
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · omega
    · omega
    · exact ⟨6, by decide⟩
  have hα_eq : α = (α ^ Module.finrank F L) ^ r := by
    rw [← pow_mul, mul_comm (Module.finrank F L) r]
    have hdiv := Nat.div_add_mod (r * Module.finrank F L) 7
    rw [hr] at hdiv
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hα, one_pow, one_mul, pow_one]
  rw [hα_eq]
  exact Subgroup.pow_mem _ hpow_n r

/-- Brauer-group subgroup formulation of Theorem A. -/
theorem theorem_A_brauerGroup {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hchar7 : ∀ [CharP F 7], CharSevenCyclicGeneration F)
    (hms : ∀ (L : Type) [Field L] [Algebra F L] (ζ : L) (hζ : IsPrimitiveRoot ζ 7),
      IntermediateField.adjoin F ({ζ} : Set L) = ⊤ → MerkurjevSuslinSeven L ζ hζ) :
    Subgroup.closure (cyclicAlgebraSevenClasses F) = brauerTorsion F 7 := by
  apply le_antisymm (closure_cyclicAlgebraSevenClasses_le_brauerTorsion F)
  by_cases hp7 : p = 7
  · subst hp7
    exact (charSevenCyclicGeneration_iff F).mp hchar7
  · have h7ne : (7 : F) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 7 := (CharP.cast_eq_zero_iff F p 7).mp (by exact_mod_cast h0)
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h1 | h7p
      · exact (Fact.out : p.Prime).ne_one h1
      · exact hp7 h7p
    have h7 : IsUnit (7 : F) := isUnit_iff_ne_zero.mpr h7ne
    obtain ⟨ζ₀, hζ₀⟩ := exists_isPrimitiveRoot_seven_sepClosure F h7
    let L : IntermediateField F (SeparableClosure F) := IntermediateField.adjoin F ({ζ₀} : Set _)
    let ζ : L := ⟨ζ₀, IntermediateField.subset_adjoin F ({ζ₀} : Set _) rfl⟩
    have hζ : IsPrimitiveRoot ζ 7 := by
      rw [IsPrimitiveRoot.iff_def] at hζ₀ ⊢
      refine ⟨Subtype.ext hζ₀.1, fun l hl => hζ₀.2 l (congrArg Subtype.val hl)⟩
    have hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hsub : L ≤ (IntermediateField.adjoin F ({ζ} : Set L)).map L.val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y rfl
        exact ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set L) rfl, rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub x.2
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have : FiniteDimensional F L := CyclotomicSeven.finiteDimensional hζ hL
    exact theorem_A_char_ne_seven F p hp7 h7 L ζ hζ hL (hms L ζ hζ hL)

/-- **Proof of Theorem A (`paper.tex`, Section 6):**
Let `F` be any field of positive characteristic. Given the two published textbook inputs from
Gille–Szamuely (`[GS, Theorem 9.1.4]` in characteristic `7`, and `[GS, Theorem 8.6.5]`
Merkurjev–Suslin for `L = F(ζ₇)` in characteristic `≠ 7`), a central simple `F`-algebra `A` is
`7`-torsion in `Br(F)` if and only if it is Brauer equivalent to a finite tensor product of cyclic
algebras of degree `7` over `F`. -/
theorem theorem_A_proof {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hchar7 : ∀ [CharP F 7], CharSevenCyclicGeneration F)
    (hms : ∀ (L : Type) [Field L] [Algebra F L] (ζ : L) (hζ : IsPrimitiveRoot ζ 7),
      IntermediateField.adjoin F ({ζ} : Set L) = ⊤ → MerkurjevSuslinSeven L ζ hζ)
    (A : CSA.{0, 0} F) :
    IsBrauerEquivAlg (algTensorPow A.toAlgCat 7) (AlgCat.of F F) ↔
      ∃ cs : List (CyclicAlgebraData F),
        IsBrauerEquivAlg A.toAlgCat (algTensorList (cs.map CyclicAlgebraData.toAlgCat)) := by
  rw [isBrauerEquivAlg_algTensorPow_iff, exists_cyclicAlgebraData_list_iff,
    theorem_A_brauerGroup p (fun [CharP F 7] => hchar7) hms]
  rfl

end AlbertCyclicSeven
