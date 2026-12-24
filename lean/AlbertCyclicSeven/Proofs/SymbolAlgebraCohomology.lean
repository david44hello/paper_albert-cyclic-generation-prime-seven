-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.SymbolAlgebra
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.SplittingField.Construction
public import TauCeti.Algebra.CrossedProduct.Comparison
public import TauCeti.FieldTheory.GaloisCohomology.BrauerTorsion
public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.FieldTheory.GaloisCohomology.Kummer

/-!
# Cohomological evaluation of degree-7 symbol algebras

Completes the non-split Kummer case for `symbolAlgebraSubalgebra L ζ z a`, bundles it as a
central simple `L`-algebra `symbolAlgebraCSA`, and proves `symbolAlgebra_brauerCohomology`:
in `H²(G_L, (Lˢ)ˣ)`, the Brauer class `[(z, a)_ζ]` equals `(h2KummerToUnits L 7).hom ((a)_L ⌣ χ_ζ(z))`.
-/

public section

namespace AlbertCyclicSeven

open Polynomial TauCeti TauCeti.ContCohomology

section KummerCharL

variable (L : Type) [Field L]

/-- Isomorphism `KummerCoeff L 7 ≃+ TrivialZMod7 (AbsoluteGaloisGroup L)` sending `ζ ↦ 1`
when `ζ ∈ L` is a primitive `7`th root of unity. -/
noncomputable def kummerCoeffEquivTrivialZMod7L {ζ : L} (hζ : IsPrimitiveRoot ζ 7) :
    KummerCoeff L 7 ≃+ TrivialZMod7 (AbsoluteGaloisGroup L) := by
  classical
  have hζ' : IsPrimitiveRoot (algebraMap L (SeparableClosure L) ζ) 7 :=
    hζ.map_of_injective (algebraMap L (SeparableClosure L)).injective
  have hmem : ∀ ω : rootsOfUnity 7 (SeparableClosure L),
      ∃! i : ZMod 7, (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure L)) ^ i.val = ω := by
    intro ω
    have hpow : ((ω : (SeparableClosure L)ˣ) : SeparableClosure L) ^ 7 = 1 := by
      have h := (mem_rootsOfUnity 7 (ω : (SeparableClosure L)ˣ)).mp ω.2
      simpa [Units.val_pow_eq_pow_val] using Units.ext_iff.mp h
    obtain ⟨i, hi_lt, hi_eq⟩ := hζ'.eq_pow_of_pow_eq_one hpow
    refine ⟨(i : ZMod 7), ?_, ?_⟩
    · apply Subtype.ext; apply Units.ext
      have hval : ((i : ZMod 7)).val = i := ZMod.val_natCast_of_lt hi_lt
      rw [hval]
      simpa using hi_eq
    · intro j hj
      have hj_eq : (algebraMap L (SeparableClosure L) ζ) ^ j.val =
          ((ω : (SeparableClosure L)ˣ) : SeparableClosure L) := by
        have h := congrArg (fun x : rootsOfUnity 7 (SeparableClosure L) =>
          ((x : (SeparableClosure L)ˣ) : SeparableClosure L)) hj
        simpa using h
      have hdiv := hζ'.pow_inj j.val_lt hi_lt (hj_eq.trans hi_eq.symm)
      rw [← ZMod.natCast_zmod_val j, hdiv]
  refine
    { toFun := fun ω => ⟨(hmem ω.toMul).choose⟩
      invFun := fun k => Additive.ofMul ((hζ'.toRootsOfUnity) ^ k.val.val)
      left_inv := fun ω => by
        apply Additive.toMul.injective
        exact (hmem ω.toMul).choose_spec.1
      right_inv := fun k => by
        ext
        exact ((hmem _).choose_spec.2 k.val rfl).symm
      map_add' := fun ω₁ ω₂ => by
        ext
        set k₁ : ZMod 7 := (hmem ω₁.toMul).choose
        set k₂ : ZMod 7 := (hmem ω₂.toMul).choose
        have h1 : (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure L)) ^ k₁.val = ω₁.toMul :=
          (hmem ω₁.toMul).choose_spec.1
        have h2 : (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure L)) ^ k₂.val = ω₂.toMul :=
          (hmem ω₂.toMul).choose_spec.1
        change (hmem (ω₁ + ω₂).toMul).choose = k₁ + k₂
        symm
        apply (hmem (ω₁ + ω₂).toMul).choose_spec.2
        have hadd : (ω₁ + ω₂).toMul = ω₁.toMul * ω₂.toMul := rfl
        rw [hadd, ← h1, ← h2, ← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod (k₁.val + k₂.val) 7
        have h7 : (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure L)) ^ 7 = 1 := by
          apply Subtype.ext; apply Units.ext
          simpa using hζ'.pow_eq_one
        conv_rhs => rw [← hdiv, pow_add, pow_mul, h7, one_pow, one_mul] }

theorem kummerCoeffEquivTrivialZMod7L_symm_val {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (k : ZMod 7) :
    ((((kummerCoeffEquivTrivialZMod7L L hζ).symm ⟨k⟩).toMul : (SeparableClosure L)ˣ) :
      SeparableClosure L) = algebraMap L (SeparableClosure L) (ζ ^ k.val) := by
  unfold kummerCoeffEquivTrivialZMod7L
  simp [map_pow]

/-- Every `g : AbsoluteGaloisGroup L` acts trivially on `KummerCoeff L 7` when `ζ ∈ L`. -/
theorem absoluteGaloisGroup_fixes_kummerCoeff {ζ : L} (hζ : IsPrimitiveRoot ζ 7)
    (g : AbsoluteGaloisGroup L) (ξ : KummerCoeff L 7) : g • ξ = ξ := by
  have hζ' : IsPrimitiveRoot (algebraMap L (SeparableClosure L) ζ) 7 :=
    hζ.map_of_injective (algebraMap L (SeparableClosure L)).injective
  have hpow : ((ξ.toMul : (SeparableClosure L)ˣ) : SeparableClosure L) ^ 7 = 1 := by
    have hm := (mem_rootsOfUnity 7 (ξ.toMul : (SeparableClosure L)ˣ)).mp ξ.toMul.2
    simpa [Units.val_pow_eq_pow_val] using Units.ext_iff.mp hm
  obtain ⟨i, _, hi⟩ := hζ'.eq_pow_of_pow_eq_one hpow
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change g ((ξ.toMul : (SeparableClosure L)ˣ) : SeparableClosure L) = _
  rw [← hi, map_pow, AlgEquiv.commutes]

/-- The Kummer character `χ_ζ(z) ∈ H¹(G_L, ℤ/7)` for `z ∈ Lˣ` when `ζ ∈ L`. -/
noncomputable def kummerCharL (h7 : IsUnit (7 : L)) {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (z : Lˣ) :
    continuousCohomology 1
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))) :=
  explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
    (TrivialZMod7 (AbsoluteGaloisGroup L))
    (explicitMap1Equiv (AbsoluteGaloisGroup L) (KummerCoeff L 7)
      (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      (ContinuousMulEquiv.refl (AbsoluteGaloisGroup L))
      (kummerCoeffEquivTrivialZMod7L L hζ)
      continuous_of_discreteTopology continuous_of_discreteTopology
      (fun g x => by
        change (kummerCoeffEquivTrivialZMod7L L hζ) (g • x) =
          g • (kummerCoeffEquivTrivialZMod7L L hζ) x
        rw [TrivialZMod7.smul_eq, absoluteGaloisGroup_fixes_kummerCoeff L hζ g x])
      (Multiplicative.toAdd (kummerMap L 7 h7 z)))

theorem kummerCharL_def (h7 : IsUnit (7 : L)) {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (z : Lˣ) :
    kummerCharL L h7 hζ z =
      explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
        (TrivialZMod7 (AbsoluteGaloisGroup L))
        (explicitMap1Equiv (AbsoluteGaloisGroup L) (KummerCoeff L 7)
          (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
          (ContinuousMulEquiv.refl (AbsoluteGaloisGroup L))
          (kummerCoeffEquivTrivialZMod7L L hζ)
          continuous_of_discreteTopology continuous_of_discreteTopology
          (fun g x => by
            change (kummerCoeffEquivTrivialZMod7L L hζ) (g • x) =
              g • (kummerCoeffEquivTrivialZMod7L L hζ) x
            rw [TrivialZMod7.smul_eq, absoluteGaloisGroup_fixes_kummerCoeff L hζ g x])
          (Multiplicative.toAdd (kummerMap L 7 h7 z))) := by
  unfold kummerCharL
  rfl

end KummerCharL

section NonSplitAndCSA

variable (L : Type) [Field L] (ζ : L) (hζ : IsPrimitiveRoot ζ 7)

/-- Given a degree-`7` cyclic Galois extension `E / L` generated by `αE` with `αE⁷ = z` and
generator `γ(αE) = ζ⁻¹ αE`, `(z, a)_ζ ≃ₐ[L] CyclicAlgebra L E hdeg γ hγ a`. -/
private noncomputable def symbolAlgebraEquivCyclicOfGen
    {E : Type} [Field E] [Algebra L E] [FiniteDimensional L E] [IsGalois L E]
    (hdeg : Module.finrank L E = 7) (γ : E ≃ₐ[L] E) (hγ : Subgroup.zpowers γ = ⊤)
    (z a : Lˣ) (αE : E) (hαE_pow : αE ^ 7 = algebraMap L E (z : L))
    (hγ_α : γ αE = algebraMap L E ζ⁻¹ * αE)
    (hgen : Algebra.adjoin L {αE} = (⊤ : Subalgebra L E)) :
    symbolAlgebraSubalgebra L ζ z a ≃ₐ[L] CyclicAlgebra L E hdeg γ hγ a := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hγ7 : γ ^ 7 = 1 := by
    rw [← orderOf_eq_seven L E hdeg hγ]
    exact pow_orderOf_eq_one γ
  let u_cyc : cyclicAlgebraSubalgebra L E γ a :=
    ⟨cyclicDiagEmbed L E γ αE, Algebra.subset_adjoin (R := L) (Or.inl ⟨αE, rfl⟩)⟩
  let v_cyc : cyclicAlgebraSubalgebra L E γ a :=
    ⟨cyclicShiftMat L E a, Algebra.subset_adjoin (R := L) (Or.inr rfl)⟩
  have hu_cyc : u_cyc ^ 7 = algebraMap L (cyclicAlgebraSubalgebra L E γ a) (z : L) := by
    apply Subtype.ext
    change (cyclicDiagEmbedAlgHom L E γ αE) ^ 7 = algebraMap L (Matrix (Fin 7) (Fin 7) E) (z : L)
    rw [← map_pow, hαE_pow, AlgHom.commutes]
  have hv_cyc : v_cyc ^ 7 = algebraMap L (cyclicAlgebraSubalgebra L E γ a) (a : L) := by
    apply Subtype.ext
    simpa [v_cyc] using cyclicShiftMat_pow_seven L E a
  have huv_cyc : u_cyc * v_cyc = ζ • (v_cyc * u_cyc) := by
    apply Subtype.ext
    change cyclicDiagEmbed L E γ αE * cyclicShiftMat L E a =
      ζ • (cyclicShiftMat L E a * cyclicDiagEmbed L E γ αE)
    have hsm : cyclicDiagEmbed L E γ (ζ⁻¹ • αE) = ζ⁻¹ • cyclicDiagEmbed L E γ αE :=
      map_smul (cyclicDiagEmbedAlgHom L E γ) ζ⁻¹ αE
    rw [cyclicShiftMat_mul_cyclicDiagEmbed L E γ hγ7 a αE, hγ_α, ← Algebra.smul_def,
      hsm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hζ0, one_smul]
  let Ψ := symbolAlgebraHom L ζ hζ z a u_cyc v_cyc hu_cyc hv_cyc huv_cyc
  have hu_mem : u_cyc ∈ Ψ.range :=
    ⟨symU L ζ z a, symbolAlgebraHom_symU L ζ hζ z a u_cyc v_cyc hu_cyc hv_cyc huv_cyc⟩
  have hv_mem : v_cyc ∈ Ψ.range :=
    ⟨symV L ζ z a, symbolAlgebraHom_symV L ζ hζ z a u_cyc v_cyc hu_cyc hv_cyc huv_cyc⟩
  let diagSub : E →ₐ[L] cyclicAlgebraSubalgebra L E γ a :=
    { toFun := fun x => ⟨cyclicDiagEmbed L E γ x,
        Algebra.subset_adjoin (R := L) (Or.inl ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (cyclicDiagEmbedAlgHom L E γ).map_one'
      map_mul' := fun x y => Subtype.ext ((cyclicDiagEmbedAlgHom L E γ).map_mul' x y)
      map_zero' := Subtype.ext (cyclicDiagEmbedAlgHom L E γ).map_zero'
      map_add' := fun x y => Subtype.ext ((cyclicDiagEmbedAlgHom L E γ).map_add' x y)
      commutes' := fun c => Subtype.ext ((cyclicDiagEmbedAlgHom L E γ).commutes' c) }
  have hdiag_mem : ∀ x : E, diagSub x ∈ Ψ.range := by
    intro x
    have hx : x ∈ Algebra.adjoin L {αE} := by rw [hgen]; trivial
    have hle : Algebra.adjoin L {αE} ≤ Ψ.range.comap diagSub := by
      rw [Algebra.adjoin_le_iff]
      rintro y rfl
      exact hu_mem
    exact hle hx
  have hΨ_surj : Function.Surjective Ψ := by
    intro y
    have hsub : cyclicAlgebraSubalgebra L E γ a ≤
        Ψ.range.map (cyclicAlgebraSubalgebra L E γ a).val := by
      change Algebra.adjoin L (Set.range (cyclicDiagEmbed L E γ) ∪ {cyclicShiftMat L E a}) ≤ _
      rw [Algebra.adjoin_le_iff]
      rintro M (⟨x, rfl⟩ | rfl)
      · exact ⟨diagSub x, hdiag_mem x, rfl⟩
      · exact ⟨v_cyc, hv_mem, rfl⟩
    obtain ⟨w, hw, hwy⟩ := hsub y.2
    have : w = y := Subtype.ext hwy
    rwa [← this]
  let e_sub := cyclicAlgebraEquivSubalgebra L E hdeg γ hγ a
  have _ : FiniteDimensional L (symbolAlgebraSubalgebra L ζ z a) :=
    (symbolAlgebraBasis L ζ hζ z a).finiteDimensional_of_finite
  have _ : FiniteDimensional L (cyclicAlgebraSubalgebra L E γ a) :=
    e_sub.toLinearEquiv.finiteDimensional
  have hdim_eq : Module.finrank L (symbolAlgebraSubalgebra L ζ z a) =
      Module.finrank L (cyclicAlgebraSubalgebra L E γ a) := by
    rw [symbolAlgebra_finrank L ζ hζ z a, ← e_sub.toLinearEquiv.finrank_eq,
      cyclicAlgebra_finrank L E hdeg γ hγ a]
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ.toLinearMap) hdim_eq).mpr
      hΨ_surj, hΨ_surj⟩
  exact (AlgEquiv.ofBijective Ψ hΨ_bij).trans e_sub.symm

/-- Given `α ∈ (Lˢ)ˣ` with `α⁷ = z` and `hrest_all` relating `g|_{E}` to `γ`, the inflated cyclic
cocycle `(E / L, γ, a)` equals `(h2KummerToUnits L 7).hom ((a)_L ⌣ χ_ζ(z))`. -/
private theorem nonSplit_cohom_step (z a : Lˣ) (h7L : IsUnit (7 : L))
    {α : (SeparableClosure L)ˣ}
    (hα : α ^ 7 = Units.map (algebraMap L (SeparableClosure L)).toMonoidHom z)
    (E : IntermediateField L (SeparableClosure L)) [FiniteDimensional L E] [IsGalois L E]
    (hdeg : Module.finrank L E = 7) (γ : E ≃ₐ[L] E) (hγ : Subgroup.zpowers γ = ⊤)
    (hrest_all : ∀ g : AbsoluteGaloisGroup L,
      AlgEquiv.restrictNormalHom E g =
        γ ^ (-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val) :
    (cyclicTwoCocycle L E hdeg γ hγ a).inflateClass E =
      (h2KummerToUnits L 7).hom
        ((kummerZMod7Pairing L).cup 1 1 (kummerClassF L h7L a) (kummerCharL L h7L hζ z)) := by
  let eCoeff := kummerCoeffEquivTrivialZMod7L L hζ
  have heCoeff_eq : ∀ (g : AbsoluteGaloisGroup L) (x : KummerCoeff L 7),
      eCoeff.toAddMonoidHom ((ContinuousMonoidHom.id (AbsoluteGaloisGroup L)) g • x) =
        g • eCoeff.toAddMonoidHom x := fun g x => by
    change eCoeff (g • x) = g • eCoeff x
    rw [TrivialZMod7.smul_eq, absoluteGaloisGroup_fixes_kummerCoeff L hζ g x]
  let c0 : Z1 (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L)) :=
    cocyclesMap1 (AbsoluteGaloisGroup L) (KummerCoeff L 7)
      (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup L))
      eCoeff.toAddMonoidHom continuous_of_discreteTopology heCoeff_eq
      ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩
  have hc0_class : explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (TrivialZMod7 (AbsoluteGaloisGroup L)) (c0 : H1 _ _) = kummerCharL L h7L hζ z := by
    unfold kummerCharL
    apply congrArg (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (TrivialZMod7 (AbsoluteGaloisGroup L)))
    rw [kummerMap_eq_kummerCocycleClass h7L hα, kummerCocycleClass_def, explicitMap1Equiv_apply]
    exact (explicitMap1_mk (AbsoluteGaloisGroup L) (KummerCoeff L 7)
      (AbsoluteGaloisGroup L) (TrivialZMod7 (AbsoluteGaloisGroup L))
      (ContinuousMonoidHom.id (AbsoluteGaloisGroup L))
      eCoeff.toAddMonoidHom continuous_of_discreteTopology heCoeff_eq
      ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩).symm
  have hexp : ∀ g : AbsoluteGaloisGroup L,
      (cyclicExp L E hdeg hγ (AlgEquiv.restrictNormalHom E g)).val = ((-c0).1 g).val.val := by
    intro g
    have hrest := hrest_all g
    have hc0g : c0.1 g = eCoeff (kummerCocycle hα g) := by
      dsimp only [c0]
      rw [cocyclesMap1_apply]
      rfl
    have hneg_eq : ((-c0).1 g).val =
        -(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val := by
      change (-(c0.1 g)).val = _
      rw [hc0g]
      rfl
    rw [hneg_eq]
    have heq := (cyclicExp_eq_iff L E hdeg hγ
      (i := ⟨(-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val,
        (-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val_lt⟩)).mpr hrest.symm
    exact congrArg Fin.val heq
  have hcohom := h2KummerToUnits_cup_eq_inflateClass L h7L a⁻¹ (-c0) E hdeg γ hγ hexp
  rw [inv_inv] at hcohom
  have hneg_c0 : explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (TrivialZMod7 (AbsoluteGaloisGroup L)) ((-c0 : Z1 _ _) : H1 _ _) =
      -kummerCharL L h7L hζ z := by
    rw [← hc0_class, ← map_neg (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup L)
      (TrivialZMod7 (AbsoluteGaloisGroup L)))]
    exact congrArg _ (map_neg (H1pi (AbsoluteGaloisGroup L)
      (TrivialZMod7 (AbsoluteGaloisGroup L))) c0)
  have hneg_a : kummerClassF L h7L a⁻¹ = -kummerClassF L h7L a := by
    unfold kummerClassF
    rw [map_inv, toAdd_inv, map_neg]
  rw [hneg_c0, hneg_a] at hcohom
  have hcup_neg : (kummerZMod7Pairing L).cup 1 1 (-kummerClassF L h7L a) (-kummerCharL L h7L hζ z) =
      (kummerZMod7Pairing L).cup 1 1 (kummerClassF L h7L a) (kummerCharL L h7L hζ z) := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [hcup_neg] at hcohom
  exact hcohom.symm

/-- Galois action of `g ∈ G_L` on a `7`th root `α` in `Lˢ` via `kummerCocycle hα g`. -/
private theorem kummer_galois_action (z : Lˣ) {α : (SeparableClosure L)ˣ}
    (hα : α ^ 7 = Units.map (algebraMap L (SeparableClosure L)).toMonoidHom z)
    (g : AbsoluteGaloisGroup L) :
    g (α : SeparableClosure L) =
      algebraMap L (SeparableClosure L)
        (ζ⁻¹ ^ (-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val) *
        (α : SeparableClosure L) := by
  set k : ZMod 7 := (kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val
  have hcoeff_left : (kummerCoeffEquivTrivialZMod7L L hζ).symm ⟨k⟩ = kummerCocycle hα g :=
    (kummerCoeffEquivTrivialZMod7L L hζ).symm_apply_apply _
  have hζ'_pow : (((kummerCocycle hα g).toMul : (SeparableClosure L)ˣ) : SeparableClosure L) =
      algebraMap L (SeparableClosure L) (ζ ^ k.val) := by
    rw [← hcoeff_left]
    exact kummerCoeffEquivTrivialZMod7L_symm_val L hζ k
  have hkc : g (α : SeparableClosure L) * ((α : SeparableClosure L))⁻¹ =
      (((kummerCocycle hα g).toMul : (SeparableClosure L)ˣ) : SeparableClosure L) := by
    have h1 := congrArg (fun u : (SeparableClosure L)ˣ => (u : SeparableClosure L))
      (toMul_kummerCocycle hα g)
    have h2 : g (α : SeparableClosure L) * ((α : SeparableClosure L))⁻¹ =
        ((g • α * α⁻¹ : (SeparableClosure L)ˣ) : SeparableClosure L) := by
      simp [Units.val_mul, Units.val_inv_eq_inv_val]
    exact h2.trans h1.symm
  rw [hζ'_pow] at hkc
  have hneg_pow : ζ⁻¹ ^ (-k).val = ζ ^ k.val := by
    have hsum : (k + (-k) : ZMod 7) = 0 := add_neg_cancel _
    have hmod : (k.val + (-k).val) % 7 = 0 := by
      have := congrArg ZMod.val hsum
      rwa [ZMod.val_add, ZMod.val_zero] at this
    have h7 : ζ ^ (k.val + (-k).val) = 1 := by
      rw [← Nat.div_add_mod (k.val + (-k).val) 7, hmod, add_zero,
        pow_mul, hζ.pow_eq_one, one_pow]
    have hmul : ζ ^ k.val * ζ ^ (-k).val = 1 := by rwa [← pow_add]
    have hinv : (ζ ^ (-k).val)⁻¹ = ζ ^ k.val := inv_eq_of_mul_eq_one_left hmul
    rwa [inv_pow]
  rw [hneg_pow, ← hkc, mul_assoc, inv_mul_cancel₀ α.ne_zero, mul_one]

/-- Constructs the degree-`7` cyclic Kummer extension `E = L(α) ⊆ Lˢ` and generator `γ(α) = ζ⁻¹ α`
when `z ∈ Lˣ` is not a `7`th power in `Lˣ`. -/
private theorem exists_kummer_cyclic_ext (z : Lˣ) (hz : ∀ w : Lˣ, w ^ 7 ≠ z) :
    ∃ (α : (SeparableClosure L)ˣ)
      (hα : α ^ 7 = Units.map (algebraMap L (SeparableClosure L)).toMonoidHom z)
      (E : IntermediateField L (SeparableClosure L)) (_ : FiniteDimensional L E) (_ : IsGalois L E)
      (_ : Module.finrank L E = 7) (γ : E ≃ₐ[L] E) (_ : Subgroup.zpowers γ = ⊤) (αE : E),
      αE ^ 7 = algebraMap L E (z : L) ∧
      γ αE = algebraMap L E ζ⁻¹ * αE ∧
      Algebra.adjoin L {αE} = (⊤ : Subalgebra L E) ∧
      ∀ g : AbsoluteGaloisGroup L,
        AlgEquiv.restrictNormalHom E g =
          γ ^ (-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val := by
  have h7L : IsUnit (7 : L) := isUnit_seven_of_isPrimitiveRoot hζ
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map h7L z
  have hα_pow : ((α : SeparableClosure L) ^ 7) = algebraMap L (SeparableClosure L) (z : L) := by
    have := congrArg (fun u : (SeparableClosure L)ˣ => (u : SeparableClosure L)) hα
    simpa [Units.val_pow_eq_pow_val] using this
  let E : IntermediateField L (SeparableClosure L) :=
    IntermediateField.adjoin L {(α : SeparableClosure L)}
  let αE : E := ⟨(α : SeparableClosure L), IntermediateField.subset_adjoin L _ rfl⟩
  have hαE_pow : αE ^ 7 = algebraMap L E (z : L) := Subtype.ext hα_pow
  have hirr : Irreducible (X ^ 7 - C (z : L) : L[X]) := irreducible_X_pow_seven_sub_C L ζ hζ hz
  have hmonic : (X ^ 7 - C (z : L) : L[X]).Monic := monic_X_pow_sub_C (z : L) (by norm_num)
  have hint : IsIntegral L (α : SeparableClosure L) :=
    ⟨X ^ 7 - C (z : L), hmonic, by simp [hα_pow]⟩
  have hmin : minpoly L (α : SeparableClosure L) = X ^ 7 - C (z : L) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα_pow]) hmonic).symm
  have hfinE : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional hint
  have hdeg : Module.finrank L E = 7 := by
    rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  have _ : Algebra.IsSeparable L E :=
    Algebra.isSeparable_tower_bot_of_isSeparable L E (SeparableClosure L)
  let pb := IntermediateField.adjoin.powerBasis hint
  have hpb_gen : pb.gen = αE := IntermediateField.adjoin.powerBasis_gen hint
  have hgenE : Algebra.adjoin L {αE} = (⊤ : Subalgebra L E) := by
    rw [← hpb_gen]
    exact pb.adjoin_gen_eq_top
  have hfactorE : (X ^ 7 - C (z : L) : L[X]).map (algebraMap L E) =
      ∏ k : Fin 7, (X - C (algebraMap L E (ζ ^ k.val) * αE)) := by
    set P : E[X] := ∏ k : Fin 7, (X - C (algebraMap L E (ζ ^ k.val) * αE))
    have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hP_deg : P.natDegree = 7 := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    set Q : E[X] := (X ^ 7 - C (z : L) : L[X]).map (algebraMap L E)
    have hQ_eq : Q = X ^ 7 - C (algebraMap L E (z : L)) := by
      simp [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hQ_monic : Q.Monic := by rw [hQ_eq]; exact monic_X_pow_sub_C _ (by norm_num)
    have hQ_deg : Q.natDegree = 7 := by rw [hQ_eq]; exact natDegree_X_pow_sub_C
    have hroot : ∀ k : Fin 7, Q.IsRoot (algebraMap L E (ζ ^ k.val) * αE) := by
      intro k
      rw [Polynomial.IsRoot, hQ_eq]
      simp only [eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← map_pow, hαE_pow]
      rw [← pow_mul, mul_comm k.val 7, pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul, sub_self]
    have hαE_ne : αE ≠ 0 := fun h0 => α.ne_zero (congrArg Subtype.val h0)
    have hinj : Function.Injective (fun k : Fin 7 => algebraMap L E (ζ ^ k.val) * αE) := by
      intro i j hij
      have hpow : ζ ^ i.val = ζ ^ j.val :=
        (algebraMap L E).injective (mul_right_cancel₀ hαE_ne hij)
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt hpow)
    have hdvd : P ∣ Q := by
      refine Finset.prod_dvd_of_coprime ?_ (fun k _ => dvd_iff_isRoot.mpr (hroot k))
      intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun heq => hij (hinj heq))))
    exact eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hdvd (by rw [hQ_deg, hP_deg])
  have hsplitE : Polynomial.IsSplittingField L E (X ^ 7 - C (z : L)) := by
    refine ⟨?_, ?_⟩
    · rw [hfactorE]
      exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
    · rw [eq_top_iff]
      have hα_root : αE ∈ (X ^ 7 - C (z : L) : L[X]).rootSet E := by
        rw [Polynomial.mem_rootSet_of_ne hmonic.ne_zero]
        simp [Polynomial.aeval_def, hαE_pow]
      intro x _
      have hx : x ∈ Algebra.adjoin L {αE} := by rw [hgenE]; trivial
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_root) hx
  have _ : Normal L E := Normal.of_isSplittingField (X ^ 7 - C (z : L))
  have hgalE : IsGalois L E := {}
  have haeval_αE : aeval pb.gen (X ^ 7 - C (z : L) : L[X]) = 0 := by
    rw [hpb_gen, map_sub, aeval_X_pow, aeval_C, hαE_pow, sub_self]
  have hmin_pb : minpoly L pb.gen = X ^ 7 - C (z : L) :=
    (minpoly.eq_of_irreducible_of_monic hirr haeval_αE hmonic).symm
  have hroot_γ : aeval (algebraMap L E ζ⁻¹ * αE) (minpoly L pb.gen) = 0 := by
    rw [hmin_pb, map_sub, aeval_X_pow, aeval_C, mul_pow, ← map_pow, inv_pow, hζ.pow_eq_one,
      inv_one, map_one, one_mul, hαE_pow, sub_self]
  let γ_hom : E →ₐ[L] E := pb.lift (algebraMap L E ζ⁻¹ * αE) hroot_γ
  have hγ_inj : Function.Injective γ_hom := RingHom.injective γ_hom.toRingHom
  have hγ_bij : Function.Bijective γ_hom :=
    ⟨hγ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := γ_hom.toLinearMap) rfl).mp hγ_inj⟩
  let γ : E ≃ₐ[L] E := AlgEquiv.ofBijective γ_hom hγ_bij
  have hγ_α : γ αE = algebraMap L E ζ⁻¹ * αE := by
    rw [← hpb_gen]
    exact pb.lift_gen _ hroot_γ
  have hγ_pow_α : ∀ k : ℕ, (γ ^ k) αE = algebraMap L E (ζ⁻¹ ^ k) * αE := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hγ_α, pow_succ', map_mul]
      ring
  have hγ7 : γ ^ 7 = 1 := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply pb.algHom_ext
    rw [hpb_gen]
    change (γ ^ 7) αE = αE
    rw [hγ_pow_α, inv_pow, hζ.pow_eq_one, inv_one, map_one, one_mul]
  have hord_γ : orderOf γ = 7 := by
    have hdvd : orderOf γ ∣ 7 := orderOf_dvd_of_pow_eq_one hγ7
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hdvd with h1 | h7
    · exfalso
      have hγ1 : γ = 1 := orderOf_eq_one_iff.mp h1
      have hαeq := hγ_α
      rw [hγ1, AlgEquiv.one_apply] at hαeq
      have hαE_ne : αE ≠ 0 := fun h0 => α.ne_zero (congrArg Subtype.val h0)
      have hinv1 : ζ⁻¹ = 1 := (algebraMap L E).injective
        (mul_right_cancel₀ hαE_ne (by simpa using hαeq.symm))
      exact hζ.ne_one (by norm_num) (inv_eq_one.mp hinv1)
    · exact h7
  have hγ : Subgroup.zpowers γ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_γ, IsGalois.card_aut_eq_finrank, hdeg]
  have hrest_all : ∀ g : AbsoluteGaloisGroup L,
      AlgEquiv.restrictNormalHom E g =
        γ ^ (-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val := by
    intro g
    apply AlgEquiv.coe_toAlgHom_injective
    apply pb.algHom_ext
    rw [hpb_gen]
    apply Subtype.ext
    change ((AlgEquiv.restrictNormalHom E g) αE : SeparableClosure L) =
      ((γ ^ (-(kummerCoeffEquivTrivialZMod7L L hζ (kummerCocycle hα g)).val).val) αE :
        SeparableClosure L)
    rw [hγ_pow_α]
    have hL_act : ((AlgEquiv.restrictNormalHom E g) αE : SeparableClosure L) =
        g (α : SeparableClosure L) := AlgEquiv.restrictNormal_commutes g E αE
    rw [hL_act]
    exact kummer_galois_action L ζ hζ z hα g
  exact ⟨α, hα, E, hfinE, hgalE, hdeg, γ, hγ, αE, hαE_pow, hγ_α, hgenE, hrest_all⟩

/-- When `z` is not a `7`th power in `Lˣ`, `(z, a)_ζ` is isomorphic to a degree-`7` cyclic algebra
`(E / L, γ, a)` over `E = L(z^{1/7}) ⊆ Lˢ`, and its inflated `2`-cocycle equals `(a)_L ⌣ χ_ζ(z)`. -/
theorem symbolAlgebra_nonSplit_equiv_and_cohom (z a : Lˣ) (hz : ∀ w : Lˣ, w ^ 7 ≠ z) :
    ∃ (E : IntermediateField L (SeparableClosure L)) (_ : FiniteDimensional L E) (_ : IsGalois L E)
      (hdeg : Module.finrank L E = 7) (γ : E ≃ₐ[L] E) (hγ : Subgroup.zpowers γ = ⊤),
      Nonempty (symbolAlgebraSubalgebra L ζ z a ≃ₐ[L] CyclicAlgebra L E hdeg γ hγ a) ∧
      (cyclicTwoCocycle L E hdeg γ hγ a).inflateClass E =
        (h2KummerToUnits L 7).hom
          ((kummerZMod7Pairing L).cup 1 1
            (kummerClassF L (isUnit_seven_of_isPrimitiveRoot hζ) a)
            (kummerCharL L (isUnit_seven_of_isPrimitiveRoot hζ) hζ z)) := by
  obtain ⟨α, hα, E, hfinE, hgalE, hdeg, γ, hγ, αE, hαE_pow, hγ_α, hgenE, hrest_all⟩ :=
    exists_kummer_cyclic_ext L ζ hζ z hz
  exact ⟨E, hfinE, hgalE, hdeg, γ, hγ,
    ⟨symbolAlgebraEquivCyclicOfGen L ζ hζ hdeg γ hγ z a αE hαE_pow hγ_α hgenE⟩,
    nonSplit_cohom_step L ζ hζ z a (isUnit_seven_of_isPrimitiveRoot hζ) hα E hdeg γ hγ hrest_all⟩

include hζ in
/-- Every degree-`7` symbol algebra `(z, a)_ζ` is central over `L`. -/
theorem symbolAlgebra_isCentral (z a : Lˣ) :
    Algebra.IsCentral L (symbolAlgebraSubalgebra L ζ z a) := by
  by_cases h : ∃ w : Lˣ, w ^ 7 = z
  · obtain ⟨w, hw⟩ := h
    exact isCentral_of_algEquiv (symbolAlgebraEquivMatrixOfPow L ζ hζ z a w hw).symm
  · push Not at h
    obtain ⟨E, _, _, _, γ, _, ⟨e⟩, _⟩ := symbolAlgebra_nonSplit_equiv_and_cohom L ζ hζ z a h
    exact isCentral_of_algEquiv e.symm

include hζ in
/-- Every degree-`7` symbol algebra `(z, a)_ζ` is a simple ring. -/
theorem symbolAlgebra_isSimpleRing (z a : Lˣ) :
    IsSimpleRing (symbolAlgebraSubalgebra L ζ z a) := by
  by_cases h : ∃ w : Lˣ, w ^ 7 = z
  · obtain ⟨w, hw⟩ := h
    exact isSimpleRing_of_ringEquiv
      (symbolAlgebraEquivMatrixOfPow L ζ hζ z a w hw).symm.toRingEquiv
  · push Not at h
    obtain ⟨E, _, _, _, γ, _, ⟨e⟩, _⟩ := symbolAlgebra_nonSplit_equiv_and_cohom L ζ hζ z a h
    exact isSimpleRing_of_ringEquiv e.symm.toRingEquiv

include hζ in
/-- Every degree-`7` symbol algebra `(z, a)_ζ` is finite-dimensional over `L`. -/
theorem symbolAlgebra_finiteDimensional (z a : Lˣ) :
    FiniteDimensional L (symbolAlgebraSubalgebra L ζ z a) :=
  (symbolAlgebraBasis L ζ hζ z a).finiteDimensional_of_finite

include hζ in
/-- `symbolAlgebraSubalgebra L ζ z a` bundled as a central simple `L`-algebra (`CSA L`),
with underlying `toAlgCat` definitionally equal to `AlgCat.of L (symbolAlgebraSubalgebra L ζ z a)`. -/
noncomputable def symbolAlgebraCSA (z a : Lˣ) : CSA.{0, 0} L :=
  haveI : Algebra.IsCentral L (symbolAlgebraSubalgebra L ζ z a) :=
    symbolAlgebra_isCentral L ζ hζ z a
  haveI : IsSimpleRing (symbolAlgebraSubalgebra L ζ z a) :=
    symbolAlgebra_isSimpleRing L ζ hζ z a
  haveI : FiniteDimensional L (symbolAlgebraSubalgebra L ζ z a) :=
    symbolAlgebra_finiteDimensional L ζ hζ z a
  CSA.of L (symbolAlgebraSubalgebra L ζ z a)

include hζ in
theorem symbolAlgebraCSA_toAlgCat (z a : Lˣ) :
    (symbolAlgebraCSA L ζ hζ z a).toAlgCat = AlgCat.of L (symbolAlgebraSubalgebra L ζ z a) := by
  unfold symbolAlgebraCSA
  rfl

/-- **Cohomological evaluation of the degree-7 symbol algebra `(z, a)_ζ`:**
In `H²(G_L, (Lˢ)ˣ)`, the Brauer class `[(z, a)_ζ]` equals `(a)_L ⌣ χ_ζ(z)`. -/
theorem symbolAlgebra_brauerCohomology (z a : Lˣ) :
    brauerCohomologyEquiv L (Additive.ofMul (TauCeti.BrauerGroup.mk (symbolAlgebraCSA L ζ hζ z a))) =
      (h2KummerToUnits L 7).hom
        ((kummerZMod7Pairing L).cup 1 1
          (kummerClassF L (isUnit_seven_of_isPrimitiveRoot hζ) a)
          (kummerCharL L (isUnit_seven_of_isPrimitiveRoot hζ) hζ z)) := by
  have h7L : IsUnit (7 : L) := isUnit_seven_of_isPrimitiveRoot hζ
  by_cases h : ∃ w : Lˣ, w ^ 7 = z
  · obtain ⟨w, hw⟩ := h
    let e := symbolAlgebraEquivMatrixOfPow L ζ hζ z a w hw
    have hmk1 : TauCeti.BrauerGroup.mk (symbolAlgebraCSA L ζ hζ z a) = 1 := by
      have hm : TauCeti.BrauerGroup.mk (symbolAlgebraCSA L ζ hζ z a) =
          TauCeti.BrauerGroup.mk (CSA.matrix (CSA.base L) 7) :=
        TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
          (A := symbolAlgebraCSA L ζ hζ z a) (B := CSA.matrix (CSA.base L) 7) e
      rw [hm, TauCeti.BrauerGroup.mk_matrix, TauCeti.BrauerGroup.mk_base]
    have hkum0 : kummerMap L 7 h7L z = 1 := by
      have hwS : (Units.map (algebraMap L (SeparableClosure L)).toMonoidHom w) ^ 7 =
          Units.map (algebraMap L (SeparableClosure L)).toMonoidHom z := by
        rw [← map_pow, hw]
      apply Multiplicative.toAdd.injective
      rw [kummerMap_eq_kummerCocycleClass h7L hwS, toAdd_one, kummerCocycleClass_def]
      have h0 : kummerCocycle hwS = 0 := by
        funext g
        apply Additive.toMul.injective
        apply Subtype.ext
        rw [toMul_kummerCocycle]
        apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map]
        have hzero : (((0 : AbsoluteGaloisGroup L → KummerCoeff L 7) g).toMul :
            (SeparableClosure L)ˣ) = 1 := rfl
        rw [hzero, Units.val_one]
        change g (algebraMap L (SeparableClosure L) w) *
            (algebraMap L (SeparableClosure L) w)⁻¹ = 1
        rw [AlgEquiv.commutes, mul_inv_cancel₀
          ((map_ne_zero_iff _ (algebraMap L (SeparableClosure L)).injective).mpr w.ne_zero)]
      have hz0 : (⟨kummerCocycle hwS, kummerCocycle_mem_Z1 hwS⟩ :
          Z1 (AbsoluteGaloisGroup L) (KummerCoeff L 7)) = 0 := Subtype.ext h0
      rw [hz0]
      rfl
    rw [hmk1, ofMul_one, map_zero]
    unfold kummerCharL
    rw [hkum0, toAdd_one, map_zero, map_zero, map_zero, map_zero]
  · push Not at h
    obtain ⟨E, _, _, hdeg, γ, hγ, ⟨e⟩, hcohom⟩ :=
      symbolAlgebra_nonSplit_equiv_and_cohom L ζ hζ z a h
    have hmk : TauCeti.BrauerGroup.mk (symbolAlgebraCSA L ζ hζ z a) =
        cyclicAlgebraClass L E hdeg γ hγ a := by
      rw [cyclicAlgebraClass, TauCeti.BrauerGroup.crossedProductClass_def]
      exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
        (A := symbolAlgebraCSA L ζ hζ z a)
        (B := CSA.of L (CyclicAlgebra L E hdeg γ hγ a)) e
    rw [hmk, cyclicAlgebraClass, brauerCohomologyEquiv_crossedProductClass E, hcohom]

end NonSplitAndCSA

end AlbertCyclicSeven
