-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.CyclicAlgebra
public import AlbertCyclicSeven.Defs.MilnorK2
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology

/-!
# Published Gille–Szamuely `[GS]` inputs for Section 6 (Theorem A)

Theorem A of the paper reduces cyclic generation of `Br(F)[7]` in positive characteristic to:
1. The Milnor `K₂` descent step (`theorem_A_K2_step`, proved in Lean from Mathlib),
2. Classical Galois cohomology machinery (`Br(F)[7] ≃ H²(G_F, μ₇)`, Kummer theory,
   restriction–corestriction `cor ∘ res = [L : F]`, cup-product projection formula, and cyclic
   algebra cup-product identification), all proved directly in Lean using `TauCeti`, and
3. Two published textbook theorems from P. Gille and T. Szamuely, *Central Simple Algebras and
   Galois Cohomology* (Cambridge Univ. Press, 2006, `[GS]`):
   * `CharSevenCyclicGeneration`: `[GS, §9.1 and Theorem 9.1.4]` (char `7` cyclic generation),
   * `MerkurjevSuslinSeven`: `[GS, Theorem 8.6.5]` (surjectivity of the Merkurjev–Suslin
     norm-residue map `K₂ᴹ(L)/7 → H²(G_L, μ₇^{⊗2}) ≃ H²(G_L, μ₇)` for `L = F(ζ₇)`).

Both published inputs are explicit hypotheses (not axioms) on `theorem_A`.
-/

@[expose] public section

namespace AlbertCyclicSeven

open TauCeti TauCeti.ContCohomology

/-- Discrete `ZMod 7` with trivial action of a group `G`, used as the constant Galois module `ℤ/7`. -/
@[ext]
structure TrivialZMod7 (G : Type*) where
  /-- The underlying residue class in `ZMod 7`. -/
  val : ZMod 7

namespace TrivialZMod7

variable {G : Type*}

instance : Zero (TrivialZMod7 G) := ⟨⟨0⟩⟩
instance : One (TrivialZMod7 G) := ⟨⟨1⟩⟩
instance : Add (TrivialZMod7 G) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (TrivialZMod7 G) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (TrivialZMod7 G) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (TrivialZMod7 G) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (TrivialZMod7 G) := ⟨fun n x => ⟨n • x.val⟩⟩

instance : AddCommGroup (TrivialZMod7 G) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul n a := n • a
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by
    ext
    change ((n.succ : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    ext
    change (Int.negSucc n) • a.val = -(((n + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul]
    norm_cast
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : TopologicalSpace (TrivialZMod7 G) := ⊥
instance : DiscreteTopology (TrivialZMod7 G) := ⟨rfl⟩

instance [Monoid G] : DistribMulAction G (TrivialZMod7 G) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance [Monoid G] [TopologicalSpace G] : ContinuousSMul G (TrivialZMod7 G) where
  continuous_smul := continuous_snd

@[simp]
theorem smul_eq [Monoid G] (g : G) (x : TrivialZMod7 G) : g • x = x := rfl

/-- Additive equivalence `TrivialZMod7 G ≃+ ZMod 7`. -/
def toZMod : TrivialZMod7 G ≃+ ZMod 7 where
  toFun := TrivialZMod7.val
  invFun := TrivialZMod7.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end TrivialZMod7

section Pairing

variable (F : Type) [Field F]

/-- Every element of `KummerCoeff F 7` is killed by `7`. -/
theorem seven_nsmul_kummerCoeff (ω : KummerCoeff F 7) : (7 : ℕ) • ω = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have hmem := (mem_rootsOfUnity 7 (ω.toMul : (SeparableClosure F)ˣ)).mp ω.toMul.2
  exact hmem

/-- The canonical `G_F`-equivariant biadditive pairing `μ₇ × ℤ/7 → μ₇`, `(ω, k) ↦ k.val • ω`. -/
noncomputable def kummerZMod7Bilin :
    KummerCoeff F 7 →+ TrivialZMod7 (AbsoluteGaloisGroup F) →+ KummerCoeff F 7 where
  toFun ω :=
    { toFun := fun k => k.val.val • ω
      map_zero' := by
        change (0 : ZMod 7).val • ω = 0
        simp
      map_add' := fun x y => by
        change (x.val + y.val).val • ω = x.val.val • ω + y.val.val • ω
        rw [ZMod.val_add, ← add_nsmul]
        have hdiv := Nat.div_add_mod (x.val.val + y.val.val) 7
        have h7 : (7 * ((x.val.val + y.val.val) / 7)) • ω = 0 := by
          rw [mul_comm, mul_nsmul, seven_nsmul_kummerCoeff]
        conv_rhs => rw [← hdiv, add_nsmul, h7, zero_add] }
  map_zero' := AddMonoidHom.ext fun k => by
    change k.val.val • (0 : KummerCoeff F 7) = 0
    exact nsmul_zero _
  map_add' ω₁ ω₂ := AddMonoidHom.ext fun k => by
    change k.val.val • (ω₁ + ω₂) = k.val.val • ω₁ + k.val.val • ω₂
    exact nsmul_add _ _ _

theorem kummerZMod7Bilin_equiv (g : AbsoluteGaloisGroup F) (ω : KummerCoeff F 7)
    (k : TrivialZMod7 (AbsoluteGaloisGroup F)) :
    kummerZMod7Bilin F (g • ω) (g • k) = g • kummerZMod7Bilin F ω k := by
  change (g • k).val.val • (g • ω) = g • (k.val.val • ω)
  rw [TrivialZMod7.smul_eq]
  exact (smul_comm g k.val.val ω).symm

/-- The topological pairing `μ₇ × ℤ/7 → μ₇` over `G_F`. -/
noncomputable def kummerZMod7Pairing :
    TopPairing
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (KummerCoeff F 7))
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (TrivialZMod7 (AbsoluteGaloisGroup F)))
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (KummerCoeff F 7)) :=
  ofDiscreteModulePairing (kummerZMod7Bilin F) (kummerZMod7Bilin_equiv F)

/-- The restricted topological pairing `μ₇ × ℤ/7 → μ₇` over a subgroup `U ≤ G_F`. -/
noncomputable def kummerZMod7PairingSubgroup (U : Subgroup (AbsoluteGaloisGroup F)) :
    TopPairing
      (ofDiscreteModule ℤ U (KummerCoeff F 7))
      (ofDiscreteModule ℤ U (TrivialZMod7 (AbsoluteGaloisGroup F)))
      (ofDiscreteModule ℤ U (KummerCoeff F 7)) :=
  ofDiscreteModulePairing (kummerZMod7Bilin F) (fun g ω k => kummerZMod7Bilin_equiv F g.1 ω k)

/-- Given a primitive `7`th root of unity `ζ ∈ L ⊆ Fˢ`, the canonical isomorphism `μ₇(Fˢ) ≃+ ℤ/7`
sending `ζ` to `1`. -/
noncomputable def kummerCoeffEquivTrivialZMod7
    {L : IntermediateField F (SeparableClosure F)} {ζ : L} (hζ : IsPrimitiveRoot ζ 7) :
    KummerCoeff F 7 ≃+ TrivialZMod7 (AbsoluteGaloisGroup F) := by
  classical
  have hζ' : IsPrimitiveRoot (L.val ζ) 7 := hζ.map_of_injective L.val.injective
  have hmem : ∀ ω : rootsOfUnity 7 (SeparableClosure F),
      ∃! i : ZMod 7, (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure F)) ^ i.val = ω := by
    intro ω
    have hpow : ((ω : (SeparableClosure F)ˣ) : SeparableClosure F) ^ 7 = 1 := by
      have h := (mem_rootsOfUnity 7 (ω : (SeparableClosure F)ˣ)).mp ω.2
      simpa [Units.val_pow_eq_pow_val] using Units.ext_iff.mp h
    obtain ⟨i, hi_lt, hi_eq⟩ := hζ'.eq_pow_of_pow_eq_one hpow
    refine ⟨(i : ZMod 7), ?_, ?_⟩
    · apply Subtype.ext; apply Units.ext
      have hval : ((i : ZMod 7)).val = i := ZMod.val_natCast_of_lt hi_lt
      rw [hval]
      simpa using hi_eq
    · intro j hj
      have hj_eq : (L.val ζ) ^ j.val = ((ω : (SeparableClosure F)ˣ) : SeparableClosure F) := by
        have h := congrArg (fun x : rootsOfUnity 7 (SeparableClosure F) =>
          ((x : (SeparableClosure F)ˣ) : SeparableClosure F)) hj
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
        have h1 : (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure F)) ^ k₁.val = ω₁.toMul :=
          (hmem ω₁.toMul).choose_spec.1
        have h2 : (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure F)) ^ k₂.val = ω₂.toMul :=
          (hmem ω₂.toMul).choose_spec.1
        change (hmem (ω₁ + ω₂).toMul).choose = k₁ + k₂
        symm
        apply (hmem (ω₁ + ω₂).toMul).choose_spec.2
        have hadd : (ω₁ + ω₂).toMul = ω₁.toMul * ω₂.toMul := rfl
        rw [hadd, ← h1, ← h2, ← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod (k₁.val + k₂.val) 7
        have h7 : (hζ'.toRootsOfUnity : rootsOfUnity 7 (SeparableClosure F)) ^ 7 = 1 := by
          apply Subtype.ext; apply Units.ext
          simpa using hζ'.pow_eq_one
        conv_rhs => rw [← hdiv, pow_add, pow_mul, h7, one_pow, one_mul] }

/-- Every element of `L.fixingSubgroup` fixes `μ₇(Fˢ)` when `L` contains a primitive `7`th root of
unity. -/
theorem fixingSubgroup_fixes_kummerCoeff
    {L : IntermediateField F (SeparableClosure F)} {ζ : L} (hζ : IsPrimitiveRoot ζ 7)
    (h : AbsoluteGaloisGroup F) (hh : h ∈ L.val.fieldRange.fixingSubgroup)
    (ξ : KummerCoeff F 7) : h • ξ = ξ := by
  have hζ' : IsPrimitiveRoot (L.val ζ) 7 := hζ.map_of_injective L.val.injective
  have hpow : ((ξ.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) ^ 7 = 1 := by
    have hm := (mem_rootsOfUnity 7 (ξ.toMul : (SeparableClosure F)ˣ)).mp ξ.toMul.2
    simpa [Units.val_pow_eq_pow_val] using Units.ext_iff.mp hm
  obtain ⟨i, _, hi⟩ := hζ'.eq_pow_of_pow_eq_one hpow
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change h ((ξ.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) = _
  rw [← hi, map_pow]
  have hfix : h (L.val ζ) = L.val ζ := hh ⟨L.val ζ, ⟨ζ, rfl⟩⟩
  rw [hfix]

/-- The Kummer class `(a)_L ∈ H¹(G_L, μ₇)` inside `continuousCohomology 1`, for `L ⊆ Fˢ`. -/
noncomputable def kummerClassU (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (a : Lˣ) :
    continuousCohomology 1
      (ofDiscreteModule ℤ L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)) :=
  explicitH1AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)
    (fixingSubgroupKummerEquiv L.val h7 (Additive.ofMul (a : powerClassQuotient Lˣ 7)))

/-- The Kummer character `χ_ζ(z) ∈ H¹(G_L, ℤ/7)` obtained from `(z)_L ∈ H¹(G_L, μ₇)` via `ζ ↦ 1`. -/
noncomputable def kummerCharU (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) {ζ : L} (hζ : IsPrimitiveRoot ζ 7) (z : Lˣ) :
    continuousCohomology 1
      (ofDiscreteModule ℤ L.val.fieldRange.fixingSubgroup (TrivialZMod7 (AbsoluteGaloisGroup F))) :=
  explicitH1AddEquivContinuousCohomology L.val.fieldRange.fixingSubgroup
    (TrivialZMod7 (AbsoluteGaloisGroup F))
    (fixingSubgroupKummerEquivOfTrivial L.val h7 (kummerCoeffEquivTrivialZMod7 F hζ)
      (fun _ _ => rfl) (fixingSubgroup_fixes_kummerCoeff F hζ)
      (Additive.ofMul (z : powerClassQuotient Lˣ 7)))

end Pairing

/-- Internal cohomological form of the Merkurjev–Suslin theorem in degree `7` over `L ⊆ Fˢ`,
derived in `TheoremA.lean` from the pure-Mathlib `MerkurjevSuslinSeven L ζ hζ`. -/
def MerkurjevSuslinSevenCohom (F : Type) [Field F] (h7 : IsUnit (7 : F))
    (L : IntermediateField F (SeparableClosure F)) (ζ : L) (hζ : IsPrimitiveRoot ζ 7) : Prop :=
  ∃ msHom : MilnorK2Mod L 7 →+
      continuousCohomology 2
        (ofDiscreteModule ℤ L.val.fieldRange.fixingSubgroup (KummerCoeff F 7)),
    (∀ a z : Lˣ, msHom (symbolMod 7 a z) =
      (kummerZMod7PairingSubgroup F L.val.fieldRange.fixingSubgroup).cup 1 1
        (kummerClassU F h7 L a) (kummerCharU F h7 L hζ z)) ∧
    Function.Surjective msHom

end AlbertCyclicSeven
