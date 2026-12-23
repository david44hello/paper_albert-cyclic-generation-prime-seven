-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.StatementsDefs
public import AlbertCyclicSeven.Defs.CyclicAlgebra
public import AlbertCyclicSeven.Proofs.CyclicAlgebra
public import TauCeti.Algebra.BrauerGroup.Group
public import TauCeti.Algebra.CrossedProduct.Basic
public import TauCeti.Algebra.CrossedProduct.CentralSimple

/-!
# Matrix realization of degree-7 cyclic algebras and Brauer-group correspondence

Bridges the pure-Mathlib definitions in `StatementsDefs.lean` (`cyclicAlgebraSubalgebra`,
`algTensorPow`, `algTensorList`, `IsBrauerEquivAlg`, `CharSevenCyclicGeneration`) with `TauCeti`'s
`CrossedProduct` and `CommGroup (BrauerGroup F)`:
* `cyclicShiftMat_mul_cyclicDiagEmbed`: `z · diag(x) = diag(γ x) · z` when `γ⁷ = 1`.
* `cyclicShiftMat_pow_seven`: `z⁷ = a · I₇`.
* `cyclicAlgebraEquivSubalgebra`: `CyclicAlgebra F E hdeg γ hγ a ≃ₐ[F] cyclicAlgebraSubalgebra F E γ a`.
* `isBrauerEquivAlg_algTensorPow_iff`: `A^{⊗n} ~ F ↔ [A]^n = 1` in `BrauerGroup F`.
* `exists_cyclicAlgebraData_list_iff`: `A ~ C₁ ⊗ ⋯ ⊗ Cₖ` iff `[A] ∈ Subgroup.closure (cyclicAlgebraSevenClasses F)`.
-/

public section

namespace AlbertCyclicSeven

open TauCeti

universe u

/-- Transport `Algebra.IsCentral` along a `K`-algebra equivalence. -/
theorem isCentral_of_algEquiv {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] [Algebra.IsCentral K A] (e : A ≃ₐ[K] B) :
    Algebra.IsCentral K B where
  out x hx := by
    have hmem : e.symm x ∈ Subalgebra.center K A := by
      rw [Subalgebra.mem_center_iff] at hx ⊢
      intro a
      apply e.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact hx (e a)
    obtain ⟨c, hc⟩ := Algebra.IsCentral.out hmem
    refine ⟨c, ?_⟩
    have := congrArg e hc
    change e (algebraMap K A c) = e (e.symm x) at this
    rw [e.commutes c, e.apply_symm_apply x] at this
    exact this

/-- Transport `IsSimpleRing` along a ring equivalence. -/
theorem isSimpleRing_of_ringEquiv {A B : Type*} [Ring A] [Ring B] [IsSimpleRing A]
    (e : A ≃+* B) : IsSimpleRing B := by
  have hne : (⊥ : TwoSidedIdeal B) ≠ ⊤ := by
    intro h
    have h1 : (1 : B) ∈ (⊥ : TwoSidedIdeal B) := by rw [h]; trivial
    rw [TwoSidedIdeal.mem_bot] at h1
    have h01 : (1 : A) = 0 := e.injective (by simpa using h1)
    exact one_ne_zero h01
  have : Nontrivial (TwoSidedIdeal B) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine ⟨⟨fun I => ?_⟩⟩
  rcases eq_bot_or_eq_top (I.comap e.toRingHom) with hbot | htop
  · left
    ext b
    rw [TwoSidedIdeal.mem_bot]
    constructor
    · intro hb
      have hmem : e.symm b ∈ I.comap e.toRingHom := by
        rw [TwoSidedIdeal.mem_comap]
        simpa using hb
      rw [hbot, TwoSidedIdeal.mem_bot] at hmem
      have := congrArg e hmem
      simpa using this
    · rintro rfl
      exact I.zero_mem
  · right
    ext b
    simp only [TwoSidedIdeal.mem_top, iff_true]
    have hmem : e.symm b ∈ I.comap e.toRingHom := by rw [htop]; trivial
    rw [TwoSidedIdeal.mem_comap] at hmem
    simpa using hmem

section MatrixRelations

variable (F E : Type u) [Field F] [Field E] [Algebra F E]

/-- `cyclicDiagEmbed F E γ` as an `F`-algebra homomorphism `E →ₐ[F] M₇(E)`. -/
@[expose] def cyclicDiagEmbedAlgHom (γ : E ≃ₐ[F] E) : E →ₐ[F] Matrix (Fin 7) (Fin 7) E where
  toFun := cyclicDiagEmbed F E γ
  map_one' := by
    ext i j
    simp [cyclicDiagEmbed, Matrix.diagonal, Matrix.one_apply]
  map_mul' x y := by
    rw [cyclicDiagEmbed, cyclicDiagEmbed, cyclicDiagEmbed, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact map_mul (γ ^ i.val) x y
  map_zero' := by
    ext i j
    simp [cyclicDiagEmbed, Matrix.diagonal]
  map_add' x y := by
    ext i j
    simp only [cyclicDiagEmbed, Matrix.add_apply, Matrix.diagonal_apply, map_add]
    split_ifs <;> simp
  commutes' c := by
    ext i j
    simp [cyclicDiagEmbed, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

@[simp]
theorem cyclicDiagEmbedAlgHom_apply (γ : E ≃ₐ[F] E) (x : E) :
    cyclicDiagEmbedAlgHom F E γ x = cyclicDiagEmbed F E γ x := rfl

/-- Commutation relation `z · diag(x) = diag(γ x) · z` when `γ⁷ = 1`. -/
theorem cyclicShiftMat_mul_cyclicDiagEmbed (γ : E ≃ₐ[F] E) (hγ7 : γ ^ 7 = 1) (a : Fˣ) (x : E) :
    cyclicShiftMat F E a * cyclicDiagEmbed F E γ x =
      cyclicDiagEmbed F E γ (γ x) * cyclicShiftMat F E a := by
  ext i j
  rw [cyclicDiagEmbed, cyclicDiagEmbed, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [cyclicShiftMat, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [one_mul, mul_one, h1, pow_succ, AlgEquiv.mul_apply]
  · rcases h2 with ⟨hi, hj⟩
    rw [hi, hj, pow_zero, AlgEquiv.one_apply, mul_comm]
    have h7 : (γ ^ 6) (γ x) = x := by
      have := congrArg (fun f : E ≃ₐ[F] E => f x) hγ7
      simpa [show (7 : ℕ) = 6 + 1 from rfl, pow_succ, AlgEquiv.mul_apply] using this
    rw [h7]
  · simp

/-- Commutation with powers of `z`: `z^k · diag(x) = diag(γ^k x) · z^k` when `γ⁷ = 1`. -/
theorem cyclicShiftMat_pow_mul_cyclicDiagEmbed (γ : E ≃ₐ[F] E) (hγ7 : γ ^ 7 = 1) (a : Fˣ)
    (k : ℕ) (x : E) :
    (cyclicShiftMat F E a) ^ k * cyclicDiagEmbed F E γ x =
      cyclicDiagEmbed F E γ ((γ ^ k) x) * (cyclicShiftMat F E a) ^ k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih x, ← mul_assoc,
      cyclicShiftMat_mul_cyclicDiagEmbed F E γ hγ7 a ((γ ^ k) x), mul_assoc, ← pow_succ']
    congr 2
    rw [pow_succ', AlgEquiv.mul_apply]

/-- Explicit entries of `z^k` for `0 ≤ k ≤ 7`. -/
theorem cyclicShiftMat_pow_apply (a : Fˣ) :
    ∀ k : ℕ, k ≤ 7 → ∀ i j : Fin 7,
      ((cyclicShiftMat F E a) ^ k) i j =
        if i.val + k < 7 then (if j.val = i.val + k then (1 : E) else 0)
        else if j.val + 7 = i.val + k then algebraMap F E (a : F) else 0
  | 0, _, i, j => by
    simp only [pow_zero, Matrix.one_apply, add_zero, i.isLt, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [hij, hne]
  | k + 1, hk, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    have ih := cyclicShiftMat_pow_apply a k (by omega)
    let r : Fin 7 := ⟨(i.val + k) % 7, Nat.mod_lt _ (by norm_num)⟩
    rw [Finset.sum_eq_single r]
    · rw [ih i r]
      simp only [cyclicShiftMat, Matrix.of_apply, r]
      have hi := i.isLt
      have hj := j.isLt
      split_ifs <;> simp_all <;> omega
    · intro t _ htr
      rw [ih i t]
      have htne : t.val ≠ (i.val + k) % 7 := fun h => htr (Fin.ext h)
      have hi := i.isLt
      have ht := t.isLt
      split_ifs <;> simp_all <;> omega
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- The `7`th power relation `z⁷ = a · I₇`. -/
theorem cyclicShiftMat_pow_seven (a : Fˣ) :
    (cyclicShiftMat F E a) ^ 7 = algebraMap F (Matrix (Fin 7) (Fin 7) E) (a : F) := by
  ext i j
  rw [cyclicShiftMat_pow_apply F E a 7 (le_refl 7) i j, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_apply]
  have hnot : ¬ (i.val + 7 < 7) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rfl
  · simp [hij]
    exact fun h => hij (Fin.ext h.symm)

end MatrixRelations

section CrossedProductEquiv

variable (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable (hdeg : Module.finrank F E = 7) (γ : E ≃ₐ[F] E) (hγ : Subgroup.zpowers γ = ⊤)

include hdeg hγ in
private theorem gen_pow_seven : γ ^ 7 = 1 := by
  rw [← orderOf_eq_seven F E hdeg hγ]
  exact pow_orderOf_eq_one γ

private theorem cyclicAlgebraToMatrix_hf (a : Fˣ) (σ : E ≃ₐ[F] E) (x : E) :
    (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ σ).val * cyclicDiagEmbedAlgHom F E γ x =
      cyclicDiagEmbedAlgHom F E γ (σ x) *
        (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ σ).val := by
  have h := cyclicShiftMat_pow_mul_cyclicDiagEmbed F E γ (gen_pow_seven F E hdeg γ hγ) a
    (cyclicExp F E hdeg hγ σ).val x
  rwa [pow_cyclicExp F E hdeg hγ σ] at h

private theorem cyclicAlgebraToMatrix_hu (a : Fˣ) (σ τ : E ≃ₐ[F] E) :
    (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ σ).val *
        (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ τ).val =
      cyclicDiagEmbedAlgHom F E γ ((cyclicTwoCocycle F E hdeg γ hγ a).toFun σ τ : E) *
        (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ (σ * τ)).val := by
  set i := (cyclicExp F E hdeg hγ σ).val
  set j := (cyclicExp F E hdeg hγ τ).val
  have hi : i < 7 := (cyclicExp F E hdeg hγ σ).isLt
  have hj : j < 7 := (cyclicExp F E hdeg hγ τ).isLt
  have hmul : (cyclicExp F E hdeg hγ (σ * τ)).val = (i + j) % 7 :=
    cyclicExp_mul F E hdeg hγ σ τ
  rw [← pow_add, hmul, cyclicTwoCocycle_toFun]
  change (cyclicShiftMat F E a) ^ (i + j) =
    cyclicDiagEmbedAlgHom F E γ ((if i + j < 7 then (1 : Eˣ) else
      Units.map (algebraMap F E).toMonoidHom a : Eˣ) : E) *
      (cyclicShiftMat F E a) ^ ((i + j) % 7)
  split_ifs with hlt
  · rw [Units.val_one, map_one, one_mul, Nat.mod_eq_of_lt hlt]
  · have hsplit : i + j = 7 + (i + j) % 7 := by omega
    conv_lhs => rw [hsplit]
    rw [pow_add, cyclicShiftMat_pow_seven F E a]
    change algebraMap F (Matrix (Fin 7) (Fin 7) E) (a : F) *
        (cyclicShiftMat F E a) ^ ((i + j) % 7) =
      cyclicDiagEmbedAlgHom F E γ (algebraMap F E (a : F)) *
        (cyclicShiftMat F E a) ^ ((i + j) % 7)
    rw [AlgHom.commutes]

private theorem cyclicAlgebraToMatrix_hu1 (a : Fˣ) :
    (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ 1).val =
      cyclicDiagEmbedAlgHom F E γ ((cyclicTwoCocycle F E hdeg γ hγ a).toFun 1 1 : E) := by
  rw [cyclicExp_one F E hdeg γ hγ, cyclicTwoCocycle_toFun, cyclicExp_one F E hdeg γ hγ]
  simp [map_one]

/-- Canonical `F`-algebra homomorphism `CyclicAlgebra F E hdeg γ hγ a →ₐ[F] M₇(E)` sending
`E` to `cyclicDiagEmbed` and `basis (γ^k)` to `(cyclicShiftMat a)^k`. -/
noncomputable def cyclicAlgebraToMatrix (a : Fˣ) :
    CyclicAlgebra F E hdeg γ hγ a →ₐ[F] Matrix (Fin 7) (Fin 7) E :=
  CrossedProduct.lift (c := cyclicTwoCocycle F E hdeg γ hγ a)
    (cyclicDiagEmbedAlgHom F E γ)
    (fun σ => (cyclicShiftMat F E a) ^ (cyclicExp F E hdeg hγ σ).val)
    (cyclicAlgebraToMatrix_hf F E hdeg γ hγ a)
    (cyclicAlgebraToMatrix_hu F E hdeg γ hγ a)
    (cyclicAlgebraToMatrix_hu1 F E hdeg γ hγ a)

/-- The image of `cyclicAlgebraToMatrix` is `cyclicAlgebraSubalgebra F E γ a`. -/
theorem cyclicAlgebraToMatrix_range (a : Fˣ) :
    (cyclicAlgebraToMatrix F E hdeg γ hγ a).range = cyclicAlgebraSubalgebra F E γ a := by
  apply le_antisymm
  · rintro M ⟨x, rfl⟩
    change cyclicAlgebraToMatrix F E hdeg γ hγ a x ∈ cyclicAlgebraSubalgebra F E γ a
    induction x using CrossedProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul_basis σ r =>
      rw [cyclicAlgebraToMatrix, CrossedProduct.lift_smul_basis]
      refine mul_mem ?_ (pow_mem ?_ _)
      · exact Algebra.subset_adjoin (R := F) (Or.inl ⟨r, rfl⟩)
      · exact Algebra.subset_adjoin (R := F) (Or.inr rfl)
  · rw [cyclicAlgebraSubalgebra, Algebra.adjoin_le_iff]
    rintro M (⟨x, rfl⟩ | rfl)
    · refine ⟨CrossedProduct.inc (cyclicTwoCocycle F E hdeg γ hγ a) x, ?_⟩
      change cyclicAlgebraToMatrix F E hdeg γ hγ a
        (CrossedProduct.inc (cyclicTwoCocycle F E hdeg γ hγ a) x) = _
      rw [cyclicAlgebraToMatrix, CrossedProduct.lift_inc]
      rfl
    · refine ⟨CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) γ, ?_⟩
      change cyclicAlgebraToMatrix F E hdeg γ hγ a
        (CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) γ) = _
      rw [cyclicAlgebraToMatrix, CrossedProduct.lift_basis, cyclicExp_gen F E hdeg γ hγ]
      simp

/-- Explicit `F`-algebra isomorphism `CyclicAlgebra F E hdeg γ hγ a ≃ₐ[F] cyclicAlgebraSubalgebra F E γ a`. -/
noncomputable def cyclicAlgebraEquivSubalgebra (a : Fˣ) :
    CyclicAlgebra F E hdeg γ hγ a ≃ₐ[F] cyclicAlgebraSubalgebra F E γ a :=
  (AlgEquiv.ofInjective (cyclicAlgebraToMatrix F E hdeg γ hγ a)
    (RingHom.injective (cyclicAlgebraToMatrix F E hdeg γ hγ a).toRingHom)).trans
    (Subalgebra.equivOfEq _ _ (cyclicAlgebraToMatrix_range F E hdeg γ hγ a))

/-- `cyclicAlgebraSubalgebra F E γ a` as a central simple `F`-algebra (`CSA F`). -/
noncomputable def cyclicAlgebraSubalgebraCSA (a : Fˣ) : CSA.{u, u} F :=
  let e := cyclicAlgebraEquivSubalgebra F E hdeg γ hγ a
  haveI : Algebra.IsCentral F (cyclicAlgebraSubalgebra F E γ a) :=
    isCentral_of_algEquiv e
  haveI : IsSimpleRing (cyclicAlgebraSubalgebra F E γ a) :=
    isSimpleRing_of_ringEquiv e.toRingEquiv
  haveI : FiniteDimensional F (cyclicAlgebraSubalgebra F E γ a) :=
    e.toLinearEquiv.finiteDimensional
  CSA.of F (cyclicAlgebraSubalgebra F E γ a)

/-- Its Brauer class equals `cyclicAlgebraClass F E hdeg γ hγ a`. -/
theorem brauerGroup_mk_cyclicAlgebraSubalgebraCSA (a : Fˣ) :
    TauCeti.BrauerGroup.mk (cyclicAlgebraSubalgebraCSA F E hdeg γ hγ a) =
      cyclicAlgebraClass F E hdeg γ hγ a := by
  rw [cyclicAlgebraClass, TauCeti.BrauerGroup.crossedProductClass_def]
  symm
  exact TauCeti.BrauerGroup.mk_eq_mk_of_algEquiv
    (A := CSA.of F (CyclicAlgebra F E hdeg γ hγ a))
    (B := cyclicAlgebraSubalgebraCSA F E hdeg γ hγ a)
    (cyclicAlgebraEquivSubalgebra F E hdeg γ hγ a)

/-- The inverse of a cyclic algebra Brauer class is obtained by inverting the parameter `a`. -/
theorem cyclicAlgebraClass_inv (a : Fˣ) :
    (cyclicAlgebraClass F E hdeg γ hγ a)⁻¹ = cyclicAlgebraClass F E hdeg γ hγ a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← cyclicAlgebraClass_mul, mul_inv_cancel, cyclicAlgebraClass_one]

end CrossedProductEquiv

section BrauerEquivBridge

variable (F : Type u) [Field F]

/-- `CSA` representing `algTensorPow A.toAlgCat n`, with the exact same `toAlgCat`. -/
noncomputable def csaTensorPow (A : CSA.{u, u} F) : ℕ → CSA.{u, u} F
  | 0 => CSA.base F
  | n + 1 => CSA.tensorProduct A (csaTensorPow A n)

theorem csaTensorPow_toAlgCat (A : CSA.{u, u} F) (n : ℕ) :
    (csaTensorPow F A n).toAlgCat = algTensorPow A.toAlgCat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change AlgCat.of F (TensorProduct F A (csaTensorPow F A n)) =
      algTensor A.toAlgCat (algTensorPow A.toAlgCat n)
    rw [← ih]
    rfl

theorem brauerGroup_mk_csaTensorPow (A : CSA.{u, u} F) (n : ℕ) :
    TauCeti.BrauerGroup.mk (csaTensorPow F A n) = (TauCeti.BrauerGroup.mk A) ^ n := by
  induction n with
  | zero => exact TauCeti.BrauerGroup.mk_base
  | succ n ih =>
    change TauCeti.BrauerGroup.mk (CSA.tensorProduct A (csaTensorPow F A n)) = _
    rw [TauCeti.BrauerGroup.mk_tensorProduct, ih, pow_succ']

/-- `IsBrauerEquivAlg` on `CSA` objects is `IsBrauerEquivalent`. -/
theorem isBrauerEquivAlg_csa_iff {A B : CSA.{u, u} F} :
    IsBrauerEquivAlg A.toAlgCat B.toAlgCat ↔ IsBrauerEquivalent A B :=
  Iff.rfl

/-- `A^{⊗n} ~ F` in pure Mathlib iff `[A]^n = 1` in `TauCeti.BrauerGroup F`. -/
theorem isBrauerEquivAlg_algTensorPow_iff (A : CSA.{u, u} F) (n : ℕ) :
    IsBrauerEquivAlg (algTensorPow A.toAlgCat n) (AlgCat.of F F) ↔
      (TauCeti.BrauerGroup.mk A) ^ n = 1 := by
  rw [← csaTensorPow_toAlgCat F A n]
  change IsBrauerEquivalent (csaTensorPow F A n) (CSA.base F) ↔ _
  rw [← TauCeti.BrauerGroup.mk_eq_mk_iff, brauerGroup_mk_csaTensorPow, TauCeti.BrauerGroup.mk_base]

/-- `CSA` representing `algTensorList (cs.map CyclicAlgebraData.toAlgCat)`. -/
noncomputable def csaCyclicList : List (CyclicAlgebraData F) → CSA.{u, u} F
  | [] => CSA.base F
  | c :: cs => CSA.tensorProduct
      (cyclicAlgebraSubalgebraCSA F c.E c.hdeg c.γ c.hγ c.a)
      (csaCyclicList cs)

theorem csaCyclicList_toAlgCat (cs : List (CyclicAlgebraData F)) :
    (csaCyclicList F cs).toAlgCat = algTensorList (cs.map CyclicAlgebraData.toAlgCat) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change AlgCat.of F (TensorProduct F (cyclicAlgebraSubalgebraCSA F c.E c.hdeg c.γ c.hγ c.a)
        (csaCyclicList F cs)) =
      algTensor c.toAlgCat (algTensorList (cs.map CyclicAlgebraData.toAlgCat))
    rw [← ih]
    rfl

theorem brauerGroup_mk_csaCyclicList (cs : List (CyclicAlgebraData F)) :
    TauCeti.BrauerGroup.mk (csaCyclicList F cs) =
      (cs.map (fun c => cyclicAlgebraClass F c.E c.hdeg c.γ c.hγ c.a)).prod := by
  induction cs with
  | nil => exact TauCeti.BrauerGroup.mk_base
  | cons c cs ih =>
    change TauCeti.BrauerGroup.mk (CSA.tensorProduct
      (cyclicAlgebraSubalgebraCSA F c.E c.hdeg c.γ c.hγ c.a) (csaCyclicList F cs)) = _
    rw [TauCeti.BrauerGroup.mk_tensorProduct, brauerGroup_mk_cyclicAlgebraSubalgebraCSA, ih]
    rfl

private theorem cyclicList_prod_inv (cs : List (CyclicAlgebraData F)) :
    (cs.map (fun c => cyclicAlgebraClass F c.E c.hdeg c.γ c.hγ c.a)).prod⁻¹ =
      (((cs.map (fun c => (⟨c.E, c.hdeg, c.γ, c.hγ, c.a⁻¹⟩ : CyclicAlgebraData F))).reverse).map
        (fun c => cyclicAlgebraClass F c.E c.hdeg c.γ c.hγ c.a)).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_cons, List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one, mul_inv_rev]
    rw [← ih, cyclicAlgebraClass_inv]

/-- Pure-Mathlib finite tensor product of degree-`7` cyclic algebras equals membership in
`Subgroup.closure (cyclicAlgebraSevenClasses F)` in `BrauerGroup F`. -/
theorem exists_cyclicAlgebraData_list_iff (A : CSA.{u, u} F) :
    (∃ cs : List (CyclicAlgebraData F),
      IsBrauerEquivAlg A.toAlgCat (algTensorList (cs.map CyclicAlgebraData.toAlgCat))) ↔
    TauCeti.BrauerGroup.mk A ∈ Subgroup.closure (cyclicAlgebraSevenClasses F) := by
  constructor
  · rintro ⟨cs, hcs⟩
    rw [← csaCyclicList_toAlgCat F cs] at hcs
    have hmk : TauCeti.BrauerGroup.mk A = TauCeti.BrauerGroup.mk (csaCyclicList F cs) :=
      TauCeti.BrauerGroup.mk_eq_mk_iff.mpr hcs
    rw [hmk, brauerGroup_mk_csaCyclicList]
    refine Subgroup.list_prod_mem _ ?_
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨c, _, rfl⟩
    exact Subgroup.subset_closure
      ⟨c.E, c.fieldE, c.algE, c.finDimE, c.galoisE, c.hdeg, c.γ, c.hγ, c.a, rfl⟩
  · intro hmem
    suffices ∀ α : BrauerGroup.{u, u} F, α ∈ Subgroup.closure (cyclicAlgebraSevenClasses F) →
        ∃ cs : List (CyclicAlgebraData F),
          α = TauCeti.BrauerGroup.mk (csaCyclicList F cs) by
      obtain ⟨cs, hcs⟩ := this (TauCeti.BrauerGroup.mk A) hmem
      refine ⟨cs, ?_⟩
      rw [← csaCyclicList_toAlgCat F cs]
      exact TauCeti.BrauerGroup.mk_eq_mk_iff.mp hcs
    intro α hα
    induction hα using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨E, _, _, _, _, hdeg, γ, hγ, a, rfl⟩
      refine ⟨[⟨E, hdeg, γ, hγ, a⟩], ?_⟩
      rw [brauerGroup_mk_csaCyclicList]
      simp
    | one =>
      exact ⟨[], (TauCeti.BrauerGroup.mk_base (K := F)).symm⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨cs₁, rfl⟩
      rcases hy with ⟨cs₂, rfl⟩
      refine ⟨cs₁ ++ cs₂, ?_⟩
      rw [brauerGroup_mk_csaCyclicList, brauerGroup_mk_csaCyclicList,
        brauerGroup_mk_csaCyclicList, List.map_append, List.prod_append]
    | inv x _ hx =>
      rcases hx with ⟨cs, rfl⟩
      refine ⟨(cs.map (fun c => ⟨c.E, c.hdeg, c.γ, c.hγ, c.a⁻¹⟩)).reverse, ?_⟩
      rw [brauerGroup_mk_csaCyclicList, brauerGroup_mk_csaCyclicList]
      exact cyclicList_prod_inv F cs

/-- Pure-Mathlib `CharSevenCyclicGeneration F` coincides with the `BrauerGroup` inclusion. -/
theorem charSevenCyclicGeneration_iff [CharP F 7] :
    CharSevenCyclicGeneration F ↔
      brauerTorsion F 7 ≤ Subgroup.closure (cyclicAlgebraSevenClasses F) := by
  constructor
  · intro h α hα
    induction α using TauCeti.BrauerGroup.inductionOn with | h A =>
    have h7 : IsBrauerEquivAlg (algTensorPow A.toAlgCat 7) (AlgCat.of F F) :=
      (isBrauerEquivAlg_algTensorPow_iff F A 7).mpr hα
    exact (exists_cyclicAlgebraData_list_iff F A).mp (h A h7)
  · intro h A h7
    exact (exists_cyclicAlgebraData_list_iff F A).mpr
      (h ((isBrauerEquivAlg_algTensorPow_iff F A 7).mp h7))

end BrauerEquivBridge

end AlbertCyclicSeven
