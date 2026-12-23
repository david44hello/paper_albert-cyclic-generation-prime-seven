-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.CyclicAlgebra
public import TauCeti.Algebra.CrossedProduct.Cohomologous
public import TauCeti.Algebra.CrossedProduct.Injectivity
public import TauCeti.Algebra.CrossedProduct.TensorProduct

/-!
# Properties of degree-seven cyclic algebras

We establish the basic algebraic and Brauer-group properties of `CyclicAlgebra F E hdeg γ hγ a`:
* `cyclicAlgebra_finrank`: `Module.finrank F (CyclicAlgebra ...) = 49`.
* `cyclicAlgebra_z_mul_inc`: the canonical generator `z = basis γ` satisfies `z * inc x = inc (γ x) * z`.
* `cyclicAlgebra_z_pow_seven`: `z ^ 7 = algebraMap F _ a`.
* `cyclicAlgebraClass_mul`: `[(E/F, γ, a * b)] = [(E/F, γ, a)] * [(E/F, γ, b)]`.
* `cyclicAlgebraClass_pow_seven`: `[(E/F, γ, a)] ^ 7 = 1`, so every cyclic algebra class of
  degree `7` lies in `Br(F)[7]`.
-/

public section

namespace AlbertCyclicSeven

open TauCeti

universe u

variable (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
variable (hdeg : Module.finrank F E = 7) (γ : E ≃ₐ[F] E) (hγ : Subgroup.zpowers γ = ⊤)

/-- `cyclicExp` of `1` is `0`. -/
theorem cyclicExp_one : cyclicExp F E hdeg hγ 1 = 0 :=
  (cyclicExp_eq_iff F E hdeg hγ).mpr (pow_zero γ)

/-- `cyclicExp` of `γ` is `1`. -/
theorem cyclicExp_gen : cyclicExp F E hdeg hγ γ = 1 :=
  (cyclicExp_eq_iff F E hdeg hγ).mpr (pow_one γ)

/-- `cyclicExp` of `γ ^ k` for `k < 7` is `⟨k, hk⟩`. -/
theorem cyclicExp_pow_of_lt {k : ℕ} (hk : k < 7) :
    cyclicExp F E hdeg hγ (γ ^ k) = ⟨k, hk⟩ :=
  (cyclicExp_eq_iff F E hdeg hγ).mpr rfl

/-- The cyclic `2`-cocycle is multiplicative in the parameter `a ∈ Fˣ`. -/
theorem cyclicTwoCocycle_mul (a b : Fˣ) :
    cyclicTwoCocycle F E hdeg γ hγ (a * b) =
      cyclicTwoCocycle F E hdeg γ hγ a * cyclicTwoCocycle F E hdeg γ hγ b := by
  apply TwoCocycle.ext
  funext σ τ
  change (cyclicTwoCocycle F E hdeg γ hγ (a * b)).toFun σ τ =
    (cyclicTwoCocycle F E hdeg γ hγ a).toFun σ τ * (cyclicTwoCocycle F E hdeg γ hγ b).toFun σ τ
  simp only [cyclicTwoCocycle_toFun]
  split_ifs
  · simp
  · rw [map_mul]

/-- The cyclic `2`-cocycle at `a = 1` is the trivial `2`-cocycle `1`. -/
theorem cyclicTwoCocycle_one :
    cyclicTwoCocycle F E hdeg γ hγ 1 = 1 := by
  apply TwoCocycle.ext
  funext σ τ
  change (cyclicTwoCocycle F E hdeg γ hγ 1).toFun σ τ = 1
  simp only [cyclicTwoCocycle_toFun]
  split_ifs <;> simp

omit [FiniteDimensional F E] [IsGalois F E] in
/-- Pointwise evaluation of `c ^ k` for a `TwoCocycle`. -/
private theorem twoCocycle_pow_toFun (c : TwoCocycle F E) (k : ℕ) (σ τ : E ≃ₐ[F] E) :
    (c ^ k).toFun σ τ = (c.toFun σ τ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change (c ^ k).toFun σ τ * c.toFun σ τ = c.toFun σ τ ^ k * c.toFun σ τ
    rw [ih]

/-- The `7`th power of `cyclicTwoCocycle` is cohomologous to `1` via `b(σ) = a⁻¹ ^ (cyclicExp σ)`. -/
theorem cyclicTwoCocycle_pow_seven_cohomologous_one (a : Fˣ) :
    (cyclicTwoCocycle F E hdeg γ hγ a ^ 7).Cohomologous 1 := by
  rw [TwoCocycle.cohomologous_iff]
  set u : Eˣ := Units.map (algebraMap F E).toMonoidHom a
  refine ⟨fun σ => (u⁻¹) ^ (cyclicExp F E hdeg hγ σ).val, ?_⟩
  intro σ τ
  set i := (cyclicExp F E hdeg hγ σ).val
  set j := (cyclicExp F E hdeg hγ τ).val
  have hi : i < 7 := (cyclicExp F E hdeg hγ σ).isLt
  have hj : j < 7 := (cyclicExp F E hdeg hγ τ).isLt
  have hmul : (cyclicExp F E hdeg hγ (σ * τ)).val = (i + j) % 7 :=
    cyclicExp_mul F E hdeg hγ σ τ
  have hfix : σ (((u⁻¹) ^ j : Eˣ) : E) = (((u⁻¹) ^ j : Eˣ) : E) := by
    simp [u, map_pow]
  have hc7 : (cyclicTwoCocycle F E hdeg γ hγ a ^ 7).toFun σ τ =
      (if i + j < 7 then (1 : Eˣ) else u) ^ 7 := by
    rw [twoCocycle_pow_toFun]
    simp [cyclicTwoCocycle_toFun, i, j, u]
  have h1 : ((1 : TwoCocycle F E).toFun σ τ : E) = 1 := rfl
  dsimp only
  rw [h1, hc7, hfix, hmul]
  simp only [Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val]
  split_ifs with h
  · rw [Units.val_one, one_pow, one_mul, Nat.mod_eq_of_lt h]
    have hu : (u : E) ≠ 0 := u.ne_zero
    field_simp [hu]
    rw [← pow_add, add_comm]
  · have hmod : 7 + (i + j) % 7 = j + i := by omega
    have hu : (u : E) ≠ 0 := u.ne_zero
    field_simp [hu]
    rw [← pow_add, ← pow_add, hmod]

/-- The cyclic algebra `(E / F, γ, a)` has `F`-dimension `49 = 7²`. -/
theorem cyclicAlgebra_finrank (a : Fˣ) :
    Module.finrank F (CyclicAlgebra F E hdeg γ hγ a) = 49 := by
  rw [CrossedProduct.finrank_eq_finrank_sq, hdeg]
  norm_num

/-- The canonical generator `z = basis γ` of `CyclicAlgebra F E hdeg γ hγ a` satisfies
`z * inc x = inc (γ x) * z` for every `x ∈ E`. -/
theorem cyclicAlgebra_z_mul_inc (a : Fˣ) (x : E) :
    CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) γ *
        CrossedProduct.inc (cyclicTwoCocycle F E hdeg γ hγ a) x =
      CrossedProduct.inc (cyclicTwoCocycle F E hdeg γ hγ a) (γ x) *
        CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) γ :=
  CrossedProduct.basis_mul_inc (c := cyclicTwoCocycle F E hdeg γ hγ a) γ x

/-- Powers of the canonical generator `z = basis γ` for `1 ≤ k ≤ 6` equal `basis (γ ^ k)`. -/
private theorem cyclicAlgebra_z_pow_of_lt (a : Fˣ) :
    ∀ k : ℕ, 1 ≤ k → k < 7 →
      (CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) γ) ^ k =
        CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) (γ ^ k)
  | 0, h1, _ => by omega
  | 1, _, _ => by simp
  | k + 2, _, hk => by
    have ih := cyclicAlgebra_z_pow_of_lt a (k + 1) (by omega) (by omega)
    rw [pow_succ, ih, CrossedProduct.basis_mul_basis]
    have hlt : (cyclicExp F E hdeg hγ (γ ^ (k + 1))).val +
        (cyclicExp F E hdeg hγ γ).val < 7 := by
      rw [cyclicExp_pow_of_lt F E hdeg γ hγ (by omega), cyclicExp_gen]
      dsimp
      omega
    have hc : ((cyclicTwoCocycle F E hdeg γ hγ a).toFun (γ ^ (k + 1)) γ : E) = 1 := by
      rw [cyclicTwoCocycle_toFun]
      simp [hlt]
    rw [hc, map_one, one_mul, ← pow_succ]

/-- The canonical generator `z = basis γ` of `CyclicAlgebra F E hdeg γ hγ a` satisfies
`z ^ 7 = algebraMap F _ a`. -/
theorem cyclicAlgebra_z_pow_seven (a : Fˣ) :
    (CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) γ) ^ 7 =
      algebraMap F (CyclicAlgebra F E hdeg γ hγ a) a := by
  have h6 := cyclicAlgebra_z_pow_of_lt F E hdeg γ hγ a 6 (by omega) (by omega)
  rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ, h6, CrossedProduct.basis_mul_basis]
  have hge : ¬ ((cyclicExp F E hdeg hγ (γ ^ 6)).val +
      (cyclicExp F E hdeg hγ γ).val < 7) := by
    rw [cyclicExp_pow_of_lt F E hdeg γ hγ (by omega), cyclicExp_gen]
    dsimp
    omega
  have hc : ((cyclicTwoCocycle F E hdeg γ hγ a).toFun (γ ^ 6) γ : E) = algebraMap F E a := by
    rw [cyclicTwoCocycle_toFun]
    simp [hge]
  have h7 : γ ^ 6 * γ = 1 := by
    rw [← pow_succ, show (6 + 1 : ℕ) = 7 from rfl, ← orderOf_eq_seven F E hdeg hγ,
      pow_orderOf_eq_one]
  have h11 : (cyclicTwoCocycle F E hdeg γ hγ a).toFun 1 1 = 1 := by
    rw [cyclicTwoCocycle_toFun, cyclicExp_one]
    simp
  rw [hc, h7]
  have hone : CrossedProduct.basis (cyclicTwoCocycle F E hdeg γ hγ a) 1 = 1 := by
    have hinc := CrossedProduct.inc_apply (c := cyclicTwoCocycle F E hdeg γ hγ a) (1 : E)
    rw [map_one, h11, inv_one, Units.val_one, mul_one, one_smul] at hinc
    exact hinc.symm
  rw [hone, mul_one]
  exact (CrossedProduct.inc (cyclicTwoCocycle F E hdeg γ hγ a)).commutes (a : F)

/-- Multiplicativity of cyclic algebra Brauer classes: `[(E/F, γ, a * b)] = [(E/F, γ, a)] * [(E/F, γ, b)]`. -/
theorem cyclicAlgebraClass_mul (a b : Fˣ) :
    cyclicAlgebraClass F E hdeg γ hγ (a * b) =
      cyclicAlgebraClass F E hdeg γ hγ a * cyclicAlgebraClass F E hdeg γ hγ b := by
  unfold cyclicAlgebraClass
  rw [cyclicTwoCocycle_mul, TauCeti.BrauerGroup.crossedProductClass_mul]

/-- The cyclic algebra Brauer class for `a = 1` is trivial. -/
theorem cyclicAlgebraClass_one :
    cyclicAlgebraClass F E hdeg γ hγ 1 = 1 := by
  unfold cyclicAlgebraClass
  rw [cyclicTwoCocycle_one]
  exact TauCeti.BrauerGroup.crossedProductClass_one (K := F) (L := E)

/-- Power formula `[(E/F, γ, a)] ^ r = [(E/F, γ, a ^ r)]`. -/
theorem cyclicAlgebraClass_pow (a : Fˣ) (r : ℕ) :
    (cyclicAlgebraClass F E hdeg γ hγ a) ^ r =
      cyclicAlgebraClass F E hdeg γ hγ (a ^ r) := by
  induction r with
  | zero => simp [cyclicAlgebraClass_one]
  | succ r ih => rw [pow_succ, pow_succ, ih, cyclicAlgebraClass_mul]

/-- Every cyclic algebra of degree `7` has `7`-torsion Brauer class: `[(E/F, γ, a)] ^ 7 = 1`. -/
theorem cyclicAlgebraClass_pow_seven (a : Fˣ) :
    (cyclicAlgebraClass F E hdeg γ hγ a) ^ 7 = 1 := by
  have hm : ∀ (c : TwoCocycle F E) (k : ℕ), (TauCeti.BrauerGroup.crossedProductClass c) ^ k =
      TauCeti.BrauerGroup.crossedProductClass (c ^ k) := by
    intro c k
    induction k with
    | zero => simp [TauCeti.BrauerGroup.crossedProductClass_one (K := F) (L := E)]
    | succ k ih => rw [pow_succ, pow_succ, ih, TauCeti.BrauerGroup.crossedProductClass_mul]
  unfold cyclicAlgebraClass
  rw [hm,
    TauCeti.BrauerGroup.crossedProductClass_eq_of_cohomologous
      (cyclicTwoCocycle_pow_seven_cohomologous_one F E hdeg γ hγ a),
    TauCeti.BrauerGroup.crossedProductClass_one (K := F) (L := E)]

/-- Every Brauer class of a cyclic algebra of degree `7` lies in `Br(F)[7]`. -/
theorem cyclicAlgebraSevenClasses_subset_brauerTorsion :
    cyclicAlgebraSevenClasses F ⊆ brauerTorsion F 7 := by
  rintro α ⟨E, _, _, _, _, hdeg, γ, hγ, a, rfl⟩
  exact cyclicAlgebraClass_pow_seven F E hdeg γ hγ a

/-- The subgroup generated by cyclic algebra classes of degree `7` is contained in `Br(F)[7]`. -/
theorem closure_cyclicAlgebraSevenClasses_le_brauerTorsion :
    Subgroup.closure (cyclicAlgebraSevenClasses F) ≤ brauerTorsion F 7 := by
  rw [Subgroup.closure_le]
  exact cyclicAlgebraSevenClasses_subset_brauerTorsion F

end AlbertCyclicSeven
