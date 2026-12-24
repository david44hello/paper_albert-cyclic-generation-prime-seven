-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.StatementsDefs
public import AlbertCyclicSeven.Defs.Section6Inputs
public import AlbertCyclicSeven.Proofs.CyclicAlgebraMatrix
public import AlbertCyclicSeven.Proofs.CyclicCupBridge
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Algebra.BrauerGroup.Group
public import TauCeti.Algebra.CrossedProduct.Comparison

/-!
# Degree-7 symbol algebras `(z, a)_ζ` and their Galois cohomology class

For a field `L` containing a primitive `7`th root of unity `ζ` and units `z, a ∈ Lˣ`:
* Proves `U⁷ = z · I₄₉`, `V⁷ = a · I₄₉`, and `U V = ζ V U` for `symbolMatU z` and `symbolMatV ζ a`,
  constructs the `49`-element basis `{Uⁱ Vʲ}` of `symbolAlgebraSubalgebra L ζ z a`, and establishes
  the universal property `symbolAlgebraHom`.
* If `z` is a `7`th power in `Lˣ`, proves `symbolAlgebraSubalgebra L ζ z a ≃ₐ[L] Matrix (Fin 7) (Fin 7) L`
  (split, Brauer class `1`).
* If `z` is not a `7`th power in `Lˣ`, proves `X⁷ - z` is irreducible over `L`, constructs the
  degree-`7` cyclic Kummer extension `E = L(z^{1/7})` with generator `γ(z^{1/7}) = ζ⁻¹ z^{1/7}`,
  and proves `symbolAlgebraSubalgebra L ζ z a ≃ₐ[L] CyclicAlgebra L E hdeg γ hγ a`.
* Bundles `symbolAlgebraCSA` (`CSA L`) and proves `symbolAlgebra_brauerCohomology`: its Brauer
  cohomology class in `H²(G_L, (Lˢ)ˣ)` is `(h2KummerToUnits L 7).hom ((a)_L ⌣ χ_ζ(z))`.
-/

public section

namespace AlbertCyclicSeven

open Polynomial TauCeti TauCeti.ContCohomology

section PrimRootUnit

/-- A field containing a primitive `7`th root of unity has `7 ≠ 0`. -/
theorem isUnit_seven_of_isPrimitiveRoot {L : Type*} [Field L] {ζ : L} (hζ : IsPrimitiveRoot ζ 7) :
    IsUnit (7 : L) := by
  rw [isUnit_iff_ne_zero]
  intro h7
  have hsub : (ζ - 1) ^ 7 = 0 := by
    linear_combination hζ.pow_eq_one -
      h7 * (ζ ^ 6 - 3 * ζ ^ 5 + 5 * ζ ^ 4 - 5 * ζ ^ 3 + 3 * ζ ^ 2 - ζ)
  have h1 : ζ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  exact hζ.ne_one (by norm_num) h1

end PrimRootUnit

section SymbolMatrixRelations

variable {L : Type*} [Field L]

/-- Explicit entries of `(symbolMatU z) ^ k` for `0 ≤ k ≤ 7`. -/
private theorem symbolMatU_pow_apply (z : Lˣ) :
    ∀ k : ℕ, k ≤ 7 → ∀ p q : Fin 7 × Fin 7,
      ((symbolMatU z) ^ k) p q =
        if p.2 = q.2 then
          if q.1.val + k < 7 then (if p.1.val = q.1.val + k then (1 : L) else 0)
          else if p.1.val + 7 = q.1.val + k then (z : L) else 0
        else 0
  | 0, _, p, q => by
    simp only [pow_zero, Matrix.one_apply, add_zero, q.1.isLt, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      by_cases h2 : p.2 = q.2
      · have h1 : p.1.val ≠ q.1.val := fun h => hpq (Prod.ext (Fin.ext h) h2)
        simp [h2, h1]
      · simp [h2]
  | k + 1, hk, p, q => by
    rw [pow_succ', Matrix.mul_apply]
    have ih := symbolMatU_pow_apply z k (by omega)
    let r : Fin 7 × Fin 7 := (⟨(q.1.val + k) % 7, Nat.mod_lt _ (by norm_num)⟩, q.2)
    rw [Finset.sum_eq_single r]
    · rw [ih r q]
      simp only [symbolMatU, Matrix.of_apply, r, ↓reduceIte]
      have hp := p.1.isLt; have hq := q.1.isLt
      by_cases h2 : p.2 = q.2
      · simp only [h2, ↓reduceIte]
        by_cases hqk : q.1.val + k < 7
        · have hmod : (q.1.val + k) % 7 = q.1.val + k := Nat.mod_eq_of_lt hqk
          simp only [hqk, hmod, ↓reduceIte, mul_one]
          by_cases hqk1 : q.1.val + (k + 1) < 7
          · have hne6 : ¬ (q.1.val + k = 6 ∧ p.1.val = 0) := by omega
            simp only [hqk1, hne6, ↓reduceIte, show q.1.val + k + 1 = q.1.val + (k + 1) by omega]
          · have heq6 : q.1.val + k = 6 := by omega
            have hne7 : ¬ (p.1.val = 6 + 1) := by omega
            have hiff : p.1.val = 0 ↔ p.1.val + 7 = q.1.val + (k + 1) := by omega
            simp only [hqk1, heq6, hne7, true_and, ↓reduceIte, hiff]
        · have hqk1 : ¬ (q.1.val + (k + 1) < 7) := by omega
          have hmod : (q.1.val + k) % 7 + 7 = q.1.val + k := by omega
          have hne6 : ¬ ((q.1.val + k) % 7 = 6 ∧ p.1.val = 0) := by omega
          have hiff : p.1.val = (q.1.val + k) % 7 + 1 ↔ p.1.val + 7 = q.1.val + (k + 1) := by omega
          simp only [hqk, hqk1, hmod, hne6, ↓reduceIte, hiff]
          split_ifs <;> simp
      · simp [h2]
    · intro t _ htr
      rw [ih t q]
      by_cases ht2 : t.2 = q.2
      · have ht1 : t.1.val ≠ (q.1.val + k) % 7 := fun h => htr (Prod.ext (Fin.ext h) ht2)
        have hq := q.1.isLt; have ht := t.1.isLt
        by_cases hqk : q.1.val + k < 7
        · have hne : t.1.val ≠ q.1.val + k := by omega
          simp [ht2, hqk, hne]
        · have hne : t.1.val + 7 ≠ q.1.val + k := by omega
          simp [ht2, hqk, hne]
      · simp [ht2]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- `U⁷ = z · I₄₉`. -/
theorem symbolMatU_pow_seven (z : Lˣ) :
    (symbolMatU z) ^ 7 = algebraMap L (Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) L) (z : L) := by
  ext p q
  rw [symbolMatU_pow_apply z 7 (le_refl 7) p q, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_apply]
  have hnot : ¬ (q.1.val + 7 < 7) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ↓reduceIte]
    by_cases h2 : p.2 = q.2
    · have h1 : p.1.val ≠ q.1.val := fun h => hpq (Prod.ext (Fin.ext h) h2)
      simp [h2, h1]
    · simp [h2]

/-- Explicit entries of `(symbolMatV ζ a) ^ k` for `0 ≤ k ≤ 7`. -/
private theorem symbolMatV_pow_apply (ζ : L) (a : Lˣ) :
    ∀ k : ℕ, k ≤ 7 → ∀ p q : Fin 7 × Fin 7,
      ((symbolMatV ζ a) ^ k) p q =
        if p.1 = q.1 then
          if q.2.val + k < 7 then
            if p.2.val = q.2.val + k then (ζ⁻¹ ^ p.1.val) ^ k else 0
          else if p.2.val + 7 = q.2.val + k then (ζ⁻¹ ^ p.1.val) ^ k * (a : L) else 0
        else 0
  | 0, _, p, q => by
    simp only [pow_zero, Matrix.one_apply, add_zero, q.2.isLt, ↓reduceIte]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2.val ≠ q.2.val := fun h => hpq (Prod.ext h1 (Fin.ext h))
        simp [h1, h2]
      · simp [h1]
  | k + 1, hk, p, q => by
    rw [pow_succ', Matrix.mul_apply]
    have ih := symbolMatV_pow_apply ζ a k (by omega)
    let r : Fin 7 × Fin 7 := (q.1, ⟨(q.2.val + k) % 7, Nat.mod_lt _ (by norm_num)⟩)
    rw [Finset.sum_eq_single r]
    · rw [ih r q]
      simp only [symbolMatV, Matrix.of_apply, r, ↓reduceIte]
      have hp := p.2.isLt; have hq := q.2.isLt
      by_cases h1 : p.1 = q.1
      · simp only [h1, ↓reduceIte]
        by_cases hqk : q.2.val + k < 7
        · have hmod : (q.2.val + k) % 7 = q.2.val + k := Nat.mod_eq_of_lt hqk
          simp only [hqk, hmod, ↓reduceIte]
          by_cases hqk1 : q.2.val + (k + 1) < 7
          · have hne6 : ¬ (q.2.val + k = 6 ∧ p.2.val = 0) := by omega
            simp only [hqk1, hne6, ↓reduceIte, show q.2.val + k + 1 = q.2.val + (k + 1) by omega]
            split_ifs
            · rw [← pow_succ']
            · simp
          · have heq6 : q.2.val + k = 6 := by omega
            have hne7 : ¬ (p.2.val = 6 + 1) := by omega
            have hiff : p.2.val = 0 ↔ p.2.val + 7 = q.2.val + (k + 1) := by omega
            simp only [hqk1, heq6, hne7, true_and, ↓reduceIte, hiff]
            split_ifs
            · rw [pow_succ']; ring
            · simp
        · have hqk1 : ¬ (q.2.val + (k + 1) < 7) := by omega
          have hmod : (q.2.val + k) % 7 + 7 = q.2.val + k := by omega
          have hne6 : ¬ ((q.2.val + k) % 7 = 6 ∧ p.2.val = 0) := by omega
          have hiff : p.2.val = (q.2.val + k) % 7 + 1 ↔ p.2.val + 7 = q.2.val + (k + 1) := by omega
          simp only [hqk, hqk1, hmod, hne6, ↓reduceIte, hiff]
          split_ifs
          · rw [pow_succ']; ring
          · simp
      · simp [h1]
    · intro t _ htr
      rw [ih t q]
      by_cases ht1 : t.1 = q.1
      · have ht2 : t.2.val ≠ (q.2.val + k) % 7 := fun h => htr (Prod.ext ht1 (Fin.ext h))
        have hq := q.2.isLt; have ht := t.2.isLt
        by_cases hqk : q.2.val + k < 7
        · have hne : t.2.val ≠ q.2.val + k := by omega
          simp [ht1, hqk, hne]
        · have hne : t.2.val + 7 ≠ q.2.val + k := by omega
          simp [ht1, hqk, hne]
      · simp [ht1]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- `V⁷ = a · I₄₉` whenever `ζ⁷ = 1`. -/
theorem symbolMatV_pow_seven {ζ : L} (hζ7 : ζ ^ 7 = 1) (a : Lˣ) :
    (symbolMatV ζ a) ^ 7 = algebraMap L (Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) L) (a : L) := by
  ext p q
  rw [symbolMatV_pow_apply ζ a 7 (le_refl 7) p q, Matrix.algebraMap_eq_diagonal,
    Matrix.diagonal_apply]
  have hζinv7 : (ζ⁻¹ ^ p.1.val) ^ 7 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ7, inv_one, one_pow]
  have hnot : ¬ (q.2.val + 7 < 7) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, hζinv7, one_mul]
    rfl
  · simp only [hpq, ↓reduceIte]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2.val ≠ q.2.val := fun h => hpq (Prod.ext h1 (Fin.ext h))
      simp [h1, h2]
    · simp [h1]

/-- Commutation relation `U * V = ζ • (V * U)` whenever `ζ⁷ = 1` and `ζ ≠ 0`. -/
theorem symbolMatU_mul_symbolMatV {ζ : L} (hζ7 : ζ ^ 7 = 1) (hζ0 : ζ ≠ 0) (z a : Lˣ) :
    symbolMatU z * symbolMatV ζ a = ζ • (symbolMatV ζ a * symbolMatU z) := by
  ext p q
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mul_apply]
  let t1 : Fin 7 × Fin 7 := (q.1, p.2)
  let t2 : Fin 7 × Fin 7 := (p.1, q.2)
  have hL : ∑ t : Fin 7 × Fin 7, symbolMatU z p t * symbolMatV ζ a t q =
      symbolMatU z p t1 * symbolMatV ζ a t1 q := by
    refine Finset.sum_eq_single t1 ?_ (fun h => absurd (Finset.mem_univ t1) h)
    intro t _ ht
    simp only [symbolMatU, symbolMatV, Matrix.of_apply]
    by_cases hA : p.2 = t.2
    · by_cases hB : t.1 = q.1
      · exact absurd (Prod.ext hB hA.symm : t = t1) ht
      · simp [hB]
    · simp [hA]
  have hR : ∑ t : Fin 7 × Fin 7, symbolMatV ζ a p t * symbolMatU z t q =
      symbolMatV ζ a p t2 * symbolMatU z t2 q := by
    refine Finset.sum_eq_single t2 ?_ (fun h => absurd (Finset.mem_univ t2) h)
    intro t _ ht
    simp only [symbolMatV, symbolMatU, Matrix.of_apply]
    by_cases hA : p.1 = t.1
    · by_cases hB : t.2 = q.2
      · exact absurd (Prod.ext hA.symm hB : t = t2) ht
      · simp [hB]
    · simp [hA]
  rw [hL, hR]
  simp only [symbolMatU, symbolMatV, Matrix.of_apply, t1, t2, ↓reduceIte]
  have hζ6 : ζ⁻¹ ^ 6 = ζ := by
    have h1 : ζ * ζ ^ 6 = 1 := by rw [← pow_succ', hζ7]
    have hinv : ζ⁻¹ = ζ ^ 6 := inv_eq_of_mul_eq_one_right h1
    calc ζ⁻¹ ^ 6 = (ζ ^ 6) ^ 6 := by rw [hinv]
      _ = (ζ ^ 7) ^ 5 * ζ := by ring
      _ = ζ := by rw [hζ7, one_pow, one_mul]
  split_ifs <;> simp_all [pow_succ, mul_left_comm, mul_comm]
  all_goals try field_simp [hζ0]

/-- Column `(0, 0)` of `Uⁱ Vʲ` is the standard basis vector `e_{(i, j)}`. -/
theorem symbolMatU_pow_mul_symbolMatV_pow_col0 (ζ : L) (z a : Lˣ) (i j : Fin 7)
    (p : Fin 7 × Fin 7) :
    ((symbolMatU z) ^ i.val * (symbolMatV ζ a) ^ j.val) p (0, 0) =
      if p = (i, j) then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0, j)]
  · rw [symbolMatU_pow_apply z i.val (le_of_lt i.isLt) p (0, j),
      symbolMatV_pow_apply ζ a j.val (le_of_lt j.isLt) (0, j) (0, 0)]
    simp only [Fin.val_zero, zero_add, i.isLt, j.isLt, ↓reduceIte, pow_zero, one_pow, mul_one]
    by_cases hp : p = (i, j)
    · subst hp; simp
    · simp only [hp, ↓reduceIte]
      by_cases h2 : p.2 = j
      · have h1 : p.1.val ≠ i.val := fun h => hp (Prod.ext (Fin.ext h) h2)
        simp [h2, h1]
      · simp [h2]
  · intro t _ ht
    rw [symbolMatV_pow_apply ζ a j.val (le_of_lt j.isLt) t (0, 0)]
    simp only [Fin.val_zero, zero_add, j.isLt, ↓reduceIte]
    by_cases h1 : t.1 = 0
    · have h2 : t.2.val ≠ j.val := fun h => ht (Prod.ext h1 (Fin.ext h))
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ (0, j)) h

/-- General power commutation in any `L`-algebra where `u * v = ζ • (v * u)`. -/
theorem pow_comm_of_mul_eq_smul {R : Type*} [Ring R] [Algebra L R] {ζ : L} (hζ0 : ζ ≠ 0)
    {u v : R} (huv : u * v = ζ • (v * u)) :
    ∀ j i : ℕ, v ^ j * u ^ i = (ζ⁻¹ ^ (i * j)) • (u ^ i * v ^ j) := by
  have hvu : v * u = ζ⁻¹ • (u * v) := by
    rw [huv, smul_smul, inv_mul_cancel₀ hζ0, one_smul]
  have h1 : ∀ i : ℕ, v * u ^ i = (ζ⁻¹ ^ i) • (u ^ i * v) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', ← mul_assoc, hvu, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        ← pow_succ', ← mul_assoc, ← pow_succ']
  intro j i
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, h1 i, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_add]
    congr 2
    ring

end SymbolMatrixRelations

section BasisAndUniversal

variable (L : Type*) [Field L] (ζ : L) (hζ : IsPrimitiveRoot ζ 7) (z a : Lˣ)

/-- First generator `U` of `symbolAlgebraSubalgebra L ζ z a`. -/
noncomputable def symU : symbolAlgebraSubalgebra L ζ z a :=
  ⟨symbolMatU z, Algebra.subset_adjoin (by simp)⟩

/-- Second generator `V` of `symbolAlgebraSubalgebra L ζ z a`. -/
noncomputable def symV : symbolAlgebraSubalgebra L ζ z a :=
  ⟨symbolMatV ζ a, Algebra.subset_adjoin (by simp)⟩

private theorem symU_pow_seven :
    (symU L ζ z a) ^ 7 = algebraMap L (symbolAlgebraSubalgebra L ζ z a) (z : L) := by
  apply Subtype.ext
  simpa [symU] using symbolMatU_pow_seven z

include hζ in
private theorem symV_pow_seven :
    (symV L ζ z a) ^ 7 = algebraMap L (symbolAlgebraSubalgebra L ζ z a) (a : L) := by
  apply Subtype.ext
  simpa [symV] using symbolMatV_pow_seven hζ.pow_eq_one a

include hζ in
private theorem symU_mul_symV :
    symU L ζ z a * symV L ζ z a = ζ • (symV L ζ z a * symU L ζ z a) := by
  apply Subtype.ext
  simpa [symU, symV] using symbolMatU_mul_symbolMatV hζ.pow_eq_one (hζ.ne_zero (by norm_num)) z a

/-- The `49` basis vectors `Uⁱ Vʲ` inside `symbolAlgebraSubalgebra L ζ z a`. -/
noncomputable def symBasisVec (p : Fin 7 × Fin 7) : symbolAlgebraSubalgebra L ζ z a :=
  (symU L ζ z a) ^ p.1.val * (symV L ζ z a) ^ p.2.val

private theorem symBasisVec_linearIndependent :
    LinearIndependent L (symBasisVec L ζ z a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have h0 : ((∑ q : Fin 7 × Fin 7, c q • symBasisVec L ζ z a q :
      symbolAlgebraSubalgebra L ζ z a) : Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) L) p (0, 0) = 0 := by
    rw [hc]; rfl
  rw [AddSubmonoidClass.coe_finsetSum] at h0
  simp only [Matrix.sum_apply, Subalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul] at h0
  rw [Finset.sum_eq_single p] at h0
  · change c p * (((symbolMatU z) ^ p.1.val * (symbolMatV ζ a) ^ p.2.val) p (0, 0)) = 0 at h0
    rw [symbolMatU_pow_mul_symbolMatV_pow_col0 ζ z a p.1 p.2 p] at h0
    simpa using h0
  · intro q _ hqp
    change c q * (((symbolMatU z) ^ q.1.val * (symbolMatV ζ a) ^ q.2.val) p (0, 0)) = 0
    rw [symbolMatU_pow_mul_symbolMatV_pow_col0 ζ z a q.1 q.2 p]
    simp [Ne.symm hqp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

include hζ in
private theorem mul_pow_mod_seven {R : Type*} [Ring R] [Algebra L R]
    {u v : R} (hu : u ^ 7 = algebraMap L R (z : L)) (hv : v ^ 7 = algebraMap L R (a : L))
    (huv : u * v = ζ • (v * u)) (p q : Fin 7 × Fin 7) :
    (u ^ p.1.val * v ^ p.2.val) * (u ^ q.1.val * v ^ q.2.val) =
      (ζ⁻¹ ^ (q.1.val * p.2.val) *
        (if p.1.val + q.1.val < 7 then (1 : L) else (z : L)) *
        (if p.2.val + q.2.val < 7 then (1 : L) else (a : L))) •
        (u ^ ((p.1.val + q.1.val) % 7) * v ^ ((p.2.val + q.2.val) % 7)) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hcomm := pow_comm_of_mul_eq_smul hζ0 huv p.2.val q.1.val
  have hmul : (u ^ p.1.val * v ^ p.2.val) * (u ^ q.1.val * v ^ q.2.val) =
      (ζ⁻¹ ^ (q.1.val * p.2.val)) • (u ^ (p.1.val + q.1.val) * v ^ (p.2.val + q.2.val)) := by
    calc (u ^ p.1.val * v ^ p.2.val) * (u ^ q.1.val * v ^ q.2.val)
        = u ^ p.1.val * (v ^ p.2.val * u ^ q.1.val) * v ^ q.2.val := by simp [mul_assoc]
      _ = u ^ p.1.val * ((ζ⁻¹ ^ (q.1.val * p.2.val)) • (u ^ q.1.val * v ^ p.2.val)) *
            v ^ q.2.val := by rw [hcomm]
      _ = (ζ⁻¹ ^ (q.1.val * p.2.val)) •
            ((u ^ p.1.val * u ^ q.1.val) * (v ^ p.2.val * v ^ q.2.val)) := by
          simp [mul_assoc]
      _ = (ζ⁻¹ ^ (q.1.val * p.2.val)) •
            (u ^ (p.1.val + q.1.val) * v ^ (p.2.val + q.2.val)) := by
          rw [pow_add, pow_add]
  have hp1 := p.1.isLt; have hq1 := q.1.isLt
  have hp2 := p.2.isLt; have hq2 := q.2.isLt
  have hu_red : u ^ (p.1.val + q.1.val) =
      (if p.1.val + q.1.val < 7 then (1 : L) else (z : L)) • u ^ ((p.1.val + q.1.val) % 7) := by
    split_ifs with h1
    · rw [one_smul, Nat.mod_eq_of_lt h1]
    · have heq : p.1.val + q.1.val = 7 + (p.1.val + q.1.val) % 7 := by omega
      conv_lhs => rw [heq]
      rw [pow_add, hu, Algebra.smul_def]
  have hv_red : v ^ (p.2.val + q.2.val) =
      (if p.2.val + q.2.val < 7 then (1 : L) else (a : L)) • v ^ ((p.2.val + q.2.val) % 7) := by
    split_ifs with h2
    · rw [one_smul, Nat.mod_eq_of_lt h2]
    · have heq : p.2.val + q.2.val = 7 + (p.2.val + q.2.val) % 7 := by omega
      conv_lhs => rw [heq]
      rw [pow_add, hv, Algebra.smul_def]
  rw [hmul, hu_red, hv_red, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]

include hζ in
private theorem symBasisVec_span_eq_top :
    Submodule.span L (Set.range (symBasisVec L ζ z a)) = ⊤ := by
  let S_sub : Submodule L (Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) L) :=
    Submodule.span L (Set.range fun p : Fin 7 × Fin 7 =>
      (symbolMatU z) ^ p.1.val * (symbolMatV ζ a) ^ p.2.val)
  have hmul_closed : ∀ x ∈ S_sub, ∀ y ∈ S_sub, x * y ∈ S_sub := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨q, rfl⟩
        rw [mul_pow_mod_seven L ζ hζ z a (symbolMatU_pow_seven z)
          (symbolMatV_pow_seven hζ.pow_eq_one a)
          (symbolMatU_mul_symbolMatV hζ.pow_eq_one (hζ.ne_zero (by norm_num)) z a) p q]
        exact S_sub.smul_mem _ (Submodule.subset_span ⟨(⟨(p.1.val + q.1.val) % 7,
          Nat.mod_lt _ (by norm_num)⟩, ⟨(p.2.val + q.2.val) % 7, Nat.mod_lt _ (by norm_num)⟩), rfl⟩)
      · rw [mul_zero]; exact S_sub.zero_mem
      · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact S_sub.add_mem h₁ h₂
      · intro c y _ hy'; rw [mul_smul_comm]; exact S_sub.smul_mem c hy'
    · intro y _; rw [zero_mul]; exact S_sub.zero_mem
    · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact S_sub.add_mem (h₁ y hy) (h₂ y hy)
    · intro c x _ hx' y hy; rw [smul_mul_assoc]; exact S_sub.smul_mem c (hx' y hy)
  let A_sub : Subalgebra L (Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) L) :=
    { S_sub with
      one_mem' := Submodule.subset_span ⟨(0, 0), by simp⟩
      mul_mem' := fun hx hy => hmul_closed _ hx _ hy
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S_sub.smul_mem c (Submodule.subset_span ⟨(0, 0), by simp⟩) }
  have hle : symbolAlgebraSubalgebra L ζ z a ≤ A_sub := by
    rw [symbolAlgebraSubalgebra, Algebra.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact Submodule.subset_span ⟨(1, 0), by simp⟩
    · exact Submodule.subset_span ⟨(0, 1), by simp⟩
  rw [eq_top_iff]
  intro x _
  have hxA : (x : Matrix (Fin 7 × Fin 7) (Fin 7 × Fin 7) L) ∈ S_sub := hle x.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hxA ⊢
  obtain ⟨c, hc⟩ := hxA
  refine ⟨c, ?_⟩
  apply Subtype.ext
  simpa [symBasisVec, symU, symV] using hc

include hζ in
/-- The `49`-element `L`-basis `{Uⁱ Vʲ}` of `symbolAlgebraSubalgebra L ζ z a`. -/
noncomputable def symbolAlgebraBasis :
    Module.Basis (Fin 7 × Fin 7) L (symbolAlgebraSubalgebra L ζ z a) :=
  Module.Basis.mk (symBasisVec_linearIndependent L ζ z a)
    (by rw [symBasisVec_span_eq_top L ζ hζ z a])

include hζ in
theorem symbolAlgebra_finrank :
    Module.finrank L (symbolAlgebraSubalgebra L ζ z a) = 49 := by
  rw [Module.finrank_eq_card_basis (symbolAlgebraBasis L ζ hζ z a)]
  decide

include hζ in
/-- Universal property of `symbolAlgebraSubalgebra L ζ z a`: any pair `u, v` in an `L`-algebra `R`
satisfying `u⁷ = z`, `v⁷ = a`, and `u v = ζ v u` induces a unique `L`-algebra homomorphism
`symbolAlgebraSubalgebra L ζ z a →ₐ[L] R` sending `U ↦ u` and `V ↦ v`. -/
noncomputable def symbolAlgebraHom {R : Type*} [Ring R] [Algebra L R]
    (u v : R) (hu : u ^ 7 = algebraMap L R (z : L)) (hv : v ^ 7 = algebraMap L R (a : L))
    (huv : u * v = ζ • (v * u)) :
    symbolAlgebraSubalgebra L ζ z a →ₐ[L] R :=
  let B := symbolAlgebraBasis L ζ hζ z a
  let f : symbolAlgebraSubalgebra L ζ z a →ₗ[L] R :=
    B.constr L (fun p => u ^ p.1.val * v ^ p.2.val)
  have hf_basis : ∀ p : Fin 7 × Fin 7, f (B p) = u ^ p.1.val * v ^ p.2.val := fun p => by
    simp [f]
  AlgHom.ofLinearMap f
    (by
      have h0 : B (0, 0) = 1 := by
        simp [B, symbolAlgebraBasis, symBasisVec]
      rw [← h0, hf_basis (0, 0)]
      simp)
    (fun x y => by
      have hx : x = ∑ p, B.repr x p • B p := (B.sum_repr x).symm
      have hy : y = ∑ q, B.repr y q • B q := (B.sum_repr y).symm
      rw [hx, hy]
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, hf_basis]
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      have hBp : B p = (symU L ζ z a) ^ p.1.val * (symV L ζ z a) ^ p.2.val := by
        simp [B, symbolAlgebraBasis, symBasisVec]
      have hBq : B q = (symU L ζ z a) ^ q.1.val * (symV L ζ z a) ^ q.2.val := by
        simp [B, symbolAlgebraBasis, symBasisVec]
      rw [hBp, hBq,
        mul_pow_mod_seven L ζ hζ z a (symU_pow_seven L ζ z a) (symV_pow_seven L ζ hζ z a)
          (symU_mul_symV L ζ hζ z a) p q,
        mul_pow_mod_seven L ζ hζ z a hu hv huv p q, map_smul]
      congr 1
      have hidx : (symU L ζ z a) ^ ((p.1.val + q.1.val) % 7) *
            (symV L ζ z a) ^ ((p.2.val + q.2.val) % 7) =
          B (⟨(p.1.val + q.1.val) % 7, Nat.mod_lt _ (by norm_num)⟩,
             ⟨(p.2.val + q.2.val) % 7, Nat.mod_lt _ (by norm_num)⟩) := by
        simp [B, symbolAlgebraBasis, symBasisVec]
      rw [hidx, hf_basis])

include hζ in
theorem symbolAlgebraHom_symU {R : Type*} [Ring R] [Algebra L R]
    (u v : R) (hu : u ^ 7 = algebraMap L R (z : L)) (hv : v ^ 7 = algebraMap L R (a : L))
    (huv : u * v = ζ • (v * u)) :
    symbolAlgebraHom L ζ hζ z a u v hu hv huv (symU L ζ z a) = u := by
  have h10 : symbolAlgebraBasis L ζ hζ z a (1, 0) = symU L ζ z a := by
    simp [symbolAlgebraBasis, symBasisVec]
  rw [← h10]
  simp [symbolAlgebraHom]

include hζ in
theorem symbolAlgebraHom_symV {R : Type*} [Ring R] [Algebra L R]
    (u v : R) (hu : u ^ 7 = algebraMap L R (z : L)) (hv : v ^ 7 = algebraMap L R (a : L))
    (huv : u * v = ζ • (v * u)) :
    symbolAlgebraHom L ζ hζ z a u v hu hv huv (symV L ζ z a) = v := by
  have h01 : symbolAlgebraBasis L ζ hζ z a (0, 1) = symV L ζ z a := by
    simp [symbolAlgebraBasis, symBasisVec]
  rw [← h01]
  simp [symbolAlgebraHom]

end BasisAndUniversal

section SplitCase

variable (L : Type*) [Field L] (ζ : L) (hζ : IsPrimitiveRoot ζ 7) (z a : Lˣ)

/-- When `z = w⁷` is a `7`th power in `Lˣ`, `(z, a)_ζ ≃ₐ[L] M₇(L)`. -/
noncomputable def symbolAlgebraEquivMatrixOfPow (w : Lˣ) (hw : w ^ 7 = z) :
    symbolAlgebraSubalgebra L ζ z a ≃ₐ[L] Matrix (Fin 7) (Fin 7) L := by
  have h7L : (7 : L) ≠ 0 := (isUnit_seven_of_isPrimitiveRoot hζ).ne_zero
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hζ7 : ζ ^ 7 = 1 := hζ.pow_eq_one
  let u : Matrix (Fin 7) (Fin 7) L := Matrix.diagonal fun i : Fin 7 => (w : L) * ζ⁻¹ ^ i.val
  let v : Matrix (Fin 7) (Fin 7) L := cyclicShiftMat L L a
  have hu : u ^ 7 = algebraMap L (Matrix (Fin 7) (Fin 7) L) (z : L) := by
    ext i j
    rw [Matrix.diagonal_pow, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    split_ifs
    · rw [Pi.pow_apply, mul_pow, ← pow_mul, mul_comm i.val 7, pow_mul, inv_pow, hζ7, inv_one,
        one_pow, mul_one, ← Units.val_pow_eq_pow_val, hw]
      rfl
    · rfl
  have hv : v ^ 7 = algebraMap L (Matrix (Fin 7) (Fin 7) L) (a : L) :=
    cyclicShiftMat_pow_seven L L a
  have huv : u * v = ζ • (v * u) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [v, cyclicShiftMat, Matrix.of_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have hζ6 : ζ⁻¹ ^ 6 = ζ := by
      have h1 : ζ * ζ ^ 6 = 1 := by rw [← pow_succ', hζ7]
      have hinv : ζ⁻¹ = ζ ^ 6 := inv_eq_of_mul_eq_one_right h1
      calc ζ⁻¹ ^ 6 = (ζ ^ 6) ^ 6 := by rw [hinv]
        _ = (ζ ^ 7) ^ 5 * ζ := by ring
        _ = ζ := by rw [hζ7, one_pow, one_mul]
    split_ifs with h1 h2
    · rw [h1, mul_one, one_mul, pow_succ]
      field_simp [hζ0]
    · rcases h2 with ⟨hi, hj⟩
      rw [hi, hj, pow_zero, mul_one, hζ6]
      ring
    · simp
  let Ψ := symbolAlgebraHom L ζ hζ z a u v hu hv huv
  have hu_mem : u ∈ Ψ.range := ⟨symU L ζ z a, symbolAlgebraHom_symU L ζ hζ z a u v hu hv huv⟩
  have hv_mem : v ∈ Ψ.range := ⟨symV L ζ z a, symbolAlgebraHom_symV L ζ hζ z a u v hu hv huv⟩
  have hdiag_mem : ∀ k : Fin 7, Matrix.single k k (1 : L) ∈ Ψ.range := by
    intro k
    have heq : Matrix.single k k (1 : L) =
        (7 : L)⁻¹ • ∑ m : Fin 7, (((w⁻¹ : Lˣ) : L) * ζ ^ k.val) ^ m.val • u ^ m.val := by
      ext i j
      simp only [Matrix.single_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hu_pow : ∀ m : Fin 7, (u ^ m.val) i j =
          if i = j then ((w : L) * ζ⁻¹ ^ i.val) ^ m.val else 0 := fun m => by
        dsimp only [u]
        rw [Matrix.diagonal_pow, Matrix.diagonal_apply]
        split_ifs
        · rw [Pi.pow_apply]
        · rfl
      simp only [hu_pow]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hsum : ∑ m : Fin 7, (((w⁻¹ : Lˣ) : L) * ζ ^ k.val) ^ m.val *
              ((w : L) * ζ⁻¹ ^ i.val) ^ m.val =
            ∑ m : Fin 7, (ζ ^ k.val * ζ⁻¹ ^ i.val) ^ m.val := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← mul_pow]
          congr 1
          have hw0 : (w : L) ≠ 0 := w.ne_zero
          simp only [Units.val_inv_eq_inv_val]
          field_simp [hw0]
        rw [hsum]
        by_cases hki : k = i
        · subst hki
          have h1 : ζ ^ k.val * ζ⁻¹ ^ k.val = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
          simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_ofNat, ↓reduceIte, and_self]
          exact (inv_mul_cancel₀ h7L).symm
        · have hne : ζ ^ k.val * ζ⁻¹ ^ i.val ≠ 1 := by
            intro h1
            have hpow : ζ ^ k.val = ζ ^ i.val := by
              have := congrArg (· * ζ ^ i.val) h1
              simp only [mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, mul_one,
                one_mul] at this
              exact this
            exact hki (Fin.ext (hζ.pow_inj k.isLt i.isLt hpow))
          have hr7 : (ζ ^ k.val * ζ⁻¹ ^ i.val) ^ 7 = 1 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k.val 7, mul_comm i.val 7, pow_mul,
              pow_mul, inv_pow, hζ7, inv_one, one_pow, one_pow, mul_one]
          have hgeom : (ζ ^ k.val * ζ⁻¹ ^ i.val - 1) *
              ∑ m : Fin 7, (ζ ^ k.val * ζ⁻¹ ^ i.val) ^ m.val = 0 := by
            rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul, hr7, sub_self]
          have hzero := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)
          rw [hzero, mul_zero]
          simp [hki]
      · have hnot : ¬ (k = i ∧ k = j) := fun h => hij (h.1.symm.trans h.2)
        simp [hij, hnot]
    rw [heq]
    exact Ψ.range.smul_mem (sum_mem fun m _ => Ψ.range.smul_mem (pow_mem hu_mem m.val) _) _
  have hsingle_mem : ∀ k j : Fin 7, Matrix.single k j (1 : L) ∈ Ψ.range := by
    intro k j
    set d : ℕ := (j.val + 7 - k.val) % 7
    have hd : d < 7 := Nat.mod_lt _ (by norm_num)
    have hmul : Matrix.single k k (1 : L) * v ^ d =
        (if k.val + d < 7 then (1 : L) else (a : L)) • Matrix.single k j (1 : L) := by
      ext r s
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · by_cases hrk : r = k
        · subst hrk
          simp only [Matrix.single_apply, ↓reduceIte, true_and, one_mul]
          rw [cyclicShiftMat_pow_apply L L a d (le_of_lt hd) r s]
          have hr := r.isLt; have hj := j.isLt; have hs := s.isLt
          by_cases h1 : r.val + d < 7
          · have hiff : s.val = r.val + d ↔ j = s := by
              constructor
              · intro h; exact Fin.ext (by omega)
              · rintro rfl; omega
            simp only [h1, ↓reduceIte, one_mul, hiff]
          · have hiff : s.val + 7 = r.val + d ↔ j = s := by
              constructor
              · intro h; exact Fin.ext (by omega)
              · rintro rfl; omega
            simp only [h1, ↓reduceIte, hiff, Algebra.algebraMap_self, RingHom.id_apply]
            split_ifs <;> simp
        · simp [Ne.symm hrk]
      · intro t _ htk
        simp [Ne.symm htk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hcoeff_ne : (if k.val + d < 7 then (1 : L) else (a : L)) ≠ 0 := by
      split_ifs
      · exact one_ne_zero
      · exact a.ne_zero
    have hmem : (if k.val + d < 7 then (1 : L) else (a : L)) • Matrix.single k j (1 : L) ∈
        Ψ.range := by
      rw [← hmul]
      exact mul_mem (hdiag_mem k) (pow_mem hv_mem d)
    have hinv := Ψ.range.smul_mem hmem (if k.val + d < 7 then (1 : L) else (a : L))⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul] at hinv
  have hsurj : Function.Surjective Ψ := by
    intro M
    have hM : M = ∑ k : Fin 7, ∑ j : Fin 7, M k j • Matrix.single k j (1 : L) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs; simp [hjs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro k _ hkr
        exact Finset.sum_eq_zero fun j _ => by simp [hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hmem : M ∈ Ψ.range := by
      rw [hM]
      exact sum_mem fun k _ => sum_mem fun j _ => Ψ.range.smul_mem (hsingle_mem k j) _
    exact hmem
  have hdim : Module.finrank L (symbolAlgebraSubalgebra L ζ z a) =
      Module.finrank L (Matrix (Fin 7) (Fin 7) L) := by
    rw [symbolAlgebra_finrank L ζ hζ z a, Module.finrank_matrix, Module.finrank_self]
    decide
  have _ : FiniteDimensional L (symbolAlgebraSubalgebra L ζ z a) :=
    (symbolAlgebraBasis L ζ hζ z a).finiteDimensional_of_finite
  have hbij : Function.Bijective Ψ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ.toLinearMap) hdim).mpr hsurj,
      hsurj⟩
  exact AlgEquiv.ofBijective Ψ hbij

end SplitCase

section KummerCase

variable (L : Type) [Field L] (ζ : L) (hζ : IsPrimitiveRoot ζ 7)

include hζ in
/-- Kummer irreducibility for prime `7`: if `ζ ∈ L` is a primitive `7`th root of unity and
`z ∈ Lˣ` is not a `7`th power in `Lˣ`, then `X⁷ - z` is irreducible over `L`. -/
theorem irreducible_X_pow_seven_sub_C {z : Lˣ} (hz : ∀ w : Lˣ, w ^ 7 ≠ z) :
    Irreducible (X ^ 7 - C (z : L) : L[X]) := by
  have h7L : IsUnit (7 : L) := isUnit_seven_of_isPrimitiveRoot hζ
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map h7L z
  have hα_pow : ((α : SeparableClosure L) ^ 7) = algebraMap L (SeparableClosure L) (z : L) := by
    have := congrArg (fun u : (SeparableClosure L)ˣ => (u : SeparableClosure L)) hα
    simpa [Units.val_pow_eq_pow_val] using this
  have hmonic : (X ^ 7 - C (z : L) : L[X]).Monic := monic_X_pow_sub_C (z : L) (by norm_num)
  have hdeg7 : (X ^ 7 - C (z : L) : L[X]).natDegree = 7 := natDegree_X_pow_sub_C
  have hfactor : (X ^ 7 - C (z : L) : L[X]).map (algebraMap L (SeparableClosure L)) =
      ∏ k : Fin 7, (X - C (algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L))) := by
    set P : (SeparableClosure L)[X] :=
      ∏ k : Fin 7, (X - C (algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L)))
    have hP_monic : P.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
    have hP_deg : P.natDegree = 7 := by
      rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    set Q : (SeparableClosure L)[X] :=
      (X ^ 7 - C (z : L) : L[X]).map (algebraMap L (SeparableClosure L))
    have hQ_eq : Q = X ^ 7 - C (algebraMap L (SeparableClosure L) (z : L)) := by
      simp [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hQ_monic : Q.Monic := by rw [hQ_eq]; exact monic_X_pow_sub_C _ (by norm_num)
    have hQ_deg : Q.natDegree = 7 := by rw [hQ_eq]; exact natDegree_X_pow_sub_C
    have hroot : ∀ k : Fin 7,
        Q.IsRoot (algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L)) := by
      intro k
      rw [Polynomial.IsRoot, hQ_eq]
      simp only [eval_sub, eval_pow, eval_X, eval_C, mul_pow, ← map_pow, hα_pow]
      rw [← pow_mul, mul_comm k.val 7, pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul, sub_self]
    have hinj : Function.Injective
        (fun k : Fin 7 => algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L)) := by
      intro i j hij
      have hαne : (α : SeparableClosure L) ≠ 0 := α.ne_zero
      have hpow : ζ ^ i.val = ζ ^ j.val :=
        (algebraMap L (SeparableClosure L)).injective (mul_right_cancel₀ hαne hij)
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt hpow)
    have hdvd : P ∣ Q := by
      refine Finset.prod_dvd_of_coprime ?_ (fun k _ => dvd_iff_isRoot.mpr (hroot k))
      intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun heq => hij (hinj heq))))
    exact eq_of_monic_of_dvd_of_natDegree_le hP_monic hQ_monic hdvd (by rw [hQ_deg, hP_deg])
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hp_nu, hq_nu⟩
    have hp0 : p ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hpq
      exact hmonic.ne_zero hpq
    have hq0 : q ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hpq
      exact hmonic.ne_zero hpq
    have hp_deg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      exact hp_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hp0, hd0]; rfl))
    have hq_deg_pos : 0 < q.natDegree := by
      by_contra h0
      have hd0 : q.natDegree = 0 := by omega
      exact hq_nu (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0, hd0]; rfl))
    have hp_deg_lt : p.natDegree < 7 := by
      have hsum : p.natDegree + q.natDegree = 7 := by
        rw [← natDegree_mul hp0 hq0, ← hpq, hdeg7]
      omega
    let pm : L[X] := C p.leadingCoeff⁻¹ * p
    have hpm_monic : pm.Monic := monic_mul_leadingCoeff_inv hp0 |> fun h => by
      simpa [pm, mul_comm] using h
    have hpm_deg : pm.natDegree = p.natDegree := by
      rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp0))]
    have hpm_dvd : pm ∣ X ^ 7 - C (z : L) := by
      refine ⟨C p.leadingCoeff * q, ?_⟩
      symm
      calc pm * (C p.leadingCoeff * q)
          = C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
            simp only [pm, map_mul]; ring
        _ = X ^ 7 - C (z : L) := by
            rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp0), map_one, one_mul, hpq]
    let pmS : (SeparableClosure L)[X] := pm.map (algebraMap L (SeparableClosure L))
    have hpmS_monic : pmS.Monic := hpm_monic.map _
    have hpmS_dvd : pmS ∣ ∏ k : Fin 7,
        (X - C (algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L))) := by
      rw [← hfactor]
      exact Polynomial.map_dvd (algebraMap L (SeparableClosure L)) hpm_dvd
    have hprod_ne : (∏ k : Fin 7,
        (X - C (algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L)))) ≠ 0 :=
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero
    have hprod_splits : (∏ k : Fin 7,
        (X - C (algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L)))).Splits :=
      Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
    have hpmS_splits : pmS.Splits :=
      Polynomial.Splits.of_dvd hprod_splits hprod_ne hpmS_dvd
    have hroot_mem : ∀ r ∈ pmS.roots, ∃ k : Fin 7,
        r = algebraMap L (SeparableClosure L) (ζ ^ k.val) * (α : SeparableClosure L) := by
      intro r hr
      have hrt : pmS.IsRoot r := (mem_roots hpmS_monic.ne_zero).mp hr
      have hrtQ : (∏ k : Fin 7, (X - C (algebraMap L (SeparableClosure L) (ζ ^ k.val) *
          (α : SeparableClosure L)))).IsRoot r := by
        rcases hpmS_dvd with ⟨r', hr'⟩
        rw [Polynomial.IsRoot, hr', eval_mul, hrt.eq_zero, zero_mul]
      rw [Polynomial.IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hrtQ
      obtain ⟨k, _, hk⟩ := hrtQ
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hk
      exact ⟨k, hk⟩
    have hpmS_eq : pmS = (pmS.roots.map fun r => X - C r).prod := by
      have h := hpmS_splits.eq_prod_roots_of_monic hpmS_monic
      simpa using h
    have hcard : pmS.roots.card = p.natDegree := by
      rw [Polynomial.Splits.natDegree_eq_card_roots hpmS_splits |>.symm,
        hpm_monic.natDegree_map, hpm_deg]
    have hprod_eval : (pmS.roots.map fun r => -r).prod =
        algebraMap L (SeparableClosure L) (pm.eval 0) := by
      have h := congrArg (Polynomial.eval 0) hpmS_eq
      rw [eval_multiset_prod] at h
      simp only [pmS, eval_map, eval₂_at_zero, Multiset.map_map, Function.comp_def, eval_sub,
        eval_X, eval_C, zero_sub] at h
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact h.symm
    have hαd_in_L : ∃ c : L, algebraMap L (SeparableClosure L) c =
        (α : SeparableClosure L) ^ p.natDegree := by
      have hprod_factor : ∃ c₀ : L, c₀ ≠ 0 ∧
          (pmS.roots.map fun r => -r).prod =
            algebraMap L (SeparableClosure L) c₀ * (α : SeparableClosure L) ^ pmS.roots.card := by
        have hstep : ∀ s : Multiset (SeparableClosure L),
            (∀ r ∈ s, ∃ k : Fin 7, r = algebraMap L (SeparableClosure L) (ζ ^ k.val) *
              (α : SeparableClosure L)) →
            ∃ c₀ : L, c₀ ≠ 0 ∧
              (s.map fun r => -r).prod =
                algebraMap L (SeparableClosure L) c₀ * (α : SeparableClosure L) ^ s.card := by
          intro s
          induction s using Multiset.induction_on with
          | empty =>
            intro _; exact ⟨1, one_ne_zero, by simp⟩
          | cons r s ih =>
            intro hs
            obtain ⟨k, hk⟩ := hs r (Multiset.mem_cons_self r s)
            obtain ⟨c₀, hc₀, hprod⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
            refine ⟨-(ζ ^ k.val) * c₀, mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _
              (hζ.ne_zero (by norm_num)))) hc₀, ?_⟩
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, hprod, hk,
              map_mul, map_neg, pow_succ]
            ring
        exact hstep pmS.roots hroot_mem
      obtain ⟨c₀, hc₀, hprod⟩ := hprod_factor
      rw [hcard, hprod_eval] at hprod
      refine ⟨c₀⁻¹ * pm.eval 0, ?_⟩
      rw [map_mul, map_inv₀, hprod, ← mul_assoc, inv_mul_cancel₀
        (map_ne_zero_iff _ (algebraMap L (SeparableClosure L)).injective |>.mpr hc₀), one_mul]
    obtain ⟨c, hc⟩ := hαd_in_L
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hc
      exact pow_ne_zero _ α.ne_zero hc.symm
    let cu : Lˣ := Units.mk0 c hc_ne
    have hcu : Units.map (algebraMap L (SeparableClosure L)).toMonoidHom cu = α ^ p.natDegree := by
      apply Units.ext
      simpa [cu, Units.val_pow_eq_pow_val] using hc
    have hcop : Nat.Coprime p.natDegree 7 := by
      have hp7 : Nat.Prime 7 := by norm_num
      rw [Nat.coprime_comm]
      exact hp7.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp_deg_pos hp_deg_lt)
    let u_bez : ℤ := Nat.gcdA p.natDegree 7
    let v_bez : ℤ := Nat.gcdB p.natDegree 7
    have hbez : (p.natDegree : ℤ) * u_bez + (7 : ℤ) * v_bez = 1 := by
      have h := Nat.gcd_eq_gcd_ab p.natDegree 7
      rw [hcop.gcd_eq_one] at h
      simpa [u_bez, v_bez] using h.symm
    let w : Lˣ := cu ^ u_bez * z ^ v_bez
    have hw_img : Units.map (algebraMap L (SeparableClosure L)).toMonoidHom w = α := by
      simp only [w, map_mul, map_zpow, hcu, ← hα, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      have hbez' : (p.natDegree : ℤ) * u_bez + ((7 : ℕ) : ℤ) * v_bez = 1 := hbez
      rw [hbez', zpow_one]
    have hw7 : w ^ 7 = z := by
      apply Units.ext
      apply (algebraMap L (SeparableClosure L)).injective
      have h1 := congrArg (fun x : (SeparableClosure L)ˣ => ((x ^ 7 : (SeparableClosure L)ˣ) :
        SeparableClosure L)) hw_img
      simpa [Units.val_pow_eq_pow_val, hα_pow] using h1
    exact hz w hw7

end KummerCase

end AlbertCyclicSeven
