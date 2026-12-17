-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Prime

/-!
# Section 6: the degree of the seventh cyclotomic extension
-/

public section

namespace AlbertCyclicSeven

open Polynomial

namespace CyclotomicSeven

/-- `ζ` is integral over `F`: it is a root of `X ^ 7 - 1`. -/
theorem isIntegral_zeta {F L : Type*} [Field F] [Field L] [Algebra F L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 7) : IsIntegral F ζ :=
  (hζ.isIntegral (by norm_num)).tower_top

/-- `[L : F]` is the degree of the minimal polynomial of `ζ`. -/
theorem finrank_eq_natDegree {F L : Type*} [Field F] [Field L] [Algebra F L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 7) (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    Module.finrank F L = (minpoly F ζ).natDegree := by
  rw [← IntermediateField.finrank_top', ← hL,
    IntermediateField.adjoin.finrank (isIntegral_zeta hζ)]

/-- `L / F` is finite dimensional. -/
theorem finiteDimensional {F L : Type*} [Field F] [Field L] [Algebra F L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 7) (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    FiniteDimensional F L :=
  Module.finite_of_finrank_pos (by
    rw [finrank_eq_natDegree hζ hL]
    exact minpoly.natDegree_pos (isIntegral_zeta hζ))

/-- `L / F` is a cyclotomic extension for `{7}`. -/
theorem isCyclotomicExtension {F L : Type*} [Field F] [Field L] [Algebra F L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 7) (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    IsCyclotomicExtension {7} F L := by
  have : IsCyclotomicExtension {7} F (⊤ : IntermediateField F L) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin 7 F L
      (⊤ : IntermediateField F L) hζ).mpr hL.symm
  exact IsCyclotomicExtension.equiv _ _ _ IntermediateField.topEquiv

/-- `[L : F]` divides `6 = #(ZMod 7)ˣ`: the Galois group embeds into `(ZMod 7)ˣ`. -/
theorem finrank_dvd_six {F L : Type*} [Field F] [Field L] [Algebra F L] {ζ : L}
    (hζ : IsPrimitiveRoot ζ 7) (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    Module.finrank F L ∣ 6 := by
  have : FiniteDimensional F L := finiteDimensional hζ hL
  have : IsCyclotomicExtension {7} F L := isCyclotomicExtension hζ hL
  have : IsGalois F L := IsCyclotomicExtension.isGalois {7} F L
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hcard : Nat.card (ZMod 7)ˣ = 6 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← IsGalois.card_aut_eq_finrank, ← hcard]
  exact Subgroup.card_dvd_of_injective _ (hζ.autToPow_injective F)

/-- An idempotent of `L` comes from `F`. -/
theorem exists_algebraMap_of_sq_eq_self {F L : Type*} [Field F] [Field L] [Algebra F L]
    {e : L} (he : e ^ 2 = e) : ∃ a : F, algebraMap F L a = e := by
  have hprod : e * (e - 1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact ⟨1, by rw [map_one]; linear_combination -h⟩

/-- In characteristic `2`, `[L : F] ≤ 3`: `ζ` is a root of
`(X - ζ) (X - ζ ^ 2) (X - ζ ^ 4) = X ^ 3 - e₁ X ^ 2 + e₂ X - 1`, and `e₁, e₂ ∈ {0, 1}`. -/
theorem finrank_le_three_of_charTwo {F L : Type*} [Field F] [Field L] [Algebra F L]
    [CharP F 2] {ζ : L} (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    Module.finrank F L ≤ 3 := by
  have h7 : ζ ^ 7 = 1 := hζ.pow_eq_one
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap F L).injective 2
  have h2 : (2 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 2
  obtain ⟨a, ha⟩ := exists_algebraMap_of_sq_eq_self (F := F)
    (e := ζ + ζ ^ 2 + ζ ^ 4) (by linear_combination ζ * h7 + (ζ ^ 3 + ζ ^ 5 + ζ ^ 6) * h2)
  obtain ⟨b, hb⟩ := exists_algebraMap_of_sq_eq_self (F := F)
    (e := ζ ^ 3 + ζ ^ 5 + ζ ^ 6)
    (by linear_combination (ζ ^ 3 + ζ ^ 5) * h7 + (ζ ^ 8 + ζ ^ 9 + ζ ^ 11) * h2)
  set q : F[X] := X ^ 3 - C a * X ^ 2 + C b * X - 1 with hq_def
  have hq : aeval ζ q = 0 := by
    simp only [hq_def, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, ha, hb]
    linear_combination h7
  have hqdeg : q.natDegree ≤ 3 := by
    rw [hq_def]
    compute_degree
  have hqmon : q.Monic := by
    rw [hq_def]
    monicity!
  rw [finrank_eq_natDegree hζ hL]
  exact (natDegree_le_of_dvd (minpoly.dvd F ζ hq) hqmon.ne_zero).trans hqdeg

/-- `ζ ^ (p ^ 6) = ζ`, since `p ^ 6 ≡ 1 [MOD 7]` by Fermat (`p ≠ 7`). -/
theorem zeta_pow_pow_six {L : Type*} [Field L] (p : ℕ) [hpp : Fact p.Prime] (hp : p ≠ 7)
    {ζ : L} (hζ : IsPrimitiveRoot ζ 7) : ζ ^ p ^ 6 = ζ := by
  have hcop : Nat.Coprime p 7 := (Nat.coprime_primes hpp.out (by norm_num)).mpr hp
  have hmod : p ^ 6 % 7 = 1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime (by norm_num)] at h
    exact h
  rw [← Nat.div_add_mod (p ^ 6) 7, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul, hmod,
    pow_one]

/-- In characteristic `p ≠ 7`, the finite subfield `k' = {x | x ^ (p ^ 6) = x}` of `L`
contains `ζ`, hence generates `L` over `F`. -/
theorem exists_finite_subfield {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : p ≠ 7) {ζ : L} (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    ∃ k' : Subfield L, Finite k' ∧ IntermediateField.adjoin F (k' : Set L) = ⊤ := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  let k' : Subfield L := (iterateFrobenius L p 6).eqLocusField (RingHom.id L)
  have hmem : ∀ x : L, x ∈ k' ↔ x ^ p ^ 6 = x := fun x => by
    simp only [k', RingHom.mem_eqLocusField, iterateFrobenius_def, RingHom.id_apply]
  have hζk : ζ ∈ k' := (hmem ζ).2 (zeta_pow_pow_six p hp hζ)
  refine ⟨k', ?_, ?_⟩
  · have hq : 1 < p ^ 6 := Nat.one_lt_pow (by norm_num) (Fact.out : p.Prime).one_lt
    have hne : (X ^ p ^ 6 - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
    apply Set.Finite.to_subtype
    refine (X ^ p ^ 6 - X : L[X]).roots.toFinset.finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow,
      eval_X, sub_eq_zero]
    exact (hmem x).1 hx
  · rw [eq_top_iff, ← hL]
    exact IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr hζk)

end CyclotomicSeven

/-- Proof of Theorem A: for `L = F(ζ)` with `ζ` a primitive seventh root of unity and `F` of prime
characteristic `p ≠ 7`, either `[L : F] ≤ 3`, or `p` is odd, `[L : F] = 6` and `L = F k'` for a
finite subfield `k'` of `L`. -/
theorem cyclotomic_seven_cases {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : p ≠ 7) (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    FiniteDimensional F L ∧
      (Module.finrank F L ≤ 3 ∨
        (p ≠ 2 ∧ Module.finrank F L = 6 ∧
          ∃ k' : Subfield L, Finite k' ∧ IntermediateField.adjoin F (k' : Set L) = ⊤)) := by
  refine ⟨CyclotomicSeven.finiteDimensional hζ hL, ?_⟩
  by_cases h3 : Module.finrank F L ≤ 3
  · exact Or.inl h3
  right
  have h6 : Module.finrank F L = 6 := by
    have hdvd := CyclotomicSeven.finrank_dvd_six hζ hL
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    obtain ⟨n, hn⟩ : ∃ n, Module.finrank F L = n := ⟨_, rfl⟩
    rw [hn] at hdvd hle h3 ⊢
    interval_cases n <;> first | rfl | omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h3 (CyclotomicSeven.finrank_le_three_of_charTwo hζ hL)
  exact ⟨hp2, h6, CyclotomicSeven.exists_finite_subfield p hp hζ hL⟩

end AlbertCyclicSeven
