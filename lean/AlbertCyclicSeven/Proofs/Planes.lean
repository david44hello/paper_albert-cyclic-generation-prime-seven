-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Two plane-intersection arguments, stated as existence of common denominators. -/

public section
namespace AlbertCyclicSeven

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

/-- A nonzero multiplier putting both entries in a linear hyperplane. -/
theorem commonKernel (h : 2 < Module.finrank K E) (T : E →ₗ[K] K) (x : E) :
    ∃ y : E, y ≠ 0 ∧ T y = 0 ∧ T (x * y) = 0 := by
  let f := T.prod (T.comp (LinearMap.mul K E x))
  have hlt : Module.finrank K (K × K) < Module.finrank K E := by
    simpa [Module.finrank_prod] using h
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  have he : (T y, T (x * y)) = (0, 0) := LinearMap.mem_ker.mp hy
  exact ⟨y, hy0, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

omit [FiniteDimensional K E] in
theorem affine_eq_zero {x : E} (hx : ∀ a : K, x ≠ algebraMap K E a) {a b : K}
    (hab : algebraMap K E a + algebraMap K E b * x = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb, map_zero, zero_mul, add_zero] at hab
    exact ⟨(map_eq_zero_iff _ (algebraMap K E).injective).mp hab, hb⟩
  refine False.elim (hx (-a / b) ?_)
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hb)]
  linear_combination hab

/-- In degree at most three, any element is a ratio of two linear
expressions in any chosen element outside the ground field. -/
theorem affineRatio (h : Module.finrank K E ≤ 3) {x : E}
    (hx : ∀ a : K, x ≠ algebraMap K E a) (y : E) :
    ∃ a b c d : K, algebraMap K E c + algebraMap K E d * x ≠ 0 ∧
      algebraMap K E a + algebraMap K E b * x =
        y * (algebraMap K E c + algebraMap K E d * x) := by
  have hn : ¬LinearIndependent K ![(1 : E), x, -y, -(x * y)] := by
    intro hh
    have h4 := hh.fintype_card_le_finrank
    rw [Fintype.card_fin] at h4
    omega
  obtain ⟨g, he, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  rw [Fin.sum_univ_four] at he
  change g 0 • (1 : E) + g 1 • x + g 2 • (-y) + g 3 • (-(x * y)) = 0 at he
  simp only [Algebra.smul_def] at he
  have he' : algebraMap K E (g 0) + algebraMap K E (g 1) * x =
      y * (algebraMap K E (g 2) + algebraMap K E (g 3) * x) := by
    linear_combination he
  refine ⟨g 0, g 1, g 2, g 3, ?_, he'⟩
  intro hz
  rw [hz, mul_zero] at he'
  obtain ⟨h0, h1⟩ := affine_eq_zero hx he'
  obtain ⟨h2, h3⟩ := affine_eq_zero hx hz
  apply hj
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end AlbertCyclicSeven
