-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Cubic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-! Cubic orbits and the trace-zero relation. -/

public section
namespace AlbertCyclicSeven

variable {F M : Type*} [Field F] [Field M] [Algebra F M]
  [FiniteDimensional F M] [IsGalois F M] {σ : M ≃ₐ[F] M}
  (hM : Module.finrank F M = 3) (hs : σ ≠ 1)

include hM in
theorem cubicThird (σ : M ≃ₐ[F] M) (u : M) : σ (σ (σ u)) = u := by
  have h : σ ^ 3 = 1 := by rw [← hM, ← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
  rw [show 3 = 2 + 1 from rfl, pow_succ, sq] at h
  exact DFunLike.congr_fun h u

include hM hs

theorem cubicAut [DecidableEq (M ≃ₐ[F] M)] :
    ({1, σ, σ * σ} : Finset (M ≃ₐ[F] M)) = Finset.univ ∧
    (1 : M ≃ₐ[F] M) ∉ ({σ, σ * σ} : Finset (M ≃ₐ[F] M)) ∧
    σ ∉ ({σ * σ} : Finset (M ≃ₐ[F] M)) := by
  have h1 : (1 : M ≃ₐ[F] M) ≠ σ * σ := by
    intro he
    apply hs
    ext u
    have h := cubicThird hM σ u
    rw [← AlgEquiv.mul_apply, ← he, AlgEquiv.one_apply] at h
    exact h
  have h2 : σ ≠ σ * σ := fun h => hs (mul_left_cancel (h.symm.trans (mul_one σ).symm))
  have ha : (1 : M ≃ₐ[F] M) ∉ ({σ, σ * σ} : Finset (M ≃ₐ[F] M)) := by simp [hs.symm, h1]
  have hb : σ ∉ ({σ * σ} : Finset (M ≃ₐ[F] M)) := by simp [h2]
  refine ⟨Finset.eq_univ_of_card _ ?_, ha, hb⟩
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_singleton,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hM]

theorem cubicFixed {u : M} (hu : σ u = u) : u ∈ Set.range (algebraMap F M) := by
  classical
  apply (IsGalois.mem_range_algebraMap_iff_fixed u).mpr
  intro g
  have hg := Finset.mem_univ g
  rw [← (cubicAut hM hs).1, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · rfl
  · exact hu
  · rw [AlgEquiv.mul_apply, hu, hu]

theorem cubicTrace {u : M} (hu : Algebra.trace F M u = 0) :
    u + σ u + σ (σ u) = 0 := by
  classical
  obtain ⟨ha, hb, hc⟩ := cubicAut hM hs
  have he := congrArg (algebraMap F M) hu
  rw [trace_eq_sum_automorphisms, ← ha, Finset.sum_insert hb,
    Finset.sum_insert hc, Finset.sum_singleton, AlgEquiv.one_apply, AlgEquiv.mul_apply,
    map_zero, ← add_assoc] at he
  exact he

theorem cubicDistinct {u : M} (hu : u ∉ Set.range (algebraMap F M)) :
    u ≠ 0 ∧ σ u ≠ 0 ∧ σ (σ u) ≠ 0 ∧ u ≠ σ u ∧ σ u ≠ σ (σ u) ∧ σ (σ u) ≠ u := by
  have h0 : u ≠ 0 := fun h => hu ⟨0, (map_zero _).trans h.symm⟩
  have h1 : u ≠ σ u := fun h => hu (cubicFixed hM hs h.symm)
  have h2 := σ.injective.ne h1
  exact ⟨h0, (map_ne_zero_iff σ σ.injective).mpr h0,
    (map_ne_zero_iff σ σ.injective).mpr ((map_ne_zero_iff σ σ.injective).mpr h0),
    h1, h2, by simpa only [cubicThird hM] using σ.injective.ne h2⟩

theorem cubicProduct (u : M) :
    u * σ u * σ (σ u) ∈ Set.range (algebraMap F M) := by
  apply cubicFixed hM hs
  rw [map_mul, map_mul, cubicThird hM]
  ring

theorem cubicSum (u : M) :
    cubicParam u (σ u) + cubicParam (σ u) (σ (σ u)) + cubicParam (σ (σ u)) u ∈
      Set.range (algebraMap F M) := by
  apply cubicFixed hM hs
  simp only [cubicParam, map_add, map_div₀, map_sub, cubicThird hM]
  ring

end AlbertCyclicSeven
