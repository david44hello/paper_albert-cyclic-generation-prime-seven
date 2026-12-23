-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Factors
public import AlbertCyclicSeven.Proofs.Orbit
public import AlbertCyclicSeven.Proofs.Planes

/-! Coupling the parameter change to the trace-zero operator, then iterating. -/

public section
namespace AlbertCyclicSeven

variable {F M L A : Type*} [Field F] [Field M] [Field L] [AddCommGroup A]
  [Algebra F M] [Algebra F L] [Algebra M L] [IsScalarTower F M L]
  {S : L → L → A} {i : L}

theorem ground_mem {x : M} (hx : x ∈ Set.range (algebraMap F M)) :
    algebraMap M L x ∈ (algebraMap F L).fieldRange := by
  obtain ⟨x, rfl⟩ := hx
  exact ⟨x, IsScalarTower.algebraMap_apply F M L x⟩

theorem outside_ground (hi : i ∉ Set.range (algebraMap M L)) :
    i ∉ (algebraMap F L).fieldRange := by
  rintro ⟨a, rfl⟩
  exact hi ⟨_, (IsScalarTower.algebraMap_apply F M L a).symm⟩

theorem outside_mul (hi : i ∉ Set.range (algebraMap M L)) {t : L}
    (ht : t ∈ (algebraMap F L).fieldRange) {b : M} (hb : b ≠ 0) :
    t ≠ i * algebraMap M L b := by
  obtain ⟨t, rfl⟩ := ht
  intro h
  apply hi
  refine ⟨algebraMap F M t / b, ?_⟩
  rw [map_div₀, ← IsScalarTower.algebraMap_apply, h,
    mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap M L).injective).mpr hb)]

namespace Relative
variable [FiniteDimensional F M] [IsGalois F M] {σ : M ≃ₐ[F] M}
  (s : Relative (algebraMap F L).fieldRange S)
  (hM : Module.finrank F M = 3) (hs : σ ≠ 1)
  (hi : i ∉ Set.range (algebraMap M L)) (hi2 : i ^ 2 ∈ (algebraMap F L).fieldRange)
  (h2 : (2 : M) ≠ 0)

include s hM hs hi hi2 h2

/-- A trace-zero orbit gives one change of parameter. -/
theorem traceStep {t : L} (ht : t ∈ (algebraMap F L).fieldRange)
    {u : M} (htr : u + σ u + σ (σ u) = 0) :
    S (t - i) (algebraMap M L (σ u / u)) =
      -S (t / 3 - i) (algebraMap M L (σ (σ u - σ (σ u)) / (σ u - σ (σ u)))) := by
  by_cases hu : u ∈ Set.range (algebraMap F M)
  · obtain ⟨u, rfl⟩ := hu
    rw [σ.commutes, σ.commutes, sub_self, map_zero, div_zero, map_zero, s.toIsSymbol.zero_right, neg_zero]
    exact s.right (ground_mem (F := F) (M := M) ⟨u / u, map_div₀ _ _ _⟩) _
  obtain ⟨h0, h1, h2', h01, h12, h20⟩ := cubicDistinct hM hs hu
  obtain ⟨hb, hm, hp, hm', hp', hr, hr'⟩ :=
    cubicParam_ratios h2 htr h0 h1 h2' h01 h12 h20
  have he := (cubicParam_symmetric htr h0 h1 h2').2.2
  let j := algebraMap M L
  have lift {x : M} (hx : x ≠ 0) : j x ≠ 0 := (map_ne_zero_iff _ j.injective).mpr hx
  have move (a : M) (h : cubicParam u (σ u) - a ≠ 0) :
      j (cubicParam u (σ u)) - j a ≠ 0 := by rw [← map_sub]; exact lift h
  have move' (a : M) (h : cubicParam u (σ u) + a ≠ 0) :
      j (cubicParam u (σ u)) + j a ≠ 0 := by rw [← map_add]; exact lift h
  have hh := s.factorRelation (outside_ground (F := F) hi) hi2 ht (outside_mul hi ht hb)
    (ground_mem (L := L) (cubicSum hM hs u)) (lift hb)
    (by simpa only [map_one] using move 1 hm) (by simpa only [map_one] using move' 1 hp)
    (by simpa only [map_ofNat] using move 3 hm') (by simpa only [map_ofNat] using move' 3 hp')
    (by simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat] using congrArg j he)
  have left := congrArg j hr
  have right := congrArg j hr'
  simp only [map_div₀, map_neg, map_sub, map_one, map_ofNat, map_add] at left right
  change S (t - i) (j (σ u / u)) = -S (t / 3 - i) (j (σ (σ u - σ (σ u)) / _))
  rw [left, right, s.skew _ (-_), s.neg, ← s.skew] at hh
  rw [map_sub σ, cubicThird hM, map_div₀, map_div₀, hh]
  have x := lift (sub_ne_zero.mpr h12)
  have y := lift (sub_ne_zero.mpr h20)
  rw [map_sub] at x y
  rw [map_sub, map_sub, s.toIsSymbol.div_right x y, s.toIsSymbol.div_right y x, neg_sub]

/-- The second iterate of the trace-zero operator is multiplication by -3.
When three vanishes both symbols at the new parameter are zero. -/
theorem traceTwice {t : L} (ht : t ∈ (algebraMap F L).fieldRange)
    {u : M} (htr : u + σ u + σ (σ u) = 0) :
    S (t - i) (algebraMap M L (σ u / u)) =
      S (t / 9 - i) (algebraMap M L (σ u / u)) := by
  let v := σ u - σ (σ u)
  have hv : v + σ v + σ (σ v) = 0 := by
    simp only [v, map_sub, cubicThird hM]
    ring
  have hj : σ v - σ (σ v) = -3 * u := by
    simp only [v, map_sub, cubicThird hM]
    linear_combination htr
  have ht' := (algebraMap F L).fieldRange.div_mem ht (ofNat_mem _ 3)
  have hh := s.traceStep hM hs hi hi2 h2 ht' hv
  rw [s.traceStep hM hs hi hi2 h2 ht htr, hh, neg_neg, hj, map_mul σ,
    map_neg σ, map_ofNat σ, ← div_mul_eq_div_div, show (3 : L) * 3 = 9 by ring]
  by_cases h3 : (3 : M) = 0
  · have h3' : (3 : L) = 0 := by simpa only [map_ofNat, map_zero] using congrArg (algebraMap M L) h3
    rw [show (9 : L) = 0 by rw [show (9 : L) = 3 * 3 by ring, h3', mul_zero],
      div_zero, zero_sub, s.neg, s.neg, s.drop hi2, s.drop hi2]
  rw [mul_div_mul_left _ _ (neg_ne_zero.mpr h3)]

end Relative
/-- Transfer vanishing from conjugate quotients of trace-zero elements to all
of the cubic field. The norm identity kills the remaining common value. -/
theorem traceTransfer [FiniteDimensional F M] [IsGalois F M] {σ : M ≃ₐ[F] M}
    (hM : Module.finrank F M = 3) (hs : σ ≠ 1)
    (h3 : ∀ a : A, a + a + a = 0 → a = 0)
    (D : M → A) (hbase : ∀ x ∈ Set.range (algebraMap F M), D x = 0)
    (hm : ∀ x y : M, x ≠ 0 → y ≠ 0 → D (x * y) = D x + D y)
    (htr : ∀ u : M, Algebra.trace F M u = 0 → D (σ u / u) = 0)
    (x : M) : D x = 0 := by
  have ns {u : M} (h : u ≠ 0) : σ u ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr h
  have step (u : M) (hu : u ≠ 0) (ht : Algebra.trace F M u = 0) : D (σ u) = D u := by
    calc
      _ = D ((σ u / u) * u) := by rw [div_mul_cancel₀ _ hu]
      _ = _ := by rw [hm _ _ (div_ne_zero (ns hu) hu) hu, htr u ht, zero_add]
  have inv (u : M) (hu : u ≠ 0) : D (σ u) = D u := by
    obtain ⟨y, hy, hty, htuy⟩ := commonKernel (K := F) (E := M)
      (by rw [hM]; decide) (Algebra.trace F M) u
    have he := step _ (mul_ne_zero hu hy) htuy
    rw [map_mul, hm _ _ (ns hu) (ns hy), hm _ _ hu hy, step y hy hty] at he
    exact add_right_cancel he
  by_cases hx : x = 0
  · exact hbase _ ⟨0, (map_zero _).trans hx.symm⟩
  have he := hbase _ (cubicProduct hM hs x)
  rw [hm _ _ (mul_ne_zero hx (ns hx)) (ns (ns hx)), hm _ _ hx (ns hx),
    inv _ (ns hx), inv _ hx] at he
  exact h3 _ he

/-- Dilation on all second entries. This formulation specializes to vanishing
in characteristic three, since division by nine then gives parameter zero. -/
theorem Relative.dilation [FiniteDimensional F M] [IsGalois F M] {σ : M ≃ₐ[F] M}
    (s : Relative (algebraMap F L).fieldRange S)
    (hM : Module.finrank F M = 3) (hs : σ ≠ 1)
    (hi : i ∉ Set.range (algebraMap M L)) (hi2 : i ^ 2 ∈ (algebraMap F L).fieldRange)
    (h2 : (2 : M) ≠ 0) (h3 : ∀ a : A, a + a + a = 0 → a = 0)
    {t : L} (ht : t ∈ (algebraMap F L).fieldRange) (x : M) :
    S (t - i) (algebraMap M L x) = S (t / 9 - i) (algebraMap M L x) := by
  apply sub_eq_zero.mp
  refine traceTransfer hM hs h3
    (fun y => S (t - i) (algebraMap M L y) - S (t / 9 - i) (algebraMap M L y)) ?_ ?_ ?_ x
  · intro y hy
    rw [s.right (ground_mem hy), s.right (ground_mem hy), sub_self]
  · intro y z hy hz
    have hy' := (map_ne_zero_iff _ (algebraMap M L).injective).mpr hy
    have hz' := (map_ne_zero_iff _ (algebraMap M L).injective).mpr hz
    rw [map_mul, s.toIsSymbol.mul_right hy' hz', s.toIsSymbol.mul_right hy' hz']
    abel
  · intro u hu
    exact sub_eq_zero.mpr (s.traceTwice hM hs hi hi2 h2 ht (cubicTrace hM hs hu))

end AlbertCyclicSeven
