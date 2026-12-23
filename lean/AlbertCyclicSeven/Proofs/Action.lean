-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Iteration
public import AlbertCyclicSeven.Proofs.Quadratic
public import AlbertCyclicSeven.Proofs.LemmaThree
public import Mathlib.Algebra.CharP.Basic

/-! The finite-parameter identities for the action on the projective line. -/

public section
namespace AlbertCyclicSeven.Relative

variable {F L A : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup A]
  {S : L → L → A} (s : Relative (algebraMap F L).fieldRange S)
  (q : SexticSetting F L)

include s

theorem odd (m : L) (t : F) :
    S (algebraMap F L (-t) - q.i) m = -S (algebraMap F L t - q.i) m := by
  rw [map_neg, sub_eq_add_neg, ← neg_add_rev, add_comm q.i, s.neg]
  exact s.sign q.outside ⟨q.d, q.i_sq.symm⟩ ⟨t, rfl⟩ m

theorem atZero (m : L) : S (algebraMap F L 0 - q.i) m = 0 := by
  rw [map_zero, zero_sub, s.neg]
  exact s.drop ⟨q.d, q.i_sq.symm⟩ m

theorem torus (m : L) (a t : F) (ht : t + a ≠ 0) :
    S (algebraMap F L ((a * t + q.d) / (t + a)) - q.i) m =
      S (algebraMap F L t - q.i) m + S (algebraMap F L a - q.i) m := by
  let j := algebraMap F L
  have h (b : F) : j b - q.i ≠ 0 := sub_ne_zero.mpr (fun e => q.outside ⟨b, e⟩)
  have hh : j (t + a) ≠ 0 := (map_ne_zero_iff j j.injective).mpr ht
  have he : (j t - q.i) * (j a - q.i) = j (t + a) * (j ((a * t + q.d) / (t + a)) - q.i) := by
    rw [map_div₀, mul_sub (j (t + a)), mul_div_cancel₀ _ hh, map_add, map_mul, map_add]
    change (j t - q.i) * (j a - q.i) = j a * j t + algebraMap F L q.d - (j t + j a) * q.i
    rw [← q.i_sq]
    ring
  rw [← s.mul (h t) (h a), he, s.mul hh (h _), s.base ⟨t + a, rfl⟩, zero_add]

theorem scale (h2 : (2 : F) ≠ 0) (h3 : ∀ a : A, a + a + a = 0 → a = 0)
    (m : q.M) (t : F) :
    S (algebraMap F L t - q.i) (m : L) = S (algebraMap F L (t / 9) - q.i) (m : L) := by
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F q.M by
    rw [q.finrank_M]; decide)
  have := cubicGalois q.finrank_M q.σ_ne
  have hi : q.i ∉ Set.range (algebraMap q.M L) := by
    rintro ⟨x, hx⟩
    exact q.i_not_mem (hx ▸ show algebraMap q.M L x ∈ q.M from x.property)
  have hm : (2 : q.M) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ (algebraMap F q.M).injective).mpr h2
  rw [map_div₀, map_ofNat]
  exact s.dilation q.finrank_M q.σ_ne hi ⟨q.d, q.i_sq.symm⟩ hm h3 ⟨t, rfl⟩ m

end AlbertCyclicSeven.Relative
