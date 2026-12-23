-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

/-!
# Section 5: from dilation to negation

`h t` stands for `H(t, m)` at the finite points `t ∈ F`; its value at `∞` is zero, so the
cases `t = ∞` and `t = -s` of (13) hold automatically and are not hypotheses here.

Proof route (characteristic `p ≥ 7`; `p = 5` is immediate since `9 = -1`):
* for `x ∈ k` the affine map `A_x t = m(x) t + b(x)` with `m(x) = (x² - 81 d)/(x² - d)` is the
  composite `D ∘ T_{-x/9} ∘ D⁻¹ ∘ T_x`, so `h ∘ A_x = h` (`affine_invariant`);
* the slopes `m(x)` are nonzero and each slope is taken by at most two `x` (namely `±x`), so by
  counting two slopes are negatives of each other (`exists_eq_neg_of_fibres`);
* composing one affine map with the inverse of the other gives `h (r - s) = h s`, hence `h (s - r) = -h s`
  (`shift_neg_of_affine`), and iterating `p` times (`p` odd, `p r = 0`) gives `h = -h`, so
  `h = 0` (`eq_zero_of_shift_neg`).
-/

public section

namespace AlbertCyclicSeven

namespace Section5Aux

/-- A nonzero natural number below the characteristic is nonzero in the field. -/
theorem natCast_ne_zero_of_lt {F : Type*} [Field F] (p : ℕ) [CharP F p] (n : ℕ) (hn : 0 < n)
    (hnp : n < p) : (n : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F p]
  intro hdvd
  have := Nat.le_of_dvd hn hdvd
  omega

/-- Pigeonhole: a nowhere-zero function on a finite field whose fibres lie in `{x, -x}` takes
two values that are negatives of each other. -/
theorem exists_eq_neg_of_fibres {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m : K → K) (hm0 : ∀ x, m x ≠ 0) (hfib : ∀ x y, m x = m y → y = x ∨ y = -x) :
    ∃ x y, m x = -m y := by
  by_contra hcon
  push Not at hcon
  set S := (Finset.univ : Finset K).image m with hSdef
  have hfibre : ∀ b ∈ S, (Finset.univ.filter fun a => m a = b).card ≤ 2 := by
    intro b hb
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.mp hb
    calc (Finset.univ.filter fun a => m a = m x0).card ≤ ({x0, -x0} : Finset K).card := by
          apply Finset.card_le_card
          intro a ha
          rw [Finset.mem_filter] at ha
          rcases hfib x0 a ha.2.symm with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard1 : Fintype.card K ≤ 2 * S.card := by
    have := Finset.card_le_mul_card_image (Finset.univ : Finset K) 2 hfibre
    simpa using this
  have hdisj : Disjoint S (S.image fun x => -x) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp ha'
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
    exact hcon x y hb'.symm
  have hneg_card : (S.image fun x => -x).card = S.card :=
    Finset.card_image_of_injective _ neg_injective
  have hsub : S ∪ S.image (fun x => -x) ⊆ Finset.univ.erase 0 := by
    intro a ha
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      exact hm0 x
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
      exact neg_ne_zero.mpr (hm0 y)
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hneg_card,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard2
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  omega

/-- If `h (s - r) = -h s` for all `s`, then `h = 0` in odd characteristic `p` when the target
has no `2`-torsion: shifting `p` times returns to `s` and multiplies by `(-1)^p = -1`. -/
theorem eq_zero_of_shift_neg {F : Type*} [Field F] (p : ℕ) [CharP F p] (hpodd : Odd p)
    {A : Type*} [AddCommGroup A] (h2 : ∀ x : A, 2 • x = 0 → x = 0)
    (h : F → A) (r : F) (hr : ∀ s, h (s - r) = -h s) : ∀ t, h t = 0 := by
  have heven : ∀ n : ℕ, ∀ s, h (s - ((2 * n : ℕ) : F) * r) = h s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have e : s - ((2 * (n + 1) : ℕ) : F) * r = (s - ((2 * n : ℕ) : F) * r) - r - r := by
        push_cast; ring
      rw [e, hr, hr, neg_neg, ih]
  intro t
  obtain ⟨n, hn⟩ := hpodd
  have hp0 : ((p : ℕ) : F) = 0 := CharP.cast_eq_zero F p
  have hsum : ((2 * n : ℕ) : F) + 1 = 0 := by
    rw [← hp0, hn]
    push_cast
    ring
  have e : t = (t - ((2 * n : ℕ) : F) * r) - r := by linear_combination r * hsum
  have key : h t = -h t := by
    have := hr (t - ((2 * n : ℕ) : F) * r)
    rwa [heven, ← e] at this
  apply h2
  calc 2 • h t = h t + h t := two_smul ℕ _
    _ = h t + -h t := by rw [← key]
    _ = 0 := add_neg_cancel _

/-- Two affine maps of slopes `μ` and `-μ` preserving `h` give `h (s - r) = -h s`. -/
theorem shift_neg_of_affine {F : Type*} [Field F] {A : Type*} [AddCommGroup A] (h : F → A)
    (hneg : ∀ t, h (-t) = -h t) (μ bx bY : F) (hμ : μ ≠ 0)
    (ex : ∀ t, h (μ * t + bx) = h t) (ey : ∀ t, h (-μ * t + bY) = h t) :
    ∀ s, h (s - (bx + bY)) = -h s := by
  intro s
  have e1 := ex ((s - bx) / μ)
  have e2 := ey ((s - bx) / μ)
  rw [show μ * ((s - bx) / μ) + bx = s by field_simp; ring] at e1
  rw [show -μ * ((s - bx) / μ) + bY = -(s - (bx + bY)) by field_simp; ring, hneg, ← e1] at e2
  rw [← e2, neg_neg]

/-- The affine map `A_x t = ((x² - 81 d) t - 80 x d) / (x² - d)` equals
`D ∘ T_{-x/9} ∘ D⁻¹ ∘ T_x` (away from `t = -x`, which it fixes), so it preserves `h`. -/
theorem affine_invariant {F : Type*} [Field F] (k : Subfield F) (d : F)
    (hd : ∀ x ∈ k, x * x ≠ d) {A : Type*} [AddCommGroup A] (h : F → A)
    (hneg : ∀ t, h (-t) = -h t) (hdil : ∀ t, h (9 * t) = h t)
    (htor : ∀ s ∈ k, ∀ t : F, t + s ≠ 0 → h ((s * t + d) / (t + s)) = h t + h s)
    (h9 : (9 : F) ≠ 0) (x : F) (hx : x ∈ k) (t : F) :
    h ((x ^ 2 - 81 * d) / (x ^ 2 - d) * t + -(80 * x * d) / (x ^ 2 - d)) = h t := by
  have hxd : x ^ 2 - d ≠ 0 := by
    intro h0
    exact hd x hx (by linear_combination h0)
  by_cases ht : t + x = 0
  · have htx : t = -x := by linear_combination ht
    subst htx
    congr 1
    field_simp
    ring
  · set u := (x * t + d) / (t + x) with hu
    have e1 : h u = h t + h x := htor x hx t ht
    have hmem : -x / 9 ∈ k := k.div_mem (k.neg_mem hx) (ofNat_mem k 9)
    have hux : u - x = (d - x ^ 2) / (t + x) := by
      rw [hu]
      field_simp
      ring
    have hne : u / 9 + -x / 9 ≠ 0 := by
      rw [show u / 9 + -x / 9 = (u - x) / 9 by ring, hux]
      refine div_ne_zero (div_ne_zero ?_ ht) h9
      intro h0
      exact hxd (by linear_combination -h0)
    have e2 := htor (-x / 9) hmem (u / 9) hne
    have e3 : h (u / 9) = h u := by
      have := hdil (u / 9)
      rw [mul_div_cancel₀ _ h9] at this
      exact this.symm
    have e4 : h (x / 9) = h x := by
      have := hdil (x / 9)
      rw [mul_div_cancel₀ _ h9] at this
      exact this.symm
    have e5 := hdil ((-x / 9 * (u / 9) + d) / (u / 9 + -x / 9))
    have key : (x ^ 2 - 81 * d) / (x ^ 2 - d) * t + -(80 * x * d) / (x ^ 2 - d)
        = 9 * ((-x / 9 * (u / 9) + d) / (u / 9 + -x / 9)) := by
      rw [mul_div_assoc', eq_div_iff hne, hu]
      field_simp
      ring
    rw [key, e5, e2, e3, e1, neg_div, hneg, e4]
    abel

end Section5Aux

/-- Section 5 and the proof of Theorem B: a function on `F` that is odd, invariant under
`t ↦ 9 t`, and satisfies `h (T_s t) = h t + h s` for `s ∈ k` vanishes, when `F` has
characteristic at least five, `k` is a finite subfield, `d ∈ k` is a nonsquare in `k`, and the
target has no `2`-torsion. -/
theorem sec5_h_vanishes {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 5 ≤ p)
    (k : Subfield F) [Finite k] (d : F) (hdk : d ∈ k) (hd : ∀ x ∈ k, x * x ≠ d)
    {A : Type*} [AddCommGroup A] (h2 : ∀ x : A, 2 • x = 0 → x = 0)
    (h : F → A) (hneg : ∀ t, h (-t) = -h t) (hdil : ∀ t, h (9 * t) = h t)
    (htor : ∀ s ∈ k, ∀ t : F, t + s ≠ 0 → h ((s * t + d) / (t + s)) = h t + h s) :
    ∀ t, h t = 0 := by
  classical
  have hpp : p.Prime := Fact.out
  have hpodd : Odd p := hpp.odd_of_ne_two (by omega)
  by_cases hp5 : p = 5
  · -- `9 = -1` in characteristic five.
    have h10 : ((10 : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p 10).mpr (by rw [hp5]; norm_num)
    have h9 : (9 : F) = -1 := by
      push_cast at h10
      linear_combination h10
    intro t
    apply h2
    have key : h t = -h t := by
      have := hdil t
      rw [h9, neg_one_mul, hneg] at this
      exact this.symm
    calc 2 • h t = h t + h t := two_smul ℕ _
      _ = h t + -h t := by rw [← key]
      _ = 0 := add_neg_cancel _
  · -- characteristic at least seven
    have h2F : (2 : F) ≠ 0 := by
      exact_mod_cast Section5Aux.natCast_ne_zero_of_lt p 2 (by norm_num) (by omega)
    have h3F : (3 : F) ≠ 0 := by
      exact_mod_cast Section5Aux.natCast_ne_zero_of_lt p 3 (by norm_num) (by omega)
    have h5F : (5 : F) ≠ 0 := by
      exact_mod_cast Section5Aux.natCast_ne_zero_of_lt p 5 (by norm_num) (by omega)
    have h9 : (9 : F) ≠ 0 := by
      rw [show (9 : F) = 3 ^ 2 by norm_num]
      exact pow_ne_zero _ h3F
    have h80 : (80 : F) ≠ 0 := by
      rw [show (80 : F) = 2 ^ 4 * 5 by norm_num]
      exact mul_ne_zero (pow_ne_zero _ h2F) h5F
    have hd0 : d ≠ 0 := by
      intro h0
      exact hd 0 k.zero_mem (by rw [h0, mul_zero])
    -- the slope function, as a self-map of `k`
    let mF : F → F := fun x => (x ^ 2 - 81 * d) / (x ^ 2 - d)
    have hxd : ∀ x ∈ k, x ^ 2 - d ≠ 0 := by
      intro x hx h0
      exact hd x hx (by linear_combination h0)
    have hmem : ∀ x ∈ k, mF x ∈ k := by
      intro x hx
      exact k.div_mem (k.sub_mem (k.pow_mem hx 2) (k.mul_mem (ofNat_mem k 81) hdk))
        (k.sub_mem (k.pow_mem hx 2) hdk)
    have hm0F : ∀ x ∈ k, mF x ≠ 0 := by
      intro x hx h0
      have hnum : x ^ 2 - 81 * d = 0 := by
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact h0
        · exact absurd h0 (hxd x hx)
      have hx9 : x / 9 ∈ k := k.div_mem hx (ofNat_mem k 9)
      apply hd (x / 9) hx9
      field_simp
      linear_combination hnum
    have hfibF : ∀ x ∈ k, ∀ y ∈ k, mF x = mF y → y = x ∨ y = -x := by
      intro x hx y hy hxy
      have hxy' := (div_eq_div_iff (hxd x hx) (hxd y hy)).mp hxy
      have hprod : (80 * d) * (x ^ 2 - y ^ 2) = 0 := by linear_combination hxy'
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact absurd h0 (mul_ne_zero h80 hd0)
      · exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination -h0)
    have : Fintype k := Fintype.ofFinite k
    let m : k → k := fun x => ⟨mF x, hmem x x.2⟩
    have hm0 : ∀ x : k, m x ≠ 0 := by
      intro x h0
      exact hm0F x x.2 (congrArg Subtype.val h0)
    have hfib : ∀ x y : k, m x = m y → y = x ∨ y = -x := by
      intro x y hxy
      rcases hfibF x x.2 y y.2 (congrArg Subtype.val hxy) with h0 | h0
      · exact Or.inl (Subtype.ext h0)
      · exact Or.inr (Subtype.ext h0)
    obtain ⟨x, y, hxy⟩ := Section5Aux.exists_eq_neg_of_fibres m hm0 hfib
    have hxyF : mF x = -mF y := by
      have := congrArg Subtype.val hxy
      rw [Subfield.coe_neg] at this
      exact this
    have hyx : mF y = -mF x := by rw [hxyF, neg_neg]
    have ex : ∀ t, h (mF x * t + -(80 * x * d) / (x ^ 2 - d)) = h t :=
      fun t => Section5Aux.affine_invariant k d hd h hneg hdil htor h9 x x.2 t
    have ey : ∀ t, h (-mF x * t + -(80 * y * d) / (y ^ 2 - d)) = h t := by
      intro t
      rw [← hyx]
      exact Section5Aux.affine_invariant k d hd h hneg hdil htor h9 y y.2 t
    exact Section5Aux.eq_zero_of_shift_neg p hpodd h2 h _
      (Section5Aux.shift_neg_of_affine h hneg (mF x) _ _ (hm0F x x.2) ex ey)

end AlbertCyclicSeven
