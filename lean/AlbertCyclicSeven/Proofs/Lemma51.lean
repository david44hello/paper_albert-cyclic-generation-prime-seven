-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.Mobius
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Lemma 5.1: the torus, the dilation by `9` and the scalars generate `GL₂(k)`

Route (finite field `k`, characteristic at least seven, `d` a nonsquare):
* `D T_{-x/9} D⁻¹ T_x` is a scalar times the affine matrix `[[m x, b x], [0, 1]]` with
  `m x = (x² - 81 d)/(x² - d)` and `b x = -80 x d/(x² - d)` (`aff_slope_mem`);
* the slopes `m x` are nonzero and each is taken at most twice, so by counting every nonzero
  `μ` is a ratio `m x / m y` (`exists_eq_mul_of_fibres`), giving affine matrices of every slope;
* `A_1 A_{-1}⁻¹` is a nonzero translation; conjugating it gives all translations, hence the
  whole affine group;
* one Bruhat step with `T_0 = [[0, d], [1, 0]]` and a scalar reaches every invertible matrix.
-/

public section

namespace AlbertCyclicSeven

namespace Lemma51Aux

variable {k : Type*} [Field k]

/-- Pigeonhole: a nowhere-zero function on a finite field whose fibres lie in `{x, -x}` reaches
every nonzero ratio: for `μ ≠ 0` there are `x, y` with `m x = μ * m y`. -/
theorem exists_eq_mul_of_fibres {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (m : K → K) (hm0 : ∀ x, m x ≠ 0) (hfib : ∀ x y, m x = m y → y = x ∨ y = -x)
    (μ : K) (hμ : μ ≠ 0) : ∃ x y, m x = μ * m y := by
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
  have hdisj : Disjoint S (S.image fun x => μ * x) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp ha'
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
    exact hcon x y hb'.symm
  have hmul_card : (S.image fun x => μ * x).card = S.card :=
    Finset.card_image_of_injective _ (mul_right_injective₀ hμ)
  have hsub : S ∪ S.image (fun x => μ * x) ⊆ Finset.univ.erase 0 := by
    intro a ha
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      exact hm0 x
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hb
      exact mul_ne_zero hμ (hm0 y)
  have hcard2 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hmul_card,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard2
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  omega

/-- Entrywise equality of explicit `2 × 2` matrices. -/
theorem mat_eq {R : Type*} {a b c e a' b' c' e' : R} (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : e = e') : !![a, b; c, e] = !![a', b'; c', e'] := by
  rw [h1, h2, h3, h4]

/-- A scalar matrix of size two, written out. -/
theorem scalar_fin_two (a : k) : Matrix.scalar (Fin 2) a = !![a, 0; 0, a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Product of two affine matrices. -/
theorem aff_mul (μ β μ' β' : k) :
    !![μ, β; 0, 1] * !![μ', β'; 0, 1] = !![μ * μ', μ * β' + β; (0 : k), 1] := by
  rw [Matrix.mul_fin_two]
  exact mat_eq (by ring) (by ring) (by ring) (by ring)

/-- The inverse of an affine matrix. -/
theorem aff_mul_inv (μ β : k) (hμ : μ ≠ 0) :
    !![μ, β; 0, 1] * !![μ⁻¹, -β / μ; 0, 1] = 1 := by
  rw [aff_mul, Matrix.one_fin_two]
  exact mat_eq (by field_simp) (by field_simp; ring) rfl rfl

/-- A matrix "lies in" the subgroup `H` of `GL₂` when some element of `H` has it as its
underlying matrix. -/
def InSub (H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k))
    (M : Matrix (Fin 2) (Fin 2) k) : Prop :=
  ∃ g ∈ H, (g : Matrix (Fin 2) (Fin 2) k) = M

variable {H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) k)}

theorem InSub.mul {M N : Matrix (Fin 2) (Fin 2) k} (hM : InSub H M) (hN : InSub H N) :
    InSub H (M * N) := by
  obtain ⟨g, hg, rfl⟩ := hM
  obtain ⟨g', hg', rfl⟩ := hN
  exact ⟨g * g', H.mul_mem hg hg', Units.val_mul _ _⟩

theorem InSub.one : InSub H 1 := ⟨1, H.one_mem, Units.val_one⟩

theorem InSub.inv {M N : Matrix (Fin 2) (Fin 2) k} (hM : InSub H M) (hMN : M * N = 1) :
    InSub H N := by
  obtain ⟨g, hg, rfl⟩ := hM
  refine ⟨g⁻¹, H.inv_mem hg, ?_⟩
  calc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
      = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) * ((g : Matrix (Fin 2) (Fin 2) k) * N) := by
        rw [hMN, mul_one]
    _ = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k) * (g : Matrix (Fin 2) (Fin 2) k)) * N :=
        (mul_assoc _ _ _).symm
    _ = N := by rw [Units.inv_mul, one_mul]

theorem InSub.congr {M N : Matrix (Fin 2) (Fin 2) k} (hM : InSub H M) (hMN : M = N) :
    InSub H N := hMN ▸ hM

theorem InSub.mem {g : Matrix.GeneralLinearGroup (Fin 2) k}
    (hg : InSub H (g : Matrix (Fin 2) (Fin 2) k)) : g ∈ H := by
  obtain ⟨g', hg', he⟩ := hg
  rwa [Units.ext he] at hg'

/-- Affine inverse inside `H`. -/
theorem InSub.aff_inv {μ β : k} (hμ : μ ≠ 0) (h : InSub H !![μ, β; 0, 1]) :
    InSub H !![μ⁻¹, -β / μ; 0, 1] :=
  h.inv (aff_mul_inv μ β hμ)

/-- The slope `m x = (x² - 81 d)/(x² - d)` of `A_x`. -/
def slope (d x : k) : k := (x ^ 2 - 81 * d) / (x ^ 2 - d)

/-- The intercept `b x = -80 x d/(x² - d)` of `A_x`. -/
def icpt (d x : k) : k := -(80 * x * d) / (x ^ 2 - d)

/-- `D T_{-x/9} D⁻¹ T_x` is the scalar `-(x² - d)/9` times `[[m x, b x], [0, 1]]`. -/
theorem aff_slope_eq (d x : k) (h9 : (9 : k) ≠ 0) (hxd : x ^ 2 - d ≠ 0) :
    Matrix.scalar (Fin 2) (9 / (d - x ^ 2)) *
        (dilationMatrix 9 * torusMatrix d (-x / 9) * !![1 / 9, 0; 0, 1] * torusMatrix d x) =
      !![slope d x, icpt d x; 0, 1] := by
  have hdx : d - x ^ 2 ≠ 0 := fun h0 => hxd (by linear_combination -h0)
  simp only [scalar_fin_two, dilationMatrix, torusMatrix, Matrix.mul_fin_two, slope, icpt]
  exact mat_eq (by field_simp; ring) (by field_simp; ring) (by ring) (by field_simp; ring)

/-- Under the generator hypotheses, `[[m x, b x], [0, 1]]` lies in `H`. -/
theorem aff_slope_mem (d : k) (h9 : (9 : k) ≠ 0) (hsq : ∀ x : k, x ^ 2 - d ≠ 0)
    (hT : ∀ s, InSub H (torusMatrix d s)) (hD : InSub H (dilationMatrix 9))
    (hS : ∀ a : k, a ≠ 0 → InSub H (Matrix.scalar (Fin 2) a)) (x : k) :
    InSub H !![slope d x, icpt d x; 0, 1] := by
  have hDinv : InSub H !![(1 : k) / 9, 0; 0, 1] := by
    refine hD.inv ?_
    rw [dilationMatrix, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact mat_eq (by field_simp; ring) (by ring) (by ring) (by ring)
  have hdx : d - x ^ 2 ≠ 0 := fun h0 => hsq x (by linear_combination -h0)
  refine InSub.congr ?_ (aff_slope_eq d x h9 (hsq x))
  exact (hS _ (div_ne_zero h9 hdx)).mul (((hD.mul (hT _)).mul hDinv).mul (hT x))

/-- Conjugating a translation by an affine matrix of slope `μ` scales it by `μ`. -/
theorem InSub.conj_transl {μ β τ : k} (hμ : μ ≠ 0) (hA : InSub H !![μ, β; 0, 1])
    (hτ : InSub H !![1, τ; 0, 1]) : InSub H !![1, μ * τ; 0, 1] := by
  refine InSub.congr ((hA.mul hτ).mul (hA.aff_inv hμ)) ?_
  rw [aff_mul, aff_mul]
  exact mat_eq (by field_simp) (by field_simp; ring) (by ring) (by ring)

/-- Generation of `GL₂(k)`, phrased for an arbitrary subgroup containing the generators. -/
theorem all_mem [Finite k] (d : k) (h2 : (2 : k) ≠ 0) (h9 : (9 : k) ≠ 0) (h80 : (80 : k) ≠ 0)
    (hd : ∀ x : k, x * x ≠ d) (hT : ∀ s, InSub H (torusMatrix d s))
    (hD : InSub H (dilationMatrix 9)) (hS : ∀ a : k, a ≠ 0 → InSub H (Matrix.scalar (Fin 2) a))
    (g : Matrix.GeneralLinearGroup (Fin 2) k) : g ∈ H := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have hd0 : d ≠ 0 := fun h0 => hd 0 (by rw [h0, mul_zero])
  have hsq : ∀ x : k, x ^ 2 - d ≠ 0 := fun x h0 => hd x (by linear_combination h0)
  have hsq81 : ∀ x : k, x ^ 2 - 81 * d ≠ 0 := by
    intro x h0
    apply hd (x / 9)
    field_simp
    linear_combination h0
  have hm0 : ∀ x : k, slope d x ≠ 0 := fun x => div_ne_zero (hsq81 x) (hsq x)
  have hfib : ∀ x y : k, slope d x = slope d y → y = x ∨ y = -x := by
    intro x y hxy
    have hxy' := (div_eq_div_iff (hsq x) (hsq y)).mp hxy
    have hprod : (80 * d) * (x ^ 2 - y ^ 2) = 0 := by linear_combination hxy'
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact absurd h0 (mul_ne_zero h80 hd0)
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination -h0)
  have hA := aff_slope_mem d h9 hsq hT hD hS
  -- every nonzero slope occurs
  have hslope : ∀ μ : k, μ ≠ 0 → ∃ β, InSub H !![μ, β; 0, 1] := by
    intro μ hμ
    obtain ⟨x, y, hxy⟩ := exists_eq_mul_of_fibres (slope d) hm0 hfib μ hμ
    refine ⟨slope d x * (-icpt d y / slope d y) + icpt d x,
      InSub.congr ((hA x).mul ((hA y).aff_inv (hm0 y))) ?_⟩
    rw [aff_mul, hxy]
    exact mat_eq (by field_simp [hm0 y]) rfl (by ring) (by ring)
  -- a nonzero translation
  have hτ0 : InSub H !![1, 2 * icpt d 1; 0, 1] := by
    refine InSub.congr ((hA 1).mul ((hA (-1)).aff_inv (hm0 (-1)))) ?_
    rw [aff_mul]
    have e1 : slope d (-1) = slope d 1 := by simp [slope]
    have e2 : icpt d (-1) = -icpt d 1 := by simp only [icpt]; ring
    rw [e1, e2]
    exact mat_eq (by field_simp [hm0 1]) (by field_simp [hm0 1]; ring) (by ring) (by ring)
  have hτne : 2 * icpt d 1 ≠ 0 := by
    refine mul_ne_zero h2 (div_ne_zero ?_ (hsq 1))
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h80 one_ne_zero) hd0)
  -- all translations
  have htransl : ∀ β : k, InSub H !![1, β; 0, 1] := by
    intro β
    by_cases hβ : β = 0
    · refine InSub.congr InSub.one ?_
      rw [Matrix.one_fin_two, hβ]
    · have hμ : β / (2 * icpt d 1) ≠ 0 := div_ne_zero hβ hτne
      obtain ⟨β', hβ'⟩ := hslope _ hμ
      refine InSub.congr (InSub.conj_transl hμ hβ' hτ0) ?_
      exact mat_eq rfl (div_mul_cancel₀ _ hτne) rfl rfl
  -- all affine matrices
  have haff : ∀ μ β : k, μ ≠ 0 → InSub H !![μ, β; 0, 1] := by
    intro μ β hμ
    obtain ⟨β', hβ'⟩ := hslope μ hμ
    refine InSub.congr ((htransl (β - β')).mul hβ') ?_
    rw [aff_mul]
    exact mat_eq (by ring) (by ring) (by ring) (by ring)
  -- one Bruhat step
  apply InSub.mem
  set M := (g : Matrix (Fin 2) (Fin 2) k) with hMdef
  have hdet : M.det ≠ 0 := by
    rw [hMdef]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit |>.ne_zero
  rw [Matrix.eta_fin_two M] at hdet ⊢
  rw [Matrix.det_fin_two_of] at hdet
  by_cases hc : M 1 0 = 0
  · have he : M 1 1 ≠ 0 := by
      intro h0
      apply hdet
      rw [hc, h0]
      ring
    refine InSub.congr ((hS _ he).mul (haff (M 0 0 / M 1 1) (M 0 1 / M 1 1) ?_)) ?_
    · refine div_ne_zero ?_ he
      intro h0
      apply hdet
      rw [hc, h0]
      ring
    · rw [scalar_fin_two, Matrix.mul_fin_two, hc]
      exact mat_eq (by field_simp; ring) (by field_simp; ring) (by ring) (by ring)
  · have hα : (M 0 1 * M 1 0 - M 0 0 * M 1 1) / (M 1 0 ^ 2 * d) ≠ 0 := by
      refine div_ne_zero ?_ (mul_ne_zero (pow_ne_zero _ hc) hd0)
      intro h0
      apply hdet
      linear_combination -h0
    refine InSub.congr ((hS _ hc).mul ((haff _ (M 0 0 / M 1 0) hα).mul
      ((hT 0).mul (haff 1 (M 1 1 / M 1 0) one_ne_zero)))) ?_
    rw [torusMatrix, scalar_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two,
      Matrix.mul_fin_two]
    exact mat_eq (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
      (by field_simp; ring)

/-- A nonzero natural number below the characteristic is nonzero in the field. -/
theorem natCast_ne_zero_of_lt_ringChar (n : ℕ) (hn : 0 < n) (hnp : n < ringChar k) :
    (n : k) ≠ 0 := by
  rw [Ne, ringChar.spec]
  intro hdvd
  have := Nat.le_of_dvd hn hdvd
  omega

end Lemma51Aux

open Lemma51Aux in
/-- **Lemma 5.1** (proof): the matrices `T_s`, the dilation by `9` and the scalars generate
`GL₂(k)` for a finite field `k` of characteristic at least seven and a nonsquare `d`. -/
theorem lemma_5_1_proof {k : Type*} [Field k] [Finite k] (hchar : 7 ≤ ringChar k) (d : k)
    (hd : ¬ IsSquare d) :
    Subgroup.closure
      {g : Matrix.GeneralLinearGroup (Fin 2) k |
        (∃ s : k, (g : Matrix (Fin 2) (Fin 2) k) = torusMatrix d s) ∨
          (g : Matrix (Fin 2) (Fin 2) k) = dilationMatrix 9 ∨
          ∃ a : k, (g : Matrix (Fin 2) (Fin 2) k) = Matrix.scalar (Fin 2) a} = ⊤ := by
  have h2 : (2 : k) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt_ringChar 2 (by norm_num) (by omega)
  have h3 : (3 : k) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt_ringChar 3 (by norm_num) (by omega)
  have h5 : (5 : k) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_lt_ringChar 5 (by norm_num) (by omega)
  have h9 : (9 : k) ≠ 0 := by
    rw [show (9 : k) = 3 ^ 2 by norm_num]
    exact pow_ne_zero _ h3
  have h80 : (80 : k) ≠ 0 := by
    rw [show (80 : k) = 2 ^ 4 * 5 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) h5
  have hd' : ∀ x : k, x * x ≠ d := fun x hx => hd ⟨x, hx.symm⟩
  refine eq_top_iff.mpr fun g _ => all_mem d h2 h9 h80 hd' ?_ ?_ ?_ g
  · intro s
    have hdet : (torusMatrix d s).det ≠ 0 := by
      rw [torusMatrix, Matrix.det_fin_two_of]
      intro h0
      exact hd' s (by linear_combination h0)
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet,
      Subgroup.subset_closure (Or.inl ⟨s, rfl⟩), rfl⟩
  · have hdet : (dilationMatrix (9 : k)).det ≠ 0 := by
      rw [dilationMatrix, Matrix.det_fin_two_of]
      simpa using h9
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet,
      Subgroup.subset_closure (Or.inr (Or.inl rfl)), rfl⟩
  · intro a ha
    have hdet : (Matrix.scalar (Fin 2) a).det ≠ 0 := by
      rw [scalar_fin_two, Matrix.det_fin_two_of]
      simpa using mul_ne_zero ha ha
    exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet,
      Subgroup.subset_closure (Or.inr (Or.inr ⟨a, rfl⟩)), rfl⟩

end AlbertCyclicSeven
