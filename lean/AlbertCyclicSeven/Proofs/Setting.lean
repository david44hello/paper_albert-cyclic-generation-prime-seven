-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The data of Section 2 for a sextic extension by finite constants

Internal interface: `exists_sexticSetting` (Proofs/Bridge.lean) produces this data from the
hypotheses of Theorem B, and the symbol calculations of Sections 2-5 consume it.
-/

@[expose] public section

namespace AlbertCyclicSeven

/-- The data chosen in Section 2: a finite subfield `k` of `F`, an element `d ∈ k` that is not a
square in `k`, a square root `i ∈ L` of `d`, the cubic subfield `M`, a nontrivial
`F`-automorphism `σ` of `M`, and an `F`-automorphism `τ` of `L` fixing `M` with `τ i = -i` and
`x τ(x) ∈ M` for all `x`. -/
structure SexticSetting (F L : Type*) [Field F] [Field L] [Algebra F L] where
  k : Subfield F
  finite_k : Finite k
  d : F
  d_mem : d ∈ k
  d_nonsquare : ∀ x ∈ k, x * x ≠ d
  i : L
  i_sq : i ^ 2 = algebraMap F L d
  M : IntermediateField F L
  i_not_mem : i ∉ M
  finrank_M : Module.finrank F M = 3
  σ : M ≃ₐ[F] M
  σ_ne : σ ≠ 1
  τ : L ≃ₐ[F] L
  τ_fix : ∀ x : M, τ (x : L) = x
  mul_τ_mem : ∀ x : L, x * τ x ∈ M
  τ_i : τ i = -i

end AlbertCyclicSeven
