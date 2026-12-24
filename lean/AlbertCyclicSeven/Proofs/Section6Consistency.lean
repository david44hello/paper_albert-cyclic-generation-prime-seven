-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Defs.StatementsDefs
public import AlbertCyclicSeven.Proofs.CyclicAlgebraMatrix
public import AlbertCyclicSeven.Proofs.SymbolAlgebraCohomology
public import AlbertCyclicSeven.Proofs.Cyclotomic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Algebra.BrauerGroup.Trivial

/-!
# Consistency / non-vacuity witnesses for the Section 6 `[GS]` inputs

We verify that both published `[GS]` inputs in `AlbertCyclicSeven.Defs.StatementsDefs` are
jointly satisfiable on concrete fields of positive characteristic:
* `charSevenCyclicGeneration_zmod7`: `CharSevenCyclicGeneration (ZMod 7)` holds unconditionally
  (since `ZMod 7` is finite, `Br(ZMod 7)` is trivial by Wedderburn's little theorem).
* `merkurjevSuslinSeven_of_finite` / `merkurjevSuslinSeven_zmod2`: for every finite field `L`
  containing a primitive `7`th root of unity `ζ` (in particular every `L = (ZMod 2)(ζ)`),
  `MerkurjevSuslinSeven L ζ hζ` holds unconditionally.
-/

public section

namespace AlbertCyclicSeven

open TauCeti

/-- Consistency witness 1: `CharSevenCyclicGeneration (ZMod 7)` holds unconditionally. -/
theorem charSevenCyclicGeneration_zmod7 [Fact (Nat.Prime 7)] :
    CharSevenCyclicGeneration (ZMod 7) := by
  intro A _
  have : Subsingleton (BrauerGroup.{0, 0} (ZMod 7)) :=
    TauCeti.subsingleton_brauerGroup_of_finite (K := ZMod 7)
  refine ⟨[], ?_⟩
  change IsBrauerEquivalent A (CSA.base (ZMod 7))
  rw [← TauCeti.BrauerGroup.mk_eq_mk_iff]
  exact Subsingleton.elim _ _

/-- Consistency witness 2: for every finite field `L` containing a primitive `7`th root of unity
`ζ`, `MerkurjevSuslinSeven L ζ hζ` holds unconditionally (by Wedderburn's little theorem,
`Br(L)` is trivial, so the constant map `φ _ = L` satisfies all four properties). -/
theorem merkurjevSuslinSeven_of_finite (L : Type) [Field L] [Finite L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ 7) :
    MerkurjevSuslinSeven L ζ hζ := by
  have : Subsingleton (BrauerGroup.{0, 0} L) :=
    TauCeti.subsingleton_brauerGroup_of_finite (K := L)
  refine ⟨fun _ => CSA.base L, ?_, ?_, ?_, ?_⟩
  · change IsBrauerEquivalent (CSA.base L) (CSA.base L)
    rw [← TauCeti.BrauerGroup.mk_eq_mk_iff]
  · intro _ _
    change IsBrauerEquivalent (CSA.base L) (CSA.tensorProduct (CSA.base L) (CSA.base L))
    rw [← TauCeti.BrauerGroup.mk_eq_mk_iff]
    exact Subsingleton.elim _ _
  · intro z a
    rw [← symbolAlgebraCSA_toAlgCat L ζ hζ z a, isBrauerEquivAlg_csa_iff,
      ← TauCeti.BrauerGroup.mk_eq_mk_iff]
    exact Subsingleton.elim _ _
  · intro B _
    refine ⟨0, ?_⟩
    change IsBrauerEquivalent (CSA.base L) B
    rw [← TauCeti.BrauerGroup.mk_eq_mk_iff]
    exact Subsingleton.elim _ _

/-- Concrete instantiation of consistency witness 2 on `F = ZMod 2` (characteristic `2 ≠ 7`). -/
theorem merkurjevSuslinSeven_zmod2
    (L : Type) [Field L] [Algebra (ZMod 2) L]
    (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin (ZMod 2) ({ζ} : Set L) = ⊤) :
    MerkurjevSuslinSeven L ζ hζ := by
  have : FiniteDimensional (ZMod 2) L := CyclotomicSeven.finiteDimensional hζ hL
  have : Finite L := Module.finite_of_finite (ZMod 2)
  exact merkurjevSuslinSeven_of_finite L ζ hζ

end AlbertCyclicSeven
