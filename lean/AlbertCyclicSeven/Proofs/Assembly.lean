-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.Action
public import AlbertCyclicSeven.Proofs.Torsion
public import AlbertCyclicSeven.Proofs.Bridge
public import AlbertCyclicSeven.Proofs.Section5
public import AlbertCyclicSeven.Proofs.Cyclotomic

/-! The sextic symbol descent and the cyclotomic specialization. -/

public section
namespace AlbertCyclicSeven

theorem Relative.vanishes {F L A : Type*} [Field F] [Field L] [Algebra F L]
    [AddCommGroup A] {S : L → L → A} (s : Relative (algebraMap F L).fieldRange S)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (q : SexticSetting F L) (h6 : Module.finrank F L = 6)
    (h3 : ∀ a : A, a + a + a = 0 → a = 0) (x y : L) : S x y = 0 := by
  have h2 : (2 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp
  refine s.reducePairs q h6 ?_ x y
  intro t m
  by_cases hc : p = 3
  · have hz : (3 : F) = 0 := by simpa only [hc, Nat.cast_ofNat] using CharP.cast_eq_zero F p
    have h9 : (9 : F) = 0 := by rw [show (9 : F) = 3 * 3 by ring, hz, mul_zero]
    rw [s.scale q h2 h3, h9, div_zero, s.atZero q]
  have h5 : 5 ≤ p := by
    have hprime := Fact.out (p := p.Prime)
    have := hprime.two_le
    have := hprime.eq_two_or_odd
    omega
  have hn : (3 : F) ≠ 0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_three hc
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 * 3 by ring]; exact mul_ne_zero hn hn
  let := q.finite_k
  refine sec5_h_vanishes p h5 q.k q.d q.d_mem q.d_nonsquare
    (fun a ha => s.two a (by rwa [two_nsmul] at ha))
    (fun z => S (algebraMap F L z - q.i) (m : L)) (s.odd q _) ?_
    (fun a _ z h => s.torus q _ a z h) t
  intro z
  rw [s.scale q h2 h3, mul_div_cancel_left₀ _ h9]

/-- The quotient by symbols with a ground-field unit in the first slot
vanishes for the sextic data of Section 2. -/
theorem sextic_symbols {F L : Type*} [Field F] [Field L] [Algebra F L]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (q : SexticSetting F L) (h6 : Module.finrank F L = 6)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) :
    AddSubgroup.closure
      {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
        x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z} = ⊤ := by
  let N := AddSubgroup.closure
    {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
      x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}
  let φ : MilnorK2 L →+ (MilnorK2Mod L ℓ ⧸ N) :=
    (QuotientAddGroup.mk' N).comp (QuotientAddGroup.mk' (multiplesSubgroup L ℓ))
  have hbase (a : Fˣ) (z : Lˣ) :
      φ (symbol (Units.map (algebraMap F L : F →* L) a) z) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact AddSubgroup.subset_closure ⟨a, z, rfl⟩
  have s : Relative (algebraMap F L).fieldRange (fun x y => φ (sym0 x y)) := by
    refine ⟨sym0_isSymbol (A := MilnorK2Mod L ℓ ⧸ N) φ, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact sym0_base (A := MilnorK2Mod L ℓ ⧸ N) (φ := φ) hbase a
    · intro a ha
      exact cancelSmall hℓ N (n := 2) (by decide) (by omega) a (by rwa [two_nsmul])
  have h3 (a : MilnorK2Mod L ℓ ⧸ N) (ha : a + a + a = 0) : a = 0 := by
    apply cancelSmall hℓ N (n := 3) (by decide) hℓ3 a
    rw [show 3 = 2 + 1 from rfl, succ_nsmul, two_nsmul, ha]
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (multiplesSubgroup L ℓ) x
  apply (QuotientAddGroup.eq_zero_iff _).mp
  refine symbol_ext (A := MilnorK2Mod L ℓ ⧸ N) φ ?_ y
  intro a z
  rw [← sym0_units]
  exact s.vanishes p hp q h6 h3 a z

/-- Theorem B. -/
theorem theorem_B_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ) [Fact p.Prime]
    [CharP F p] (hp : p ≠ 2) (k' : Subfield L) [Finite k']
    (hL : IntermediateField.adjoin F (k' : Set L) = ⊤) (hdeg : Module.finrank F L = 6)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) :
    AddSubgroup.closure
      {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
        x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z} = ⊤ := by
  obtain ⟨q⟩ := exists_sexticSetting p hp k' hL hdeg
  exact sextic_symbols p hp q hdeg ℓ hℓ hℓ3

/-- The Milnor group step in Theorem A. -/
theorem theorem_A_K2_step_proof {F L : Type*} [Field F] [Field L] [Algebra F L] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : p ≠ 7) (ζ : L) (hζ : IsPrimitiveRoot ζ 7)
    (hL : IntermediateField.adjoin F ({ζ} : Set L) = ⊤) :
    AddSubmonoid.closure
      {x : MilnorK2Mod L 7 | ∃ (z : Lˣ) (a : Fˣ),
        x = symbolMod 7 z (Units.map (algebraMap F L : F →* L) a)} = ⊤ := by
  obtain ⟨hfin, hcases⟩ := cyclotomic_seven_cases p hp ζ hζ hL
  apply swap_seven
  rcases hcases with hsmall | ⟨hodd, hdeg, k', hfinite, hL'⟩
  · exact small_mod hsmall 7
  · exact theorem_B_proof p hodd k' hL' hdeg 7 (by decide) (by decide)

end AlbertCyclicSeven
