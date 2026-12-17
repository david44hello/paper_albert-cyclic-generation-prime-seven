-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AlbertCyclicSeven.Proofs.SmallDegree

/-! Quotients of Milnor symbols modulo a prime. -/

public section
namespace AlbertCyclicSeven

variable {F L A : Type*} [Field F] [Field L] [Algebra F L] [AddCommGroup A] {ℓ : ℕ}

theorem milnorExponent (z : MilnorK2Mod L ℓ) : ℓ • z = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (multiplesSubgroup L ℓ) z
  rw [← map_nsmul]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨y, rfl⟩

theorem cancelSmall (hℓ : ℓ.Prime) (N : AddSubgroup (MilnorK2Mod L ℓ))
    {n : ℕ} (hn : 0 < n) (hnℓ : n < ℓ) (x : MilnorK2Mod L ℓ ⧸ N)
    (hx : n • x = 0) : x = 0 := by
  have hcop : ℓ.Coprime n :=
    hℓ.coprime_iff_not_dvd.mpr (fun h => hnℓ.not_ge (Nat.le_of_dvd hn h))
  have he : ℓ • x = 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective N x
    rw [← map_nsmul, milnorExponent, map_zero]
  have ho := Nat.eq_one_of_dvd_coprimes hcop
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  simpa only [ho, one_nsmul] using addOrderOf_nsmul_eq_zero x

theorem mod_skew (ℓ : ℕ) (x y : Lˣ) : symbolMod ℓ x y = -symbolMod ℓ y x := by
  have h := sym0_skew (x : L) (y : L)
  rw [sym0_units, sym0_units] at h
  exact (congrArg (QuotientAddGroup.mk' (multiplesSubgroup L ℓ)) h).trans (map_neg _ _)

/-- In exponent seven, a submonoid is already closed under negatives. -/
theorem neg_mem_seven (P : AddSubmonoid (MilnorK2Mod L 7)) {z : MilnorK2Mod L 7}
    (hz : z ∈ P) : -z ∈ P := by
  have he : 6 • z = -z := by
    rw [eq_neg_iff_add_eq_zero, ← succ_nsmul]
    exact milnorExponent z
  rw [← he]
  exact P.nsmul_mem hz 6

theorem small_mod [FiniteDimensional F L] (hdeg : Module.finrank F L ≤ 3) (ℓ : ℕ) :
    AddSubgroup.closure
      {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
        x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z} = ⊤ := by
  let N := AddSubgroup.closure
    {x : MilnorK2Mod L ℓ | ∃ (a : Fˣ) (z : Lˣ),
      x = symbolMod ℓ (Units.map (algebraMap F L : F →* L) a) z}
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (multiplesSubgroup L ℓ) x
  apply (QuotientAddGroup.eq_zero_iff _).mp
  refine small_symbols (A := MilnorK2Mod L ℓ ⧸ N) hdeg ((QuotientAddGroup.mk' N).comp
    (QuotientAddGroup.mk' (multiplesSubgroup L ℓ))) ?_ y
  intro a z
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure ⟨a, z, rfl⟩

theorem swap_seven (h :
    AddSubgroup.closure
      {x : MilnorK2Mod L 7 | ∃ (a : Fˣ) (z : Lˣ),
        x = symbolMod 7 (Units.map (algebraMap F L : F →* L) a) z} = ⊤) :
    AddSubmonoid.closure
      {x : MilnorK2Mod L 7 | ∃ (z : Lˣ) (a : Fˣ),
        x = symbolMod 7 z (Units.map (algebraMap F L : F →* L) a)} = ⊤ := by
  let P := AddSubmonoid.closure
    {x : MilnorK2Mod L 7 | ∃ (z : Lˣ) (a : Fˣ),
      x = symbolMod 7 z (Units.map (algebraMap F L : F →* L) a)}
  let N : AddSubgroup (MilnorK2Mod L 7) := ⟨P, fun {_} hz => neg_mem_seven P hz⟩
  suffices htop : (⊤ : AddSubgroup (MilnorK2Mod L 7)) ≤ N from
    top_unique (fun _ hx => htop hx)
  rw [← h]
  apply (AddSubgroup.closure_le N).mpr
  rintro _ ⟨a, z, rfl⟩
  rw [mod_skew]
  exact N.neg_mem (AddSubmonoid.subset_closure ⟨z, a, rfl⟩)

end AlbertCyclicSeven
