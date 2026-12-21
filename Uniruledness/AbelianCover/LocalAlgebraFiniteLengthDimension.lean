import Uniruledness.AbelianCover.LocalAlgebraLengthFinrank

/-!
# Finite length over a local algebra with finite residue degree
-/

namespace Uniruledness.AbelianCover

noncomputable section

universe u v w

variable (K : Type u) [Field K] (R : Type v) [CommRing R] [IsLocalRing R] [Algebra K R]
  [FiniteDimensional K (IsLocalRing.ResidueField R)]

private def FiniteLengthDimensionStatement (n : ℕ) : Prop :=
  ∀ (M : Type w) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M],
    Module.length R M = (n : ℕ∞) → FiniteDimensional K M

set_option maxHeartbeats 6000000 in
private theorem finiteLengthDimensionStatement_all (n : ℕ) :
    FiniteLengthDimensionStatement.{u,v,w} K R n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ hLen
    by_cases hZero : n = 0
    · letI : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa [hZero] using hLen)
      infer_instance
    · haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp (fun hs =>
        hZero (by simpa [Module.length_eq_zero_iff.mpr hs] using hLen.symm))
      by_cases hSimple : IsSimpleModule R M
      · obtain ⟨p,hp,⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := M)).mp hSimple
        have hpEq : p = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hp
        subst p
        letI : FiniteDimensional K (R ⧸ IsLocalRing.maximalIdeal R) :=
          inferInstanceAs (FiniteDimensional K (IsLocalRing.ResidueField R))
        exact (e.restrictScalars K).symm.finiteDimensional
      · have hN : ∃ N : Submodule R M, N ≠ ⊥ ∧ N ≠ ⊤ := by
          by_contra! h
          apply hSimple
          apply (isSimpleModule_iff R M).mpr
          apply (isSimpleOrder_iff (Submodule R M)).mpr
          exact ⟨inferInstance, fun N => or_iff_not_imp_left.mpr (h N)⟩
        obtain ⟨N,hN0,hNt⟩ := hN
        let NK := N.restrictScalars K
        letI : Module K ↥N := inferInstanceAs (Module K ↥NK)
        letI : Module K (M ⧸ N) := inferInstanceAs (Module K (M ⧸ NK))
        letI : IsScalarTower K R ↥N := inferInstance
        letI : IsScalarTower K R (M ⧸ N) := inferInstance
        have hSum : Module.length R ↥N + Module.length R (M ⧸ N) = (n : ℕ∞) := by
          rw [← Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective N.mkQ_surjective
            (LinearMap.exact_iff.mpr (N.ker_mkQ.trans N.range_subtype.symm)), hLen]
        have hNfin : Module.length R ↥N ≠ ⊤ := fun h => by
          exact ENat.natCast_ne_top n (hSum.symm.trans (ENat.add_eq_top.mpr (Or.inl h)))
        have hQfin : Module.length R (M ⧸ N) ≠ ⊤ := fun h => by
          exact ENat.natCast_ne_top n (hSum.symm.trans (ENat.add_eq_top.mpr (Or.inr h)))
        have hNat := congrArg ENat.toNat hSum
        rw [ENat.toNat_add hNfin hQfin, ENat.toNat_natCast] at hNat
        have hNp : 0 < (Module.length R ↥N).toNat := by
          by_contra! hz
          have hn : (Module.length R ↥N).toNat = 0 := Nat.eq_zero_of_le_zero hz
          have hm : Module.length R ↥N = 0 := by
            rw [← ENat.natCast_toNat hNfin, hn]
            rfl
          exact hN0 (Submodule.subsingleton_iff_eq_bot.mp (Module.length_eq_zero_iff.mp hm))
        have hQp : 0 < (Module.length R (M ⧸ N)).toNat := by
          by_contra! hz
          have hn : (Module.length R (M ⧸ N)).toNat = 0 := Nat.eq_zero_of_le_zero hz
          have hm : Module.length R (M ⧸ N) = 0 := by
            rw [← ENat.natCast_toNat hQfin, hn]
            rfl
          exact hNt (Submodule.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp hm))
        letI : FiniteDimensional K ↥N := ih (Module.length R ↥N).toNat (by omega)
          ↥N (ENat.natCast_toNat hNfin).symm
        letI : FiniteDimensional K (M ⧸ N) := ih (Module.length R (M ⧸ N)).toNat (by omega)
          (M ⧸ N) (ENat.natCast_toNat hQfin).symm
        letI : FiniteDimensional K ↥NK := inferInstanceAs (FiniteDimensional K ↥N)
        letI : FiniteDimensional K (M ⧸ NK) := inferInstanceAs (FiniteDimensional K (M ⧸ N))
        exact Module.Finite.of_submodule_quotient NK

/-- Every finite-length module over a local algebra with finite residue
degree is finite-dimensional over the ground field. -/
theorem localAlgebra_finiteDimensional_of_finiteLength
    (M : Type w) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    (h : IsFiniteLength R M) : FiniteDimensional K M :=
  finiteLengthDimensionStatement_all K R (Module.length R M).toNat M
    (ENat.natCast_toNat (Module.length_ne_top_iff.mpr h)).symm

end

end Uniruledness.AbelianCover
