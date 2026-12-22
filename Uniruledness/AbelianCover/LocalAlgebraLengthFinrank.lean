import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Length and residue degree over a local algebra
-/

namespace Uniruledness.AbelianCover

universe u v w

variable (K : Type u) [Field K] (R : Type v) [CommRing R] [IsLocalRing R] [Algebra K R]

private abbrev k := IsLocalRing.ResidueField R

private def FinrankLengthStatement (n : ℕ) : Prop :=
  ∀ (M : Type w) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [FiniteDimensional K M], Module.finrank K M = n →
      (Module.finrank K M : ℕ∞) = Module.length R M * (Module.finrank K (k R) : ℕ∞)

set_option maxHeartbeats 6000000 in
private theorem finrankLengthStatement_all (n : ℕ) : FinrankLengthStatement.{u,v,w} K R n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ _ hDim
    by_cases hZero : n = 0
    · have hSub : Subsingleton M := (Module.finrank_zero_iff).mp (hDim.trans hZero)
      rw [hDim,hZero,ENat.coe_zero,Module.length_eq_zero_iff.mpr hSub,zero_mul]
    · haveI : Nontrivial M := (Module.finrank_pos_iff).mp (hDim.symm ▸ Nat.pos_of_ne_zero hZero)
      by_cases hSimple : IsSimpleModule R M
      · letI : IsSimpleModule R M := hSimple
        obtain ⟨p,hp,⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := M)).mp hSimple
        have hpEq : p = IsLocalRing.maximalIdeal R := IsLocalRing.eq_maximalIdeal hp
        subst p
        have hRank : Module.finrank K M = Module.finrank K (k R) :=
          (e.restrictScalars K).finrank_eq
        rw [hRank,Module.length_eq_one,one_mul]
      · have hN : ∃ N : Submodule R M, N ≠ ⊥ ∧ N ≠ ⊤ := by
          by_contra! h
          apply hSimple
          apply (isSimpleModule_iff R M).mpr
          apply (isSimpleOrder_iff (Submodule R M)).mpr
          refine ⟨inferInstance,fun N => ?_⟩
          exact or_iff_not_imp_left.mpr (h N)
        obtain ⟨N,hN0,hNt⟩ := hN
        let NK := N.restrictScalars K
        letI : Module K ↥N := inferInstanceAs (Module K ↥NK)
        letI : Module K (M ⧸ N) := inferInstanceAs (Module K (M ⧸ NK))
        letI : IsScalarTower K R ↥N := inferInstance
        letI : IsScalarTower K R (M ⧸ N) := inferInstance
        letI : FiniteDimensional K ↥N := inferInstanceAs (FiniteDimensional K ↥NK)
        letI : FiniteDimensional K (M ⧸ N) := inferInstanceAs (FiniteDimensional K (M ⧸ NK))
        have hSum : Module.finrank K (M ⧸ N) + Module.finrank K ↥N = n :=
          NK.finrank_quotient_add_finrank.trans hDim
        have hNp : 0 < Module.finrank K ↥N :=
          (Module.finrank_pos_iff).mpr (Submodule.nontrivial_iff_ne_bot.mpr hN0)
        have hQp : 0 < Module.finrank K (M ⧸ N) :=
          (Module.finrank_pos_iff).mpr (Submodule.Quotient.nontrivial_iff.mpr hNt)
        have hn : Module.finrank K ↥N < n := by omega
        have hq : Module.finrank K (M ⧸ N) < n := by omega
        have hA := ih (Module.finrank K ↥N) hn ↥N rfl
        have hB := ih (Module.finrank K (M ⧸ N)) hq (M ⧸ N) rfl
        have hLen := Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective N.mkQ_surjective
          (LinearMap.exact_iff.mpr (N.ker_mkQ.trans N.range_subtype.symm))
        rw [hLen,add_mul,← hA,← hB,← ENat.coe_add,add_comm,hSum,hDim]

/-- The dimension over the ground field of a finite-dimensional module
over a local algebra equals its module length times the residue-field
degree. -/
theorem localAlgebra_finrank_eq_length_mul_residueDegree
    (M : Type w) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    [FiniteDimensional K M] :
    (Module.finrank K M : ℕ∞) = Module.length R M * (Module.finrank K (k R) : ℕ∞) :=
  finrankLengthStatement_all K R (Module.finrank K M) M rfl

end Uniruledness.AbelianCover
