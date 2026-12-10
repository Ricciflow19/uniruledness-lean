import Uniruledness.AbelianCover.ToricUntwistedCotangentCechHOne

/-!
# Constant boundary coefficients in the untwisted residue complex
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private abbrev zeroDivisorFrame : InvariantDivisor := liftCoordinates ⟨0, 0, -(0 : ℤ)⟩

private theorem zeroDivisorFrame_eq : zeroDivisorFrame = 0 := by
  funext a
  fin_cases a <;> decide

private theorem cechChangeFrame_zeroDivisor (J : Finset MaximalChart) (i j : MaximalChart)
    (hi : i ∈ J) (hj : j ∈ J) :
    cechChangeFrame K zeroDivisorFrame J i j hi hj = 1 := by
  rw [zeroDivisorFrame_eq]
  have h (v : MaximalChart) : divisorLocalCharacter (0 : InvariantDivisor) v = 0 :=
    divisorLocalCharacter_eq_of_zero_on_chart _ v (fun _ _ => rfl)
  unfold cechChangeFrame divisorTransition
  exact characterUnit_eq_one_of_zero K _ (by rw [h, h, sub_self]) _

private def constantBoundaryCochain (v : Fin 6 → K) : ToricBoundaryCechZero K :=
  fun i a => algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a.val) (v a.val)

set_option backward.isDefEq.respectTransparency false in
private theorem constantBoundaryCochain_closed (v : Fin 6 → K) :
    toricBoundaryCechDZero K zeroDivisorFrame (constantBoundaryCochain K v) = 0 := by
  funext i j a
  change toricBoundaryCechDifferentialZero K zeroDivisorFrame (constantBoundaryCochain K v) i j a = 0
  simp only [toricBoundaryCechDifferentialZero, Pi.sub_apply, toricBoundaryCechChangeFrame,
    cechChangeFrame_zeroDivisor, Units.val_one, map_one, one_mul,
    toricBoundaryCechRes, constantBoundaryCochain, AlgHom.commutes, sub_self]

/-- A constant on each ray gives a global residue section. -/
def toricConstantBoundaryCycles :
    (Fin 6 → K) →ₗ[K] (toricBoundaryCechDZero K zeroDivisorFrame).ker where
  toFun v := ⟨constantBoundaryCochain K v, constantBoundaryCochain_closed K v⟩
  map_add' v w := Subtype.ext (funext fun i => funext fun a =>
    (algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a.val)).map_add (v a.val) (w a.val))
  map_smul' t v := Subtype.ext (funext fun i => funext fun a => by
    change algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a.val) (t * v a.val) =
      t • algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a.val) (v a.val)
    rw [map_mul, Algebra.smul_def])

private theorem toricConstantBoundaryCycles_injective :
    Function.Injective (toricConstantBoundaryCycles K) := by
  intro v w h
  funext a
  obtain ⟨i, hi⟩ := exists_maximalChart_ray a
  have ha : a ∈ cechCommonRays ({i} : Finset MaximalChart) := by simpa using hi
  exact (algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a)).injective
    (congrArg (fun c => c.val i ⟨a, ha⟩) h)

/-- Every untwisted global residue section consists of six constants. -/
def toricConstantBoundaryCyclesEquiv :
    (Fin 6 → K) ≃ₗ[K] (toricBoundaryCechDZero K zeroDivisorFrame).ker := by
  let L := toricConstantBoundaryCycles K
  let hL := toricConstantBoundaryCycles_injective K
  have hCycle : Module.finrank K (toricBoundaryCechDZero K zeroDivisorFrame).ker = 6 := by
    rw [toricBoundaryCechCycles_finrank K 0 (le_refl 0), if_pos rfl]
  letI : FiniteDimensional K (toricBoundaryCechDZero K zeroDivisorFrame).ker :=
    FiniteDimensional.of_finrank_pos (hCycle.symm ▸ (by decide : 0 < 6))
  have hRank : Module.finrank K L.range = Module.finrank K (toricBoundaryCechDZero K zeroDivisorFrame).ker := by
    rw [LinearMap.finrank_range_of_inj hL, Module.finrank_pi, Fintype.card_fin, hCycle]
  exact LinearEquiv.ofBijective L ⟨hL, LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hRank)⟩

theorem toricConstantBoundaryCycles_logResidue (v : Fin 3 → K) :
    toricCechGlobalLogResidues K 0 (toricConstantLogCycles K v) =
      toricConstantBoundaryCycles K (toricConstantResidueMap K v) := by
  apply Subtype.ext
  funext i a
  exact toricStandardLogResidue_constant K a.property v

/-- The residue quotient is expressed by constant boundary
coefficients modulo the three primitive-ray pairings. -/
def toricConstantBoundaryResidueQuotientEquiv :
    ((Fin 6 → K) ⧸ (toricConstantResidueMap K).range) ≃ₗ[K]
      (↥(toricBoundaryCechDZero K zeroDivisorFrame).ker ⧸ (toricCechGlobalLogResidues K 0).range) := by
  let E := toricConstantBoundaryCyclesEquiv K
  refine Submodule.Quotient.equiv _ _ E ?_
  ext y
  constructor
  · rintro ⟨z, ⟨v, rfl⟩, rfl⟩
    exact ⟨toricConstantLogCycles K v, toricConstantBoundaryCycles_logResidue K v⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (toricConstantLogCycles_bijective K).2 w
    exact ⟨toricConstantResidueMap K v, ⟨v, rfl⟩, (toricConstantBoundaryCycles_logResidue K v).symm⟩

end

end Uniruledness.AbelianCover
