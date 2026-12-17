import Uniruledness.AbelianCover.NormalizationCechCharacterFrames
import Uniruledness.AbelianCover.NormalizationCotangentCharacterPresheaf
import Uniruledness.AbelianCover.ToricRegularCotangentCech

/-!
# Pullback of regular toric cotangent cocycles with a character coefficient
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

local instance regularCotangentLiftIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance regularCotangentLiftCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev f := toricStructureMap ℂ
private abbrev U := toricCechChartOpen ℂ
private abbrev P := normalizationCotangentPresheafOnBase ℂ
private abbrev R (J : Finset MaximalChart) := ChartRing ℂ (cechCommonRays J)

private abbrev sectionRestriction {J T : Finset MaximalChart} (h : J ⊆ T) :=
  ((schemeSectionsOver ℂ (n ≫ f)).map (homOfLE (n.preimage_mono (cechOpen_le ℂ h))).op).hom

set_option backward.isDefEq.respectTransparency false in
/-- Pull back an ordinary differential and multiply it by the actual
regular frame of the character on the intersection. -/
def normalizationCechRegularCotangentLift (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) (a : CoverCharacter) :
    ToricCotangentCechSection ℂ J →ₗ[ℂ] ModulePresheafCechSection P U J where
  toFun ω := normalizationCechCharacterFrame J i hi a •
    cotangentOfAlgHom (normalizationCechBaseCoefficient J i hi) ω
  map_add' ω η := by rw [map_add, smul_add]
  map_smul' r ω := by rw [map_smul, RingHom.id_apply, smul_comm]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechRegularCotangentLift_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) (a : CoverCharacter)
    (ω : ToricCotangentCechSection ℂ J) :
    modulePresheafCechRes P U h (normalizationCechRegularCotangentLift J i hi a ω) =
      normalizationCechRegularCotangentLift T j hj a
        ((cechChangeFrame ℂ (branchCharacterDivisor a) T j i hj (h hi) : R T) •
          toricRegularCotangentRes ℂ h ω) := by
  let u : R T := cechChangeFrame ℂ (branchCharacterDivisor a) T j i hj (h hi)
  let A := normalizationCechBaseCoefficient J i hi
  let B := normalizationCechBaseCoefficient T j hj
  let H := sectionRestriction h
  let q := restrictCechFace ℂ h
  let e := normalizationCechCharacterFrame J i hi a
  let p := normalizationCechCharacterFrame T j hj a
  have hRing : H.comp A = B.comp q := by
    apply AlgHom.ext
    intro r
    exact normalizationCechBaseCoefficient_restrict h i j hi hj r
  have hForm : cotangentOfAlgHom H (cotangentOfAlgHom A ω) =
      cotangentOfAlgHom B (cotangentOfAlgHom q ω) := by
    have hh := congrArg cotangentOfAlgHom hRing
    rw [cotangentOfAlgHom_comp, cotangentOfAlgHom_comp] at hh
    exact DFunLike.congr_fun hh ω
  have hFrame : H e = B u * p := by
    exact (normalizationCechCharacterFrame_restrict h i hi a).trans
      (normalizationCechCharacterFrame_changeFrame T j i hj (h hi) a)
  change cotangentOfAlgHom H (e • cotangentOfAlgHom A ω) =
    p • cotangentOfAlgHom B (u • cotangentOfAlgHom q ω)
  rw [cotangentOfAlgHom_smul, hFrame, hForm, cotangentOfAlgHom_smul, mul_comm (B u) p, mul_smul]

/-- Assemble the character-weighted algebraic cocycle on the normalization. -/
def normalizationCechRegularCotangentLiftOne (a : CoverCharacter)
    (ω : ToricCotangentCechOne ℂ) : ModulePresheafCechOne P U :=
  fun i j => normalizationCechRegularCotangentLift {i, j} i (by simp) a (ω i j)

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationCechRegularCotangentLiftOne_closed (a : CoverCharacter)
    (ω : ToricCotangentCechOne ℂ) (hω : toricRegularCotangentCechDOne ℂ (branchCharacterDivisor a) ω = 0) :
    modulePresheafCechDifferentialOne P U (normalizationCechRegularCotangentLiftOne a ω) = 0 := by
  funext i j k
  let h₁ : ({j, k} : Finset MaximalChart) ⊆ {i, j, k} := by simp
  let h₂ : ({i, k} : Finset MaximalChart) ⊆ {i, j, k} := by simp
  let h₃ : ({i, j} : Finset MaximalChart) ⊆ {i, j, k} := by simp
  let F := normalizationCechRegularCotangentLift {i, j, k} i (by simp) a
  have e₁ := normalizationCechRegularCotangentLift_restrict h₁ j i (by simp) (by simp) a (ω j k)
  have e₂ := normalizationCechRegularCotangentLift_restrict h₂ i i (by simp) (by simp) a (ω i k)
  have e₃ := normalizationCechRegularCotangentLift_restrict h₃ i i (by simp) (by simp) a (ω i j)
  change modulePresheafCechRes P U h₁
      (normalizationCechRegularCotangentLift {j, k} j (by simp) a (ω j k)) -
    modulePresheafCechRes P U h₂
      (normalizationCechRegularCotangentLift {i, k} i (by simp) a (ω i k)) +
    modulePresheafCechRes P U h₃
      (normalizationCechRegularCotangentLift {i, j} i (by simp) a (ω i j)) = 0
  rw [e₁, e₂, e₃, ← map_sub, ← map_add]
  change F _ = 0
  have hE := congrFun (congrFun (congrFun hω i) j) k
  change _ = (0 : ToricCotangentCechSection ℂ {i, j, k}) at hE
  have hSame : (cechChangeFrame ℂ (branchCharacterDivisor a) {i, j, k} i i (by simp) (by simp) :
      R {i, j, k}) = 1 := by
    exact congrArg Units.val (divisorTransition_self ℂ (branchCharacterDivisor a)
      (fun m hm => mem_cechCommonRays.mp hm i (by simp)))
  rw [hSame, one_smul, one_smul, ← show F (0 : ToricCotangentCechSection ℂ {i, j, k}) = 0 from map_zero F]
  exact congrArg F hE

end

end Uniruledness.AbelianCover
