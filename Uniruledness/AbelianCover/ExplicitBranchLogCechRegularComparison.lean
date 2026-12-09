import Uniruledness.AbelianCover.ExplicitBranchLogCechResidueTerms

/-!
# Comparing the ordinary and logarithmic Čech differentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchRegularCechBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev L := (toricScheme K).functionField

local instance branchRegularCechGroundAlgebra : Algebra K (L K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (L K)]

private theorem faceOfCochain_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J := fun _ hx =>
  mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp hx i (h hi))

private theorem cechFrame_same (d : InvariantDivisor) (T : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ T) :
    cechChangeFrame K d T i i hi hi = 1 :=
  divisorTransition_self K d (fun _ hx => mem_cechCommonRays.mp hx i hi)

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechRegular_restrict (U : Finset (Fin 4)) (d : InvariantDivisor)
    {J T : Finset MaximalChart} (h : J ⊆ T) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T)
    (x : ToricCotangentCechSection K J) :
    branchLogCechTermRegular K U T j hj
      ((cechChangeFrame K d T j i hj (h hi) : ChartRing K (cechCommonRays T)) • toricRegularCotangentRes K h x) =
        branchLogCechRestriction K U d h i j hi hj (branchLogCechTermRegular K U J i hi x) := by
  let s := cechCommonFace J ⟨i, hi⟩
  let t := cechCommonFace T ⟨j, hj⟩
  let A := ChartRing K s.val
  let B := ChartRing K t.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceAlgebra K t
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceScalarTower K t
  let f := restrictCechFace K h
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  letI : IsScalarTower A B (L K) := IsScalarTower.of_algebraMap_eq (fun y => by
    change branchLogFaceFieldMap K s y = branchLogFaceFieldMap K t (f y)
    exact (RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K t s (faceOfCochain_subset h)) y).symm)
  let c : B := (cechChangeFrame K d T j i hj (h hi)).val
  apply Subtype.ext
  change (branchLogCechTermRegular K U T j hj (c • toricRegularCotangentRes K h x)).val = _
  rw [branchLogCechRestriction_val]
  change KaehlerDifferential.map K K B (L K) (c • KaehlerDifferential.map K K A B x) =
    algebraMap B (L K) c • KaehlerDifferential.map K K A (L K) x
  rw [map_smul, IsScalarTower.algebraMap_smul (L K) c, kaehlerDifferential_map_tower K A B (L K)]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechRegular_comm_zero (U : Finset (Fin 4)) (d : InvariantDivisor) (x : ToricCotangentCechZero K) :
    branchLogCechRegularOne K U (toricRegularCotangentCechDZero K d x) =
      branchLogCechDZero K U d (branchLogCechRegularZero K U x) := by
  funext i j
  have h₀ := branchLogCechRegular_restrict K U d (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp)
    i i (by simp) (by simp) (x i)
  have h₁ := branchLogCechRegular_restrict K U d (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp)
    j i (by simp) (by simp) (x j)
  rw [cechFrame_same, Units.val_one, one_smul] at h₀
  simp only [branchLogCechRegularOne, toricRegularCotangentCechDZero, branchLogCechDZero,
    branchLogCechRegularZero, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sub,
    h₀, h₁]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechRegular_comm_one (U : Finset (Fin 4)) (d : InvariantDivisor) (x : ToricCotangentCechOne K) :
    branchLogCechRegularTwo K U (toricRegularCotangentCechDOne K d x) =
      branchLogCechDOne K U d (branchLogCechRegularOne K U x) := by
  funext i j k
  have h₀ := branchLogCechRegular_restrict K U d (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)
    i i (by simp) (by simp) (x i k)
  have h₁ := branchLogCechRegular_restrict K U d (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)
    i i (by simp) (by simp) (x i j)
  have h₂ := branchLogCechRegular_restrict K U d (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)
    j i (by simp) (by simp) (x j k)
  rw [cechFrame_same, Units.val_one, one_smul] at h₀ h₁
  simp only [branchLogCechRegularTwo, toricRegularCotangentCechDOne, branchLogCechDOne,
    branchLogCechRegularOne, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    map_add, map_sub, h₀, h₁, h₂]

end

end Uniruledness.AbelianCover
