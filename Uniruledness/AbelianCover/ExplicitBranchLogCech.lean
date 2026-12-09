import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.ToricFunctionFieldCartierFrames

/-!
# Cartier-twisted logarithmic cochains of the explicit branches
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchLogCechBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev L := (toricScheme K).functionField

local instance branchLogCechGroundAlgebra : Algebra K (L K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (L K)]

private abbrev cochainFace (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) : FanFace :=
  cechCommonFace J ⟨i, hi⟩

private theorem cochainFace_subset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun _ hm => mem_cechCommonRays.mp hm i hi

private theorem cochainFace_inclusion {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun _ hm => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp hm i (h hi))

/-- The affine logarithmic module on a component of a Čech cochain. -/
abbrev BranchLogCechTerm (U : Finset (Fin 4)) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
  let s := cochainFace J i hi
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  (hBranchFaceLogModule K s i (cochainFace_subset hi) U).restrictScalars K

abbrev BranchLogCechZero (U : Finset (Fin 4)) :=
  ∀ i : MaximalChart, BranchLogCechTerm K U {i} i (by simp)

abbrev BranchLogCechOne (U : Finset (Fin 4)) :=
  ∀ i j : MaximalChart, BranchLogCechTerm K U {i, j} i (by simp)

abbrev BranchLogCechTwo (U : Finset (Fin 4)) :=
  ∀ i j k : MaximalChart, BranchLogCechTerm K U {i, j, k} i (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a logarithmic form and change its Cartier frame. -/
def branchLogCechRestriction (U : Finset (Fin 4)) (d : InvariantDivisor)
    {J T : Finset MaximalChart} (h : J ⊆ T) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) :
    BranchLogCechTerm K U J i hi →ₗ[K] BranchLogCechTerm K U T j hj := by
  let s := cochainFace J i hi
  let t := cochainFace T j hj
  letI := branchLogFaceAlgebra K t
  letI := branchLogFaceScalarTower K t
  let f := hBranchFaceLogRestriction K s t (cochainFace_inclusion h) i j
    (cochainFace_subset hi) (cochainFace_subset hj) U
  let c := (cechChangeFrame K d T j i hj (h hi)).val
  exact
    { toFun := fun x => c • f x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun r x => by rw [RingHom.id_apply, map_smul, smul_comm c r] }

set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechRestriction_val (U : Finset (Fin 4)) (d : InvariantDivisor)
    {J T : Finset MaximalChart} (h : J ⊆ T) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T)
    (x : BranchLogCechTerm K U J i hi) :
    (branchLogCechRestriction K U d h i j hi hj x).val =
      branchLogFaceFieldMap K (cochainFace T j hj) (cechChangeFrame K d T j i hj (h hi)).val • x.val := by
  let t := cochainFace T j hj
  letI := branchLogFaceAlgebra K t
  letI := branchLogFaceScalarTower K t
  change (cechChangeFrame K d T j i hj (h hi)).val • x.val =
    branchLogFaceFieldMap K t (cechChangeFrame K d T j i hj (h hi)).val • x.val
  exact (IsScalarTower.algebraMap_smul (L K) _ x.val).symm

/-- Write a local twisted form using one frame in the function field,
so restriction in these coordinates is the identity. -/
def branchLogCechToField (U : Finset (Fin 4)) (d : InvariantDivisor)
    (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    BranchLogCechTerm K U J i hi →ₗ[K] Ω[L K⁄K] where
  toFun x := (toricFunctionFieldCartierFrame K d i : L K) • x.val
  map_add' x y := smul_add _ x.val y.val
  map_smul' r x := smul_comm _ r x.val

theorem branchLogCechToField_injective (U : Finset (Fin 4)) (d : InvariantDivisor)
    (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Function.Injective (branchLogCechToField K U d J i hi) := by
  intro x y h
  apply Subtype.ext
  exact smul_right_injective Ω[L K⁄K] (toricFunctionFieldCartierFrame K d i).ne_zero h

set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechToField_restrict (U : Finset (Fin 4)) (d : InvariantDivisor)
    {J T : Finset MaximalChart} (h : J ⊆ T) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T)
    (x : BranchLogCechTerm K U J i hi) :
    branchLogCechToField K U d T j hj (branchLogCechRestriction K U d h i j hi hj x) =
      branchLogCechToField K U d J i hi x := by
  change (toricFunctionFieldCartierFrame K d j : L K) •
    (branchLogCechRestriction K U d h i j hi hj x).val =
    (toricFunctionFieldCartierFrame K d i : L K) • x.val
  rw [branchLogCechRestriction_val, smul_smul]
  have he := congrArg Units.val (toricFunctionFieldCartierFrame_transition K d (cochainFace T j hj)
    j i (cochainFace_subset hj) (cochainFace_subset (h hi)))
  rw [show (toricFunctionFieldCartierFrame K d j : L K) *
    branchLogFaceFieldMap K (cochainFace T j hj) (cechChangeFrame K d T j i hj (h hi)).val = _ from he]

def branchLogCechDZero (U : Finset (Fin 4)) (d : InvariantDivisor) :
    BranchLogCechZero K U →ₗ[K] BranchLogCechOne K U where
  toFun x i j :=
    branchLogCechRestriction K U d (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp)
      j i (Finset.mem_singleton_self j) (Finset.mem_insert_self i {j}) (x j) -
    branchLogCechRestriction K U d (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp)
      i i (Finset.mem_singleton_self i) (Finset.mem_insert_self i {j}) (x i)
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' t x := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]

def branchLogCechDOne (U : Finset (Fin 4)) (d : InvariantDivisor) :
    BranchLogCechOne K U →ₗ[K] BranchLogCechTwo K U where
  toFun x i j k :=
    branchLogCechRestriction K U d (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)
      j i (Finset.mem_insert_self j {k}) (Finset.mem_insert_self i {j, k}) (x j k) -
    branchLogCechRestriction K U d (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)
      i i (Finset.mem_insert_self i {k}) (Finset.mem_insert_self i {j, k}) (x i k) +
    branchLogCechRestriction K U d (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)
      i i (Finset.mem_insert_self i {j}) (Finset.mem_insert_self i {j, k}) (x i j)
  map_add' x y := by
    funext i j k
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' t x := by
    funext i j k
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub, smul_add]

theorem branchLogCechDZero_toField (U : Finset (Fin 4)) (d : InvariantDivisor)
    (x : BranchLogCechZero K U) (i j : MaximalChart) :
    branchLogCechToField K U d {i, j} i (by simp) (branchLogCechDZero K U d x i j) =
      branchLogCechToField K U d {j} j (by simp) (x j) -
        branchLogCechToField K U d {i} i (by simp) (x i) := by
  simp only [branchLogCechDZero, LinearMap.coe_mk, AddHom.coe_mk, map_sub, branchLogCechToField_restrict]

theorem branchLogCechDOne_toField (U : Finset (Fin 4)) (d : InvariantDivisor)
    (x : BranchLogCechOne K U) (i j k : MaximalChart) :
    branchLogCechToField K U d {i, j, k} i (by simp) (branchLogCechDOne K U d x i j k) =
      branchLogCechToField K U d {j, k} j (by simp) (x j k) -
        branchLogCechToField K U d {i, k} i (by simp) (x i k) +
        branchLogCechToField K U d {i, j} i (by simp) (x i j) := by
  simp only [branchLogCechDOne, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add, branchLogCechToField_restrict]

theorem branchLogCechDOne_comp_zero (U : Finset (Fin 4)) (d : InvariantDivisor) (x : BranchLogCechZero K U) :
    branchLogCechDOne K U d (branchLogCechDZero K U d x) = 0 := by
  funext i j k
  apply branchLogCechToField_injective K U d {i, j, k} i (by simp)
  change branchLogCechToField K U d {i, j, k} i (by simp)
    (branchLogCechDOne K U d (branchLogCechDZero K U d x) i j k) =
      branchLogCechToField K U d {i, j, k} i (by simp) 0
  rw [branchLogCechDOne_toField, map_zero]
  simp only [branchLogCechDZero_toField]
  abel

end

end Uniruledness.AbelianCover
