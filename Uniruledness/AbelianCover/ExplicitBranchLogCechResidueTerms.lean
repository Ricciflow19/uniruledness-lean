import Uniruledness.AbelianCover.ExplicitBranchFaceLogResidues
import Uniruledness.AbelianCover.ExplicitBranchLogCech
import Uniruledness.AbelianCover.ToricRegularCotangentCech
import Uniruledness.AbelianCover.ToricSectionQuotientCech

/-!
# The degreewise exact residue sequences of the explicit branch Čech complex
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchCechResidueBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev L := (toricScheme K).functionField

local instance branchCechResidueGroundAlgebra : Algebra K (L K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (L K)]

private abbrev termFace (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) : FanFace :=
  cechCommonFace J ⟨i, hi⟩

private theorem termSubset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun _ hx => mem_cechCommonRays.mp hx i hi

/-- Restrict ordinary differentials into the logarithmic module on a common affine face. -/
def branchLogCechTermRegular (U : Finset (Fin 4)) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    ToricCotangentCechSection K J →ₗ[K] BranchLogCechTerm K U J i hi := by
  let s := termFace J i hi
  let A := ChartRing K s.val
  letI : IsDomain A := chartRing_isDomain K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  exact (equationLogCotangentRegular K A (L K) (branchFaceEquations K s i (termSubset hi) U)).restrictScalars K

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Take all branch residues on one common affine face. -/
def branchLogCechTermResidue (U : Finset (Fin 4)) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    BranchLogCechTerm K U J i hi →ₗ[K]
      (∀ b : U, ToricSectionQuotientRing K (hBranchSection K b.val) J i hi) := by
  let s := termFace J i hi
  let A := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  let M := hBranchFaceLogModule K s i (termSubset hi) U
  let f := hBranchFaceLogResidue K s i (termSubset hi) U
  exact
    { toFun := fun x => f (show M from x)
      map_add' := fun x y => f.map_add (show M from x) (show M from y)
      map_smul' := fun r x => by
        have h : (show M from r • x) = algebraMap K A r • (show M from x) := by
          apply Subtype.ext
          exact (IsScalarTower.algebraMap_smul A r x.val).symm
        funext b
        change f (show M from r • x) b = r • f (show M from x) b
        rw [h, map_smul, Pi.smul_apply]
        exact IsScalarTower.algebraMap_smul A r (f (show M from x) b) }

set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechTermResidue_surjective (U : Finset (Fin 4))
    (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Function.Surjective (branchLogCechTermResidue K U J i hi) :=
  hBranchFaceLogResidue_surjective K (termFace J i hi) i (termSubset hi) U

set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechTermResidue_exact (U : Finset (Fin 4))
    (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Function.Exact (branchLogCechTermRegular K U J i hi) (branchLogCechTermResidue K U J i hi) :=
  hBranchFaceLogResidue_exact K (termFace J i hi) i (termSubset hi) U

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechTermRegular_injective (U : Finset (Fin 4))
    (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    Function.Injective (branchLogCechTermRegular K U J i hi) := by
  let s := termFace J i hi
  let A := ChartRing K s.val
  letI : IsDomain A := chartRing_isDomain K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let f := KaehlerDifferential.map K K A (L K)
  intro x y h
  have he : f x = f y := congrArg Subtype.val h
  obtain ⟨d, hd⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) f).mp he
  have hd₀ : (d : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  let b := toricFaceCotangentBasis K (termSubset hi)
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  apply mul_left_cancel₀ hd₀
  have hj := congrArg (fun z : Ω[A⁄K] => b.repr z j) hd
  simpa only [Submonoid.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul] using hj

def branchLogCechRegularZero (U : Finset (Fin 4)) :
    ToricCotangentCechZero K →ₗ[K] BranchLogCechZero K U where
  toFun x i := branchLogCechTermRegular K U {i} i (by simp) (x i)
  map_add' x y := by
    funext i
    exact (branchLogCechTermRegular K U {i} i (by simp)).map_add (x i) (y i)
  map_smul' t x := by
    funext i
    exact (branchLogCechTermRegular K U {i} i (by simp)).map_smul t (x i)

def branchLogCechResidueZero (U : Finset (Fin 4)) :
    BranchLogCechZero K U →ₗ[K] (∀ b : U, ToricSectionQuotientCechZero K (hBranchSection K b.val)) where
  toFun x b i := branchLogCechTermResidue K U {i} i (by simp) (x i) b
  map_add' x y := by
    funext b i
    exact congrFun ((branchLogCechTermResidue K U {i} i (by simp)).map_add (x i) (y i)) b
  map_smul' t x := by
    funext b i
    exact congrFun ((branchLogCechTermResidue K U {i} i (by simp)).map_smul t (x i)) b

set_option maxHeartbeats 3200000 in
theorem branchLogCechResidue_exact_zero (U : Finset (Fin 4)) :
    Function.Exact (branchLogCechRegularZero K U) (branchLogCechResidueZero K U) := by
  intro x
  constructor
  · intro hx
    have hLift (i : MaximalChart) :=
      (branchLogCechTermResidue_exact K U {i} i (by simp) (x i)).mp
        (funext fun b => congrArg (fun c : ∀ b : U, ToricSectionQuotientCechZero K (hBranchSection K b.val) =>
          c b i) hx)
    choose y hy using hLift
    exact ⟨y, funext fun i => hy i⟩
  · rintro ⟨y, rfl⟩
    funext b i
    exact congrFun ((branchLogCechTermResidue_exact K U {i} i (by simp) _).mpr ⟨y i, rfl⟩) b

def branchLogCechRegularOne (U : Finset (Fin 4)) :
    ToricCotangentCechOne K →ₗ[K] BranchLogCechOne K U where
  toFun x i j := branchLogCechTermRegular K U {i, j} i (by simp) (x i j)
  map_add' x y := by
    funext i j
    exact (branchLogCechTermRegular K U {i, j} i (by simp)).map_add (x i j) (y i j)
  map_smul' t x := by
    funext i j
    exact (branchLogCechTermRegular K U {i, j} i (by simp)).map_smul t (x i j)

def branchLogCechResidueOne (U : Finset (Fin 4)) :
    BranchLogCechOne K U →ₗ[K] (∀ b : U, ToricSectionQuotientCechOne K (hBranchSection K b.val)) where
  toFun x b i j := branchLogCechTermResidue K U {i, j} i (by simp) (x i j) b
  map_add' x y := by
    funext b i j
    exact congrFun ((branchLogCechTermResidue K U {i, j} i (by simp)).map_add (x i j) (y i j)) b
  map_smul' t x := by
    funext b i j
    exact congrFun ((branchLogCechTermResidue K U {i, j} i (by simp)).map_smul t (x i j)) b

set_option maxHeartbeats 3600000 in
theorem branchLogCechResidue_exact_one (U : Finset (Fin 4)) :
    Function.Exact (branchLogCechRegularOne K U) (branchLogCechResidueOne K U) := by
  intro x
  constructor
  · intro hx
    have hLift (i j : MaximalChart) :=
      (branchLogCechTermResidue_exact K U {i, j} i (by simp) (x i j)).mp
        (funext fun b => congrArg (fun c : ∀ b : U, ToricSectionQuotientCechOne K (hBranchSection K b.val) =>
          c b i j) hx)
    choose y hy using hLift
    exact ⟨y, funext fun i => funext fun j => hy i j⟩
  · rintro ⟨y, rfl⟩
    funext b i j
    exact congrFun ((branchLogCechTermResidue_exact K U {i, j} i (by simp) _).mpr ⟨y i j, rfl⟩) b

theorem branchLogCechRegularOne_injective (U : Finset (Fin 4)) :
    Function.Injective (branchLogCechRegularOne K U) := by
  intro x y h
  funext i j
  exact branchLogCechTermRegular_injective K U {i, j} i (by simp)
    (congrFun (congrFun (h) i) j)

def branchLogCechRegularTwo (U : Finset (Fin 4)) :
    ToricCotangentCechTwo K →ₗ[K] BranchLogCechTwo K U where
  toFun x i j k := branchLogCechTermRegular K U {i, j, k} i (by simp) (x i j k)
  map_add' x y := by
    funext i j k
    exact (branchLogCechTermRegular K U {i, j, k} i (by simp)).map_add (x i j k) (y i j k)
  map_smul' t x := by
    funext i j k
    exact (branchLogCechTermRegular K U {i, j, k} i (by simp)).map_smul t (x i j k)

def branchLogCechResidueTwo (U : Finset (Fin 4)) :
    BranchLogCechTwo K U →ₗ[K] (∀ b : U, ToricSectionQuotientCechTwo K (hBranchSection K b.val)) where
  toFun x b i j k := branchLogCechTermResidue K U {i, j, k} i (by simp) (x i j k) b
  map_add' x y := by
    funext b i j k
    exact congrFun ((branchLogCechTermResidue K U {i, j, k} i (by simp)).map_add (x i j k) (y i j k)) b
  map_smul' t x := by
    funext b i j k
    exact congrFun ((branchLogCechTermResidue K U {i, j, k} i (by simp)).map_smul t (x i j k)) b

set_option maxHeartbeats 4000000 in
theorem branchLogCechResidue_exact_two (U : Finset (Fin 4)) :
    Function.Exact (branchLogCechRegularTwo K U) (branchLogCechResidueTwo K U) := by
  intro x
  constructor
  · intro hx
    have hLift (i j k : MaximalChart) :=
      (branchLogCechTermResidue_exact K U {i, j, k} i (by simp) (x i j k)).mp
        (funext fun b => congrArg (fun c : ∀ b : U, ToricSectionQuotientCechTwo K (hBranchSection K b.val) =>
          c b i j k) hx)
    choose y hy using hLift
    exact ⟨y, funext fun i => funext fun j => funext fun k => hy i j k⟩
  · rintro ⟨y, rfl⟩
    funext b i j k
    exact congrFun ((branchLogCechTermResidue_exact K U {i, j, k} i (by simp) _).mpr ⟨y i j k, rfl⟩) b

theorem branchLogCechRegularTwo_injective (U : Finset (Fin 4)) :
    Function.Injective (branchLogCechRegularTwo K U) := by
  intro x y h
  funext i j k
  exact branchLogCechTermRegular_injective K U {i, j, k} i (by simp)
    (congrFun (congrFun (congrFun (h) i) j) k)

theorem branchLogCechResidueZero_surjective (U : Finset (Fin 4)) :
    Function.Surjective (branchLogCechResidueZero K U) := by
  intro x
  have hLift (i : MaximalChart) :=
    branchLogCechTermResidue_surjective K U {i} i (by simp) (fun b => x b i)
  choose y hy using hLift
  exact ⟨y, funext fun b => funext fun i => congrFun (hy i) b⟩

end

end Uniruledness.AbelianCover
