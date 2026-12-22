import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCharacters
import Uniruledness.AbelianCover.FractionalLogCotangentFrame
import Uniruledness.AbelianCover.ToricCanonicalChartDeterminant

/-!
# The common rational logarithmic cotangent map of the toric base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Module Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance rationalLogIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev torus : FanFace := ⟨∅, ⟨0, Finset.empty_subset _⟩⟩

local instance rationalLogGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra
local instance rationalLogDomain (s : FanFace) : IsDomain (ChartRing K s.val) := chartRing_isDomain K s.val

private abbrev torusRing := ChartRing K torus.val
private abbrev torusBasis := toricFaceCotangentBasis K
  (show torus.val ⊆ chartFacets (0 : MaximalChart) from Finset.empty_subset _)

/-- Extend the common affine logarithmic map from the dense torus to
the toric function field. -/
def toricRationalLogCotangent : Ω[F K⁄K] →ₗ[F K] (Fin 3 → F K) := by
  letI := branchLogFaceAlgebra K torus
  letI := branchLogFaceScalarTower K torus
  letI := branchLogFaceIsFractionRing K torus
  exact (fractionCotangentBasis K (torusRing K) (F K) (torusBasis K)).constr (F K)
    (fun j k => branchLogFaceFieldMap K torus (toricStandardLogCotangent K torus.val (torusBasis K j) k))

set_option backward.isDefEq.respectTransparency false in
private theorem toricRationalLogCotangent_onTorus (x : Ω[torusRing K⁄K]) :
    letI := branchLogFaceAlgebra K torus
    letI := branchLogFaceScalarTower K torus
    toricRationalLogCotangent K (KaehlerDifferential.map K K (torusRing K) (F K) x) =
      fun j => branchLogFaceFieldMap K torus (toricStandardLogCotangent K torus.val x j) := by
  let A := torusRing K
  letI := branchLogFaceAlgebra K torus
  letI := branchLogFaceScalarTower K torus
  letI := branchLogFaceIsFractionRing K torus
  let b := torusBasis K
  let p := KaehlerDifferential.map K K A (F K)
  let q : (Fin 3 → A) →ₗ[A] (Fin 3 → F K) :=
    LinearMap.pi fun j => (Algebra.linearMap A (F K)).comp (LinearMap.proj j)
  have h : ((toricRationalLogCotangent K).restrictScalars A).comp p =
      q.comp (toricStandardLogCotangent K torus.val) := by
    apply b.ext
    intro i
    change toricRationalLogCotangent K (p (b i)) = _
    rw [← fractionCotangentBasis_apply K A (F K) b i]
    exact (fractionCotangentBasis K A (F K) b).constr_basis (F K) _ i
  exact LinearMap.congr_fun h x

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational logarithmic map reads the same coefficients on every
affine face, using the actual ring map to the common field. -/
theorem toricRationalLogCotangent_onFace (s : FanFace) (x : Ω[ChartRing K s.val⁄K]) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceScalarTower K s
    toricRationalLogCotangent K (KaehlerDifferential.map K K (ChartRing K s.val) (F K) x) =
      fun j => branchLogFaceFieldMap K s (toricStandardLogCotangent K s.val x j) := by
  let A := ChartRing K s.val
  let T := torusRing K
  let h : torus.val ⊆ s.val := Finset.empty_subset _
  let f := restrictChartRing K h
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceAlgebra K torus
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceScalarTower K torus
  letI : Algebra A T := f.toRingHom.toAlgebra
  letI : IsScalarTower K A T := IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  have hf (r : A) : branchLogFaceFieldMap K torus (f r) = branchLogFaceFieldMap K s r :=
    RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K torus s h) r
  letI : IsScalarTower A T (F K) := IsScalarTower.of_algebraMap_eq (fun r => (hf r).symm)
  rw [← kaehlerDifferential_map_tower K A T (F K), toricRationalLogCotangent_onTorus]
  funext j
  have hLog : toricStandardLogCotangent K torus.val (KaehlerDifferential.map K K A T x) j =
      f (toricStandardLogCotangent K s.val x j) := by
    fin_cases j
    · exact toricRayCotangent_map K h 0 x
    · exact toricRayCotangent_map K h 2 x
    · exact toricRayCotangent_map K h 3 x
  rw [hLog, hf]

end

end Uniruledness.AbelianCover
