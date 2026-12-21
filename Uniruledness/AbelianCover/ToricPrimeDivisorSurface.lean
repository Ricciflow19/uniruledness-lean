import Uniruledness.AbelianCover.FiniteTypeDomainPrimeDivisorDimension
import Uniruledness.AbelianCover.ToricPolynomialChartOverGround

/-!
# Every codimension-one point of the actual toric threefold is a surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance primeSurfaceIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance primeSurfaceProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance primeSurfaceNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

private abbrev A := Polynomial (MvPolynomial (Fin 2) K)

private theorem cylinder_trdeg_three : Algebra.trdeg K (A K) = (3 : Cardinal.{u}) := by
  rw [trdeg_polynomial_overField,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin]
  norm_num

/-- Every point of the toric scheme is represented on a polynomial
threefold chart. -/
theorem toricPolynomialCylinderChart_jointlySurjective (y : toricScheme K) :
    ∃ (i : MaximalChart) (p : Spec (CommRingCat.of (A K))), toricPolynomialCylinderChart K i p = y := by
  obtain ⟨i,q,hq⟩ := maximalCharts_jointlySurjective K y
  have hy : y ∈ Set.range (toricPolynomialCylinderChart K i) := by
    rw [toricPolynomialCylinderChart_range]
    exact ⟨q,hq⟩
  obtain ⟨p,hp⟩ := hy
  exact ⟨i,p,hp⟩

/-- Every point in the actual toric threefold has codimension at most
three. -/
theorem toricPoint_coheight_le_three (y : toricScheme K) : coheight y ≤ 3 := by
  obtain ⟨i,p,rfl⟩ := toricPolynomialCylinderChart_jointlySurjective K y
  rw [coheight_eq_of_isOpenImmersion]
  exact finiteTypeDomain_point_coheight_le_trdeg K (A K) 3 (cylinder_trdeg_three K) p

/-- Closed points of the toric threefold have codimension three. -/
theorem toricPoint_closed_coheight_three (y : toricScheme K) (hy : IsClosed ({y} : Set (toricScheme K))) :
    coheight y = 3 := by
  obtain ⟨i,p,rfl⟩ := toricPolynomialCylinderChart_jointlySurjective K y
  let j := toricPolynomialCylinderChart K i
  have hPre : j ⁻¹' {j p} = ({p} : Set (Spec (CommRingCat.of (A K)))) := by
    ext q
    exact j.isOpenEmbedding.injective.eq_iff
  have hp : IsClosed ({p} : Set (Spec (CommRingCat.of (A K)))) := hPre ▸ hy.preimage j.continuous
  rw [coheight_eq_of_isOpenImmersion]
  exact finiteTypeDomain_closedPoint_coheight_eq_trdeg K (A K) 3 (cylinder_trdeg_three K) p hp

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every codimension-one point is the generic image of a genuine
integral closed surface whose ground-field transcendence degree is two. -/
theorem exists_toricPrimeDivisorSurface (y : toricScheme K) (hy : coheight y = 1) :
    ∃ S : ToricIntegralClosedSurface K,
      letI := S.integral
      S.inclusion (genericPoint S.toScheme) = y := by
  obtain ⟨i,p,rfl⟩ := toricPolynomialCylinderChart_jointlySurjective K y
  let j := toricPolynomialCylinderChart K i
  letI : p.asIdeal.IsPrime := p.isPrime
  have hp : p.asIdeal.height = 1 :=
    (idealHeight_eq_coheight _ p).trans ((coheight_eq_of_isOpenImmersion j).symm.trans hy)
  let B := A K ⧸ p.asIdeal
  have hDim : Algebra.trdeg K B = (2 : Cardinal.{u}) :=
    finiteTypeFactorialDomain_heightOne_quotient_trdeg_two K (A K) (cylinder_trdeg_three K) p.asIdeal hp
  obtain ⟨S,l,hL,hComp,hRange⟩ := exists_toricSurfaceOpenChartCompletion_overGround K j
    (toricPolynomialCylinderChart_ground K i) (Ideal.Quotient.mkₐ K p.asIdeal)
    Ideal.Quotient.mk_surjective hDim
  letI := S.integral
  letI : IsOpenImmersion l := hL
  letI : IsDominant l := ⟨l.isOpenEmbedding.isOpen_range.dense
    ⟨l (genericPoint (Spec (CommRingCat.of B))),Set.mem_range_self _⟩⟩
  refine ⟨S,?_⟩
  rw [← dominant_genericPoint_eq l]
  have h := congrArg (fun f : Spec (CommRingCat.of B) ⟶ toricScheme K =>
    f (genericPoint (Spec (CommRingCat.of B)))) hComp
  change S.inclusion (l (genericPoint (Spec (CommRingCat.of B)))) =
    j (affinePrimeQuotientInclusion p (genericPoint (Spec (CommRingCat.of B)))) at h
  rwa [affinePrimeQuotientInclusion_genericPoint] at h

/-- A chosen actual integral closed surface for every prime divisor
point. -/
def toricPrimeDivisorSurface (y : toricScheme K) (hy : coheight y = 1) : ToricIntegralClosedSurface K :=
  (exists_toricPrimeDivisorSurface K y hy).choose

theorem toricPrimeDivisorSurface_generic (y : toricScheme K) (hy : coheight y = 1) :
    let S := toricPrimeDivisorSurface K y hy
    letI := S.integral
    S.inclusion (genericPoint S.toScheme) = y :=
  (exists_toricPrimeDivisorSurface K y hy).choose_spec

end

end Uniruledness.AbelianCover
