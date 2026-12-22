import Uniruledness.AbelianCover.ToricBoundaryCurveStrata

/-!
# Actual polynomial affine charts on the toric ray surfaces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev Chart (i : MaximalChart) := ChartRing K (chartFacets i)
private abbrev Plane := MvPolynomial (Fin 2) K

/-- A chart coordinate change taking the selected ray equation to
the distinguished polynomial variable. -/
def rayChartPolynomialEquiv (i : MaximalChart) (k : Fin 3) :
    Chart K i ≃ₐ[K] Polynomial (Plane K) :=
  ((maximalChartRingEquiv K i).trans
    (MvPolynomial.renameEquiv K (Equiv.swap k 0))).trans (MvPolynomial.finSuccEquiv K 2)

theorem rayChartPolynomialEquiv_rayEquation (i : MaximalChart) (k : Fin 3) :
    rayChartPolynomialEquiv K i k (rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _)
      (chartFacet i k)) = Polynomial.X := by
  simp only [rayChartPolynomialEquiv,AlgEquiv.trans_apply,maximalChartRingEquiv_rayEquation]
  change MvPolynomial.finSuccEquiv K 2 (MvPolynomial.rename (Equiv.swap k 0)
    (MvPolynomial.X k)) = _
  rw [MvPolynomial.rename_X,Equiv.swap_apply_left,MvPolynomial.finSuccEquiv_X_zero]

/-- The polynomial affine plane cut out by the selected ray equation
as a genuine closed affine subscheme of the maximal chart. -/
def rayChartPlaneRingMap (i : MaximalChart) (k : Fin 3) : Chart K i →ₐ[K] Plane K :=
  ((Polynomial.aeval (0 : Plane K)).restrictScalars K).comp (rayChartPolynomialEquiv K i k).toAlgHom

theorem rayChartPlaneRingMap_surjective (i : MaximalChart) (k : Fin 3) :
    Function.Surjective (rayChartPlaneRingMap K i k) := by
  intro a
  refine ⟨(rayChartPolynomialEquiv K i k).symm (Polynomial.C a),?_⟩
  simp [rayChartPlaneRingMap]

/-- The affine plane inclusion is cut out by exactly the ray equation. -/
theorem rayChartPlaneRingMap_ker (i : MaximalChart) (k : Fin 3) :
    RingHom.ker (rayChartPlaneRingMap K i k).toRingHom =
      Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)} := by
  let E := rayChartPolynomialEquiv K i k
  let z := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)
  have hE : E z = Polynomial.X := rayChartPolynomialEquiv_rayEquation K i k
  change (RingHom.ker (Polynomial.evalRingHom (0 : Plane K))).comap E.toRingHom = Ideal.span {z}
  rw [Polynomial.ker_evalRingHom,map_zero,sub_zero,← hE]
  have hMap : Ideal.map E.toRingHom (Ideal.span {z}) = Ideal.span {E z} := by
    rw [Ideal.map_span,Set.image_singleton]
    rfl
  rw [← hMap,Ideal.comap_map_of_bijective E.toRingHom E.bijective]

/-- The generic point of an actual affine ray chart maps to the prime
point of the original ray boundary. -/
theorem rayChartPlane_genericImage (i : MaximalChart) (k : Fin 3) :
    Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K i k).toRingHom)
      (genericPoint (Spec (CommRingCat.of (Plane K)))) =
      chartRayPrime K i (chartFacet i k) (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩) := by
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  change Ideal.comap (rayChartPlaneRingMap K i k).toRingHom ⊥ = _
  rw [← RingHom.ker_eq_comap_bot,rayChartPlaneRingMap_ker]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ray surface is a proper integral closed surface with a
polynomial affine plane chart in every maximal chart containing its ray.
Its complete support is the actual ray boundary. -/
theorem exists_toricRaySurfaceAffineChart (i : MaximalChart) (k : Fin 3) :
    ∃ (S : ToricIntegralClosedSurface K) (l : Spec (CommRingCat.of (Plane K)) ⟶ S.toScheme),
      IsOpenImmersion l ∧
      l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K i k).toRingHom) ≫
        maximalChartInclusion K i ∧
      Set.range l = S.inclusion ⁻¹' Set.range (maximalChartInclusion K i) ∧
      Set.range S.inclusion = rayBoundarySet K (chartFacet i k) := by
  let j : Spec (CommRingCat.of (Chart K i)) ⟶ toricScheme K := maximalChartInclusion K i
  letI : IsOpenImmersion j := maximalChartInclusion_isOpenImmersion K i
  let r := rayChartPlaneRingMap K i k
  let d := Spec.map (CommRingCat.ofHom r.toRingHom)
  have hj : j ≫ toricStructureMap K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Chart K i))) :=
    maximalChartInclusion_comp_structureMap K i
  have hTr : Algebra.trdeg K (Plane K) = (2 : Cardinal.{u}) := by
    rw [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin]
    norm_num
  obtain ⟨S,l,hl,hComp,hRange⟩ := exists_toricSurfaceOpenChartCompletion_overGround K j hj r
    (rayChartPlaneRingMap_surjective K i k) hTr
  letI := S.integral
  letI := S.closedImmersion
  letI : IsOpenImmersion l := hl
  letI : Nonempty (Spec (CommRingCat.of (Plane K))) := ⟨genericPoint (Spec (CommRingCat.of (Plane K)))⟩
  letI : IsDominant l := ⟨l.isOpenEmbedding.isOpen_range.dense
    ⟨l (genericPoint (Spec (CommRingCat.of (Plane K)))),Set.mem_range_self _⟩⟩
  have hGeneric : S.inclusion (genericPoint S.toScheme) = toricRayPrime K (chartFacet i k) := by
    rw [← dominant_genericPoint_eq l]
    have h := congrArg (fun f : Spec (CommRingCat.of (Plane K)) ⟶ toricScheme K =>
      f (genericPoint (Spec (CommRingCat.of (Plane K))))) hComp
    change S.inclusion (l (genericPoint (Spec (CommRingCat.of (Plane K))))) =
      j (d (genericPoint (Spec (CommRingCat.of (Plane K))))) at h
    rw [rayChartPlane_genericImage] at h
    exact h.trans (toricRayPrime_eq_image K i (chartFacet i k)
      (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)).symm
  refine ⟨S,l,hl,hComp,hRange,?_⟩
  rw [closedImmersion_range_eq_genericClosure S.inclusion,hGeneric,toricRayPrime_closure]

end

end Uniruledness.AbelianCover
