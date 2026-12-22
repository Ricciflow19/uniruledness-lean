import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Uniruledness.AppendixA.ToricVertexLocalizations

/-!
# The projective spectrum and its vertex cover

The homogeneous edge relations imply that the vertex opens already
cover the projective spectrum. Each such open has the ring of the
corresponding maximal toric chart.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R]

/-- The designated degree-one coordinates generate over the degree-zero ring. -/
theorem toricHomogeneousMonomials_generate :
    Algebra.adjoin (toricHomogeneousGrading R 0) (Set.range (toricHomogeneousMonomial R)) = ⊤ := by
  let S := Algebra.adjoin (toricHomogeneousGrading R 0) (Set.range (toricHomogeneousMonomial R))
  have hMonomial (e : toricHomogeneousMonoid) :
      (AddMonoidAlgebra.single e 1 : ToricHomogeneousRing R) ∈ S := by
    refine AddSubmonoid.closure_induction (s := Set.range toricHomogeneousGenerator)
      (motive := fun m hm => (AddMonoidAlgebra.single (⟨m, hm⟩ : toricHomogeneousMonoid) 1 :
        ToricHomogeneousRing R) ∈ S) ?_ ?_ ?_ e.property
    · rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    · change (1 : ToricHomogeneousRing R) ∈ S
      exact S.one_mem
    · intro a b ha hb hA hB
      have h := S.mul_mem hA hB
      rw [AddMonoidAlgebra.single_mul_single, one_mul] at h
      exact h
  have hAll (p : ToricHomogeneousRing R) : p ∈ S := by
    induction p using AddMonoidAlgebra.induction_on with
    | of e => exact hMonomial e
    | add a b ha hb => exact S.add_mem ha hb
    | smul r p hp =>
        rw [Algebra.smul_def]
        exact S.mul_mem (S.algebraMap_mem (toricHomogeneousConstant R r)) hp
  exact top_unique (fun p _ => hAll p)

/-- The projective spectrum of the degree-one coordinate ring. -/
noncomputable def toricProjectiveModel : Scheme.{u} :=
  Proj (toricHomogeneousGrading R)

private theorem toricProjectiveVertex_basicOpen_cover :
    ⨆ i : MaximalChart, Proj.basicOpen (toricHomogeneousGrading R)
      (toricHomogeneousMonomial R (Sum.inl i)) = ⊤ := by
  have hCover := Proj.iSup_basicOpen_eq_top' (toricHomogeneousGrading R)
    (toricHomogeneousMonomial R) (fun i => ⟨1, toricHomogeneousMonomial_mem_gradeOne R i⟩)
    (toricHomogeneousMonomials_generate R)
  apply top_unique
  rw [← hCover]
  apply iSup_le
  intro j
  cases j with
  | inl i => exact le_iSup (fun i : MaximalChart => Proj.basicOpen (toricHomogeneousGrading R)
      (toricHomogeneousMonomial R (Sum.inl i))) i
  | inr j =>
      obtain ⟨i, r⟩ := j
      rw [← Proj.basicOpen_pow (toricHomogeneousGrading R)
        (toricHomogeneousMonomial R (Sum.inr (i, r))) (chartEdgeLength i r) (chartEdgeLength_pos i r),
        toricHomogeneousMonomial_edge, Proj.basicOpen_mul]
      exact inf_le_right.trans (le_iSup (fun j : MaximalChart =>
        Proj.basicOpen (toricHomogeneousGrading R)
          (toricHomogeneousMonomial R (Sum.inl j))) (chartEdgeNeighbor i r))

/-- The affine toric chart parametrizes the vertex standard open. -/
noncomputable def toricProjectiveVertexChart (i : MaximalChart) :
    faceScheme R (chartFacets i) ⟶ toricProjectiveModel R :=
  (Scheme.Spec.mapIso (toricVertexAwayRingEquiv R i).toCommRingCatIso.op).hom ≫
    Proj.awayι (toricHomogeneousGrading R) (toricHomogeneousMonomial R (Sum.inl i))
      (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) (by decide)

set_option backward.isDefEq.respectTransparency false in
instance toricProjectiveVertexChart_isOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (toricProjectiveVertexChart R i) := by
  let e : faceScheme R (chartFacets i) ≅ Spec (CommRingCat.of (ToricVertexAway R i)) :=
    Scheme.Spec.mapIso (toricVertexAwayRingEquiv R i).toCommRingCatIso.op
  let p : Spec (CommRingCat.of (ToricVertexAway R i)) ⟶ toricProjectiveModel R :=
    Proj.awayι (toricHomogeneousGrading R) (toricHomogeneousMonomial R (Sum.inl i))
      (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) (by decide)
  let _ : IsOpenImmersion p := by
    dsimp only [p]
    infer_instance
  change IsOpenImmersion (e.hom ≫ p)
  exact IsOpenImmersion.comp _ _

set_option backward.isDefEq.respectTransparency false in
theorem toricProjectiveVertexChart_opensRange (i : MaximalChart) :
    (toricProjectiveVertexChart R i).opensRange =
      Proj.basicOpen (toricHomogeneousGrading R) (toricHomogeneousMonomial R (Sum.inl i)) := by
  unfold toricProjectiveVertexChart
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

theorem toricProjectiveVertexCharts_jointlySurjective (x : toricProjectiveModel R) :
    ∃ (i : MaximalChart) (y : faceScheme R (chartFacets i)), toricProjectiveVertexChart R i y = x := by
  have hx : x ∈ ⨆ i : MaximalChart, Proj.basicOpen (toricHomogeneousGrading R)
      (toricHomogeneousMonomial R (Sum.inl i)) := by
    rw [toricProjectiveVertex_basicOpen_cover]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  rw [← toricProjectiveVertexChart_opensRange R i] at hi
  exact ⟨i, hi⟩

/-- The eight affine vertex charts cover the projective spectrum. -/
noncomputable def toricProjectiveVertexCover : (toricProjectiveModel R).OpenCover where
  I₀ := MaximalChart
  X i := faceScheme R (chartFacets i)
  f := toricProjectiveVertexChart R
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨toricProjectiveVertexCharts_jointlySurjective R, toricProjectiveVertexChart_isOpenImmersion R⟩

end Uniruledness.AppendixA
