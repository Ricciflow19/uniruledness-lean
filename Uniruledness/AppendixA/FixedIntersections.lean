import Mathlib.LinearAlgebra.Dimension.Finrank
import Uniruledness.AppendixA.BoundaryIntersections

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

variable (R : Type u) [CommRing R]

/-- The coefficient-ring point at the origin of a maximal toric chart. -/
noncomputable def maximalChartOriginEvaluation (i : MaximalChart) : ChartRing R (chartFacets i) →ₐ[R] R :=
  (MvPolynomial.aeval (fun _ : Fin 3 => (0 : R))).comp (maximalChartRingEquiv R i).toAlgHom

private theorem originEvaluation_surjective (i : MaximalChart) : Function.Surjective (maximalChartOriginEvaluation R i) := by
  intro r
  exact ⟨algebraMap R _ r, (maximalChartOriginEvaluation R i).commutes r⟩

private theorem originEvaluation_ker (i : MaximalChart) :
    RingHom.ker (maximalChartOriginEvaluation R i).toRingHom = boundaryChartIdeal R (chartFacets i) i := by
  classical
  let e := maximalChartRingEquiv R i
  let φ : MvPolynomial (Fin 3) R →ₐ[R] R := MvPolynomial.aeval fun _ => 0
  have hΦ : (RingHom.ker φ.toRingHom) = Ideal.span (MvPolynomial.X '' (Set.univ : Set (Fin 3))) := by
    rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem]
    simp only [Set.compl_univ, Set.mem_empty_iff_false, ite_false]
    ext p
    simp [φ, MvPolynomial.algebraMap_eq]
  have hU : chartFacet i ⁻¹' (chartFacets i : Set (Fin 6)) = Set.univ := by
    ext k
    exact iff_true_intro (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  have hmap := boundaryChartIdeal_map R (chartFacets i) i Finset.Subset.rfl
  rw [hU] at hmap
  change (RingHom.ker φ.toRingHom).comap e.toRingHom = _
  rw [hΦ, ← hmap, Ideal.comap_map_of_bijective e.toRingHom (show Function.Bijective e.toRingHom from e.bijective)]

private theorem maximalChart_subset_iff (i j : MaximalChart) : chartFacets i ⊆ chartFacets j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

theorem chartFacets_card (i : MaximalChart) : (chartFacets i).card = 3 := by
  fin_cases i <;> decide

private theorem maximalIntersection_snd_isIso (i : MaximalChart) :
    IsIso (pullback.snd (maximalChartInclusion R i) (boundaryIntersectionInclusion R (chartFacets i))) := by
  let f := maximalChartInclusion R i
  let g := boundaryIntersectionInclusion R (chartFacets i)
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R i
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  change Set.range (pullback.snd f g) = Set.univ
  rw [Scheme.Pullback.range_snd]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, y, hy⟩ := maximalCharts_jointlySurjective R (g x)
  have hx : ∀ a ∈ chartFacets i, g x ∈ rayBoundarySet R a := by
    have h := boundaryIntersectionInclusion_range R (chartFacets i)
    exact (Set.ext_iff.mp h _).mp ⟨x, rfl⟩
  have hj : chartFacets i ⊆ chartFacets j := by
    intro a ha
    by_contra hab
    have hmem := (maximalChartInclusion_mem_rayBoundarySet_iff R a j y).mp (by rw [hy]; exact hx a ha)
    rw [chartRayZero_eq_empty_of_notMem R (Finset.Subset.rfl : chartFacets j ⊆ _) hab] at hmem
    exact hmem
  obtain rfl := (maximalChart_subset_iff i j).mp hj
  exact ⟨y, hy⟩

/-- The intersection of the three boundary rays is the origin of the
maximal affine chart, as a scheme over the coefficient ring. -/
theorem maximalBoundaryIntersection_spec_with_origin [IsDomain R] (i : MaximalChart) :
    ∃ e : boundaryIntersection R (chartFacets i) ≅ Spec (CommRingCat.of R),
      boundaryIntersectionInclusion R (chartFacets i) ≫ toricStructureMap R = e.hom ∧
      e.inv ≫ boundaryIntersectionInclusion R (chartFacets i) =
        Spec.map (CommRingCat.ofHom (maximalChartOriginEvaluation R i).toRingHom) ≫ maximalChartInclusion R i := by
  let A := ChartRing R (chartFacets i)
  let φ := maximalChartOriginEvaluation R i
  let J : Ideal A := RingHom.ker φ.toRingHom
  let f := maximalChartInclusion R i
  let g := boundaryIntersectionInclusion R (chartFacets i)
  let p := pullback.fst f g
  let q := pullback.snd f g
  let _ : IsIso q := maximalIntersection_snd_isIso R i
  obtain ⟨c, hc⟩ := boundaryIntersection_pullback_chart R (chartFacets i) i
  have hJ : J = boundaryChartIdeal R (chartFacets i) i := originEvaluation_ker R i
  let d : (A ⧸ J) ≃ₐ[R] R := Ideal.quotientKerAlgEquivOfSurjective (originEvaluation_surjective R i)
  let dS : Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of (A ⧸ J)) :=
    Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op
  have hc' : ∃ b : pullback f g ≅ Spec (CommRingCat.of (A ⧸ J)),
      p = b.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
    rw [hJ]
    exact ⟨c, hc⟩
  obtain ⟨b, hb⟩ := hc'
  let m : Spec (CommRingCat.of (A ⧸ J)) ⟶ faceScheme R (chartFacets i) :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  have hm : m ≫ faceStructureMap R (chartFacets i) = dS.inv := by
    have h : (Ideal.Quotient.mk J).comp (algebraMap R A) = d.symm.toRingHom :=
      RingHom.ext fun r => (d.symm.commutes r).symm
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) = Spec.map (CommRingCat.ofHom d.symm.toRingHom)
    exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.ofHom_comp _ _)).symm.trans
      (congrArg (fun k : R →+* (A ⧸ J) => Spec.map (CommRingCat.ofHom k)) h))
  let e := (asIso q).symm ≪≫ b ≪≫ dS.symm
  have hq : q ≫ g ≫ toricStructureMap R = b.hom ≫ dS.inv := by
    calc
      _ = p ≫ f ≫ toricStructureMap R := by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (fun k => k ≫ toricStructureMap R) pullback.condition.symm
      _ = _ := by
        rw [maximalChartInclusion_comp_structureMap]
        have hb' : p = b.hom ≫ m := hb
        exact (congrArg (fun k : pullback f g ⟶ faceScheme R (chartFacets i) =>
          k ≫ faceStructureMap R (chartFacets i)) hb').trans
          ((Category.assoc b.hom m _).trans (congrArg (fun k => b.hom ≫ k) hm))
  have hGround : g ≫ toricStructureMap R = e.hom := by
    change g ≫ toricStructureMap R = inv q ≫ b.hom ≫ dS.inv
    rw [← hq, IsIso.inv_hom_id_assoc]
  have hOrigin : dS.hom ≫ m = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    change Spec.map (CommRingCat.ofHom d.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  refine ⟨e, hGround, ?_⟩
  have hb' : pullback.fst f g = b.hom ≫ m := hb
  change dS.hom ≫ b.inv ≫ q ≫ g = _
  rw [← pullback.condition, hb']
  simp only [Category.assoc, b.inv_hom_id_assoc]
  rw [← Category.assoc, hOrigin]
  rfl

/-- The intersection of the three boundary rays of a maximal cone is one point over the base. -/
theorem maximalBoundaryIntersection_spec [IsDomain R] (i : MaximalChart) :
    ∃ e : boundaryIntersection R (chartFacets i) ≅ Spec (CommRingCat.of R),
      boundaryIntersectionInclusion R (chartFacets i) ≫ toricStructureMap R = e.hom := by
  obtain ⟨e, hGround, _⟩ := maximalBoundaryIntersection_spec_with_origin R i
  exact ⟨e, hGround⟩

theorem boundaryIntersection_spec_of_chartFacets_eq [IsDomain R] {A : Finset (Fin 6)} (i : MaximalChart)
    (h : chartFacets i = A) :
    ∃ e : boundaryIntersection R A ≅ Spec (CommRingCat.of R),
      boundaryIntersectionInclusion R A ≫ toricStructureMap R = e.hom := by
  subst A
  exact maximalBoundaryIntersection_spec R i

variable {K : Type u} [Field K]

/-- Each maximal-cone intersection has coordinate-ring length one over the base field. -/
theorem maximalBoundaryIntersection_length_one (i : MaximalChart) :
    Module.finrank K (ChartRing K (chartFacets i) ⧸ boundaryChartIdeal K (chartFacets i) i) = 1 := by
  rw [← originEvaluation_ker K i]
  exact (Ideal.quotientKerAlgEquivOfSurjective (originEvaluation_surjective K i)).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self K)

/-- The normalized intersection of the paper is the maximal chart with rays 2, 3, and 5. -/
theorem normalizationBoundaryIntersection_spec :
    ∃ e : boundaryIntersection K ({2, 3, 5} : Finset (Fin 6)) ≅ Spec (CommRingCat.of K),
      boundaryIntersectionInclusion K {2, 3, 5} ≫ toricStructureMap K = e.hom := by
  have h : chartFacets 0 = ({2, 3, 5} : Finset (Fin 6)) := by decide
  exact boundaryIntersection_spec_of_chartFacets_eq K 0 h

theorem normalizationBoundaryIntersection_length_one :
    Module.finrank K (ChartRing K (chartFacets 0) ⧸ boundaryChartIdeal K {2, 3, 5} 0) = 1 := by
  have h : chartFacets 0 = ({2, 3, 5} : Finset (Fin 6)) := by decide
  exact h ▸ maximalBoundaryIntersection_length_one (K := K) 0

end Uniruledness.AppendixA
