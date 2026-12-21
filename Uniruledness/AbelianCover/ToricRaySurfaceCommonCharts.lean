import Uniruledness.AbelianCover.ToricRaySurfaceAffineChart

/-!
# Common affine charts on a fixed integral toric ray surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Pullback
open Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 14000000 in
/-- Every fixed integral closed surface with the support of a given
ray has the polynomial affine chart of that ray in each maximal cone. -/
theorem exists_toricRaySurfaceAffineChart_of_range (S : ToricIntegralClosedSurface K)
    (j : MaximalChart) (k : Fin 3)
    (hS : Set.range S.inclusion = rayBoundarySet K (chartFacet j k)) :
    ∃ l : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ S.toScheme,
      IsOpenImmersion l ∧
      l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫
        maximalChartInclusion K j ∧
      Set.range l = S.inclusion ⁻¹' Set.range (maximalChartInclusion K j) := by
  obtain ⟨S',l,hl,hComp,hRange,hSurface⟩ := exists_toricRaySurfaceAffineChart K j k
  letI := S.integral
  letI := S.closedImmersion
  letI := S'.integral
  letI := S'.closedImmersion
  have hEq : Set.range S'.inclusion = Set.range S.inclusion := hSurface.trans hS.symm
  obtain ⟨e,he⟩ := closedImmersion_exists_lift_of_range_subset S.inclusion S'.inclusion hEq.le
  letI : IsClosedImmersion (e ≫ S.inclusion) := he.symm ▸ inferInstanceAs (IsClosedImmersion S'.inclusion)
  letI : IsClosedImmersion e := IsClosedImmersion.of_comp e S.inclusion
  have hSurj : Function.Surjective e := fun x => by
    obtain ⟨y,hy⟩ := hEq.symm ▸ Set.mem_range_self (f := S.inclusion) x
    refine ⟨y,S.inclusion.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun f : S'.toScheme ⟶ toricScheme K => f y) he).trans hy
  letI : Surjective e := ⟨hSurj⟩
  letI : IsIso e := isIso_of_isClosedImmersion_of_surjective e
  letI : IsOpenImmersion l := hl
  refine ⟨l ≫ e,inferInstance,by rw [Category.assoc,he,hComp],?_⟩
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change S.inclusion (e (l p)) ∈ Set.range (maximalChartInclusion K j)
    have h := congrArg (fun f : S'.toScheme ⟶ toricScheme K => f (l p)) he
    rw [show S.inclusion (e (l p)) = S'.inclusion (l p) from h]
    have hMem : l p ∈ Set.range l := Set.mem_range_self p
    rw [hRange] at hMem
    exact hMem
  · intro hx
    obtain ⟨y,rfl⟩ := hSurj x
    have hy : y ∈ Set.range l := by
      rw [hRange]
      change S'.inclusion y ∈ Set.range (maximalChartInclusion K j)
      have h := congrArg (fun f : S'.toScheme ⟶ toricScheme K => f y) he
      exact h ▸ hx
    obtain ⟨p,rfl⟩ := hy
    exact ⟨p,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The open singleton face of a ray cuts out a nonempty open affine
chart of its actual integral surface. This chart is a quotient of
the singleton face coordinate ring. -/
theorem exists_toricRaySurfaceFaceChart (S : ToricIntegralClosedSurface K)
    (a : Fin 6) (hS : Set.range S.inclusion = rayBoundarySet K a) :
    ∃ (J : Ideal (ChartRing K {a}))
      (l : Spec (CommRingCat.of (ChartRing K {a} ⧸ J)) ⟶ S.toScheme),
      Nonempty (Spec (CommRingCat.of (ChartRing K {a} ⧸ J))) ∧ IsOpenImmersion l ∧
      l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
        toricFaceInclusion K (rayFanFace a) := by
  letI := S.integral
  letI := S.closedImmersion
  let f : Spec (CommRingCat.of (ChartRing K {a})) ⟶ toricScheme K :=
    toricFaceInclusion K (rayFanFace a)
  letI : IsOpenImmersion f := toricFaceInclusion_isOpenImmersion K (rayFanFace a)
  let W := pullback f S.inclusion
  let d : W ⟶ Spec (CommRingCat.of (ChartRing K {a})) := pullback.fst f S.inclusion
  let m : W ⟶ S.toScheme := pullback.snd f S.inclusion
  letI : IsClosedImmersion d := inferInstance
  letI : IsOpenImmersion m := inferInstance
  have hη : toricRayPrime K a ∈ rayBoundarySet K a := (toricRayPrime_mem_boundary_iff K a a).mpr rfl
  have hF : toricRayPrime K a ∈ Set.range f :=
    toricPoint_mem_rayFace_of_unique_boundary K _ a hη
      (fun b hne h => hne ((toricRayPrime_mem_boundary_iff K a b).mp h).symm)
  obtain ⟨x,hx⟩ := hF
  obtain ⟨y,hy⟩ := hS.symm ▸ hη
  obtain ⟨z,_,_⟩ := exists_preimage_pullback x y (hx.trans hy.symm)
  obtain ⟨J,e,he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion d)
  let l := e.inv ≫ m
  letI : Nonempty (Spec (CommRingCat.of (ChartRing K {a} ⧸ J))) := ⟨e.hom z⟩
  refine ⟨J,l,inferInstance,inferInstance,?_⟩
  rw [Category.assoc,← pullback.condition,← Category.assoc]
  change (e.inv ≫ d) ≫ f = _
  rw [he,Iso.inv_hom_id_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction from a polynomial chart of the ray surface to its
common singleton-face chart is compatible with the genuine character
restriction map of the ambient toric charts. -/
theorem toricRaySurfaceFaceChart_restriction (S : ToricIntegralClosedSurface K)
    (j : MaximalChart) (k : Fin 3)
    (J : Ideal (ChartRing K {chartFacet j k}))
    (l₀ : Spec (CommRingCat.of (ChartRing K {chartFacet j k} ⧸ J)) ⟶ S.toScheme)
    [IsOpenImmersion l₀]
    (h₀ : l₀ ≫ S.inclusion = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
      toricFaceInclusion K (rayFanFace (chartFacet j k)))
    (l₁ : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ S.toScheme)
    [IsOpenImmersion l₁]
    (h₁ : l₁ ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫
      maximalChartInclusion K j)
    (hRange : Set.range l₁ = S.inclusion ⁻¹' Set.range (maximalChartInclusion K j)) :
    ∃ (p : CommRingCat.of (MvPolynomial (Fin 2) K) ⟶
        CommRingCat.of (ChartRing K {chartFacet j k} ⧸ J)),
      IsOpenImmersion (Spec.map p) ∧ Spec.map p ≫ l₁ = l₀ ∧
      (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫ p =
        (CommRingCat.ofHom (restrictChartRing K
          (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))).toRingHom) ≫
          CommRingCat.ofHom (Ideal.Quotient.mk J) := by
  let a := chartFacet j k
  let s := rayFanFace a
  let hs : ({a} : Finset (Fin 6)) ⊆ chartFacets j :=
    Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  let f : faceScheme K {a} ⟶ faceScheme K (chartFacets j) := faceMap K hs
  let g := maximalChartInclusion K j
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let d := Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom)
  letI : IsOpenImmersion g := maximalChartInclusion_isOpenImmersion K j
  have hFace : f ≫ g = toricFaceInclusion K s := faceMap_comp_maximalChartInclusion K s j hs
  have hSub : Set.range l₀ ⊆ Set.range l₁ := by
    rintro _ ⟨x,rfl⟩
    rw [hRange]
    refine ⟨f (q x),?_⟩
    have he := congrArg (fun t : Spec (CommRingCat.of (ChartRing K {a} ⧸ J)) ⟶ toricScheme K => t x) h₀
    have hf := congrArg (fun t : faceScheme K {a} ⟶ toricScheme K => t (q x)) hFace
    exact hf.trans he.symm
  let u := IsOpenImmersion.lift l₁ l₀ hSub
  have hu : u ≫ l₁ = l₀ := IsOpenImmersion.lift_fac _ _ _
  letI : IsOpenImmersion (u ≫ l₁) := hu.symm ▸ inferInstanceAs (IsOpenImmersion l₀)
  letI : IsOpenImmersion u := IsOpenImmersion.of_comp u l₁
  let p := Spec.preimage u
  have hp : Spec.map p = u := Spec.map_preimage u
  refine ⟨p,hp.symm ▸ inferInstanceAs (IsOpenImmersion u),hp ▸ hu,?_⟩
  have hEq : u ≫ d = q ≫ f := by
    apply (cancel_mono g).mp
    rw [Category.assoc,← h₁,← Category.assoc,hu,h₀,Category.assoc,hFace]
  rw [← hp] at hEq
  change Spec.map p ≫ Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
      Spec.map (CommRingCat.ofHom (restrictChartRing K hs).toRingHom) at hEq
  rw [← Spec.map_comp,← Spec.map_comp] at hEq
  have hRing := congrArg Spec.preimage hEq
  rw [Spec.preimage_map,Spec.preimage_map] at hRing
  exact hRing

end

end Uniruledness.AbelianCover
