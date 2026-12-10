import Uniruledness.AbelianCover.AffinePrincipalQuotientIdeal
import Uniruledness.AbelianCover.ClosedSubschemeIdealLocalComparison
import Uniruledness.AbelianCover.NormalizationBoundaryAffineQuotient
import Uniruledness.AbelianCover.PullbackSquareIdealScalars
import Uniruledness.AbelianCover.ToricRayIdealChartFrames

/-!
# The defining ideal module of the pulled-back toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationIdealPullbackBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationIdealPullbackChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the actual normalization, the ideal module of a toric ray
boundary preimage is the pullback of the base boundary ideal module. -/
theorem hBranchNormalization_boundaryIdealPullback (a : Fin 6)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    let p := toricKummerCoverMap K (hBranchRatio K)
    let I := rayBoundaryIdeal K a
    Nonempty (closedSubschemeIdealModule (I.comap p) ≅
      (Scheme.Modules.pullback p).obj (closedSubschemeIdealModule I)) := by
  let X := toricScheme K
  let Z := toricKummerCover K (hBranchRatio K)
  let p := toricKummerCoverMap K (hBranchRatio K)
  let I := rayBoundaryIdeal K a
  let J := I.comap p
  let M := closedSubschemeIdealModule I
  let N := (Scheme.Modules.pullback p).obj M
  let q : M ⟶ structureModule X := kernel.ι (pushforwardUnitMap I.subschemeι)
  let μ : N ⟶ structureModule Z := (Scheme.Modules.pullback p).map q ≫ (pullbackStructureModuleIso p).hom
  choose v hOpen hRange hProj E hE using fun i : MaximalChart =>
    hBranchNormalization_boundaryAffineQuotientWithProjection K i a hζ
  let C : Z.OpenCover :=
    { I₀ := MaximalChart
      X := fun i => Spec (CommRingCat.of (BranchAlgebra (hBranchChartSections K i)))
      f := v
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x => ?_, hOpen⟩
        obtain ⟨i, y, hy⟩ := maximalCharts_jointlySurjective K (p x)
        have hx : x ∈ Set.range (v i) := by
          rw [hRange i]
          exact ⟨y, hy⟩
        obtain ⟨z, hz⟩ := hx
        exact ⟨i, z, hz⟩ }
  refine ⟨(closedSubschemeIdealIsoOfOpenCover C J μ ?_).symm⟩
  intro i
  let A := ChartRing K (chartFacets i)
  let B := BranchAlgebra (hBranchChartSections K i)
  let R := CommRingCat.of B
  let T := Spec R
  letI : IsAffine T := inferInstanceAs (IsAffine (Spec R))
  let f := maximalChartInclusion K i
  let j := v i
  letI : IsOpenImmersion j := hOpen i
  let b := rayBoundaryInclusion K a
  let c : CommRingCat.of A ⟶ R := CommRingCat.ofHom (algebraMap A B)
  let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let s := algebraMap A B r
  let Tideal := J.comap j
  let d := pullback.fst p b
  letI : IsClosedImmersion b := rayBoundaryInclusion_isClosedImmersion K a
  letI : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (pullback.fst p b))
  have hd : d.ker = J := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
    change I.subschemeι.ker.comap p = _
    rw [Scheme.IdealSheafData.ker_subschemeι]
  have hTideal : Tideal = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      ((Ideal.span ({r} : Set A)).map (algebraMap A B))))).ker := by
    change J.comap j = _
    rw [← hd, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion d j,
      ← Scheme.Hom.ker_comp_of_isIso (E i).hom, hE i]
  let sΓ : Γ(T, ⊤) := (Scheme.ΓSpecIso R).inv s
  have hI : (Ideal.span ({r} : Set A)).map (algebraMap A B) = Ideal.span ({s} : Set B) :=
    toricBoundaryAffinePullback_ideal K i a c
  have hS : Tideal.ideal ⟨⊤, isAffineOpen_top T⟩ = Ideal.span {sΓ} := by
    rw [hTideal, hI]
    exact affinePrincipalQuotient_topIdeal R s
  letI : Nontrivial B := (branchAlgebraCoordinates (hBranchChartSections K i)).symm.injective.nontrivial
  letI : Nonempty T := inferInstanceAs (Nonempty (Spec R))
  letI : IsIntegral T := isIntegral_of_isOpenImmersion j
  have hs : s ≠ 0 := by
    intro h
    have hinj := hBranchChart_rayEquation_mul_injective K i a
    have hm : (1 : B) * s = 0 * s := by simp [h]
    exact one_ne_zero (hinj hm)
  have hsΓ : sΓ ≠ 0 := by
    intro h
    exact hs ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
      (by simpa only [map_zero] using h))
  let D := closedSubschemePrincipalIdealOpenFrame j J sΓ hS hsΓ
  let D₀ := toricRayIdealChartFrames K a i
  let G := Scheme.Modules.restrictFunctor j
  let w := Scheme.Modules.restrictUnitIso j
  let qJ := kernel.ι (pushforwardUnitMap J.subschemeι)
  obtain ⟨F, hF⟩ := pullbackSquare_structureMap_scalar_associated j p f (Spec.map c) (hProj i) q D₀
  have h₀ := toricRayIdealChartFrames_scalar K a i
  have h₁ := closedSubschemePrincipalIdealOpenFrame_scalar j J sΓ hS hsΓ
  have hApp : (Spec.map c).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) = sΓ :=
    (congrArg (fun t : CommRingCat.of A ⟶ Γ(T, ⊤) => t r) (Scheme.ΓSpecIso_inv_naturality c)).symm
  rw [h₀] at hF
  let u := structureModuleHomScalar T (F.inv ≫ G.map μ ≫ w.hom)
  have hF' : Associated ((Spec.map c).appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)) u := hF
  have hAligned : Associated (structureModuleHomScalar T (D.inv ≫ G.map qJ ≫ w.hom)) u :=
    Eq.mp (congrArg (fun x : Γ(T, ⊤) => Associated x u) (hApp.trans h₁.symm)) hF'
  obtain ⟨dI, hdI⟩ := structureModuleMaps_isoOf_associated
    (G.map μ ≫ w.hom) (G.map qJ ≫ w.hom) F D hAligned
  refine ⟨dI, (cancel_mono w.hom).mp ?_⟩
  simpa only [Category.assoc] using hdI

end

end Uniruledness.AbelianCover
