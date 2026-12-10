import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Uniruledness.AbelianCover.ExplicitBranchBoundarySplitting
import Uniruledness.AbelianCover.ExplicitToricKummerFiber
import Uniruledness.AbelianCover.SplitNormalizationSpecChart
import Uniruledness.AppendixA.AffinePicard
import Uniruledness.AppendixA.AffineSheafLocalization

/-!
# Split the explicit normalization along each affine chart of the zero boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

def hBranchUnramifiedProduct (i : MaximalChart) : ChartRing K (chartFacets i) :=
  ∏ b : Fin 4, (hBranchSection K b).onChart i

abbrev hBranchUnramifiedRing (i : MaximalChart) :=
  Localization.Away (hBranchUnramifiedProduct K i)

noncomputable def hBranchUnramifiedChart (i : MaximalChart) :
    Spec (CommRingCat.of (hBranchUnramifiedRing K i)) ⟶ toricScheme K :=
  principalOpenInclusion (CommRingCat.of (ChartRing K (chartFacets i)))
    (hBranchUnramifiedProduct K i) ≫ maximalChartInclusion K i

set_option backward.isDefEq.respectTransparency false in
instance hBranchUnramifiedChart_isOpenImmersion (i : MaximalChart) :
    IsOpenImmersion (hBranchUnramifiedChart K i) := by
  let _ := maximalChartInclusion_isOpenImmersion K i
  unfold hBranchUnramifiedChart
  exact IsOpenImmersion.comp _ _

theorem hBranchUnramifiedChart_isAffine (i : MaximalChart) :
    IsAffineOpen (hBranchUnramifiedChart K i ''ᵁ ⊤) := by
  rw [(hBranchUnramifiedChart K i).image_top_eq_opensRange]
  exact isAffineOpen_opensRange (hBranchUnramifiedChart K i)

theorem hBranchUnramifiedProduct_boundary (i : MaximalChart) (j : Fin 3) (hj : chartFacet i j = 0) :
    hBranchBoundaryRestriction K i j (hBranchUnramifiedProduct K i) = 1 := by
  simp [hBranchUnramifiedProduct, map_prod, hBranchBoundaryRestriction_eq_one K i j hj]

def hBranchUnramifiedBoundaryMap (i : MaximalChart) (j : Fin 3) (hj : chartFacet i j = 0) :
    hBranchUnramifiedRing K i →+* hBranchBoundaryQuotient K j :=
  IsLocalization.Away.lift (hBranchUnramifiedProduct K i)
    (show IsUnit (hBranchBoundaryRestriction K i j (hBranchUnramifiedProduct K i)) from by
      rw [hBranchUnramifiedProduct_boundary K i j hj]
      exact isUnit_one)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a chart of the ray-zero boundary, the pullback of the actual finite
normalization is the coproduct of 27 copies of the boundary chart. -/
theorem hBranchNormalization_boundarySplit (i : MaximalChart) (j : Fin 3) (hj : chartFacet i j = 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let f := hBranchUnramifiedChart K i
    let U := f ''ᵁ ⊤
    let hU := hBranchUnramifiedChart_isAffine K i
    let Q := hBranchBoundaryQuotient K j
    let g := hBranchUnramifiedBoundaryMap K i j hj
    ∃ e : pullback (Spec.map (CommRingCat.ofHom (g.comp (affineChartCoordinates f).inv.hom)))
          ((toricKummerCoverMap K (hBranchRatio K) ∣_ U) ≫ hU.isoSpec.hom) ≅
          (∐ fun _ : ULift.{u} CoverCharacter => Spec (CommRingCat.of Q)),
      ∀ b : ULift.{u} CoverCharacter,
        Sigma.ι _ b ≫ e.inv ≫ pullback.fst _ _ = 𝟙 (Spec (CommRingCat.of Q)) := by
  let R := ChartRing K (chartFacets i)
  let d := hBranchUnramifiedProduct K i
  let S := hBranchUnramifiedRing K i
  let Q := hBranchBoundaryQuotient K j
  let f := hBranchUnramifiedChart K i
  let g := hBranchUnramifiedBoundaryMap K i j hj
  let j₀ := maximalChartInclusion K i
  let r : Fin 4 → R := fun b => (hBranchSection K b).onChart i
  let s := algebraMap R S ∘ r
  let _ : IsOpenImmersion j₀ := maximalChartInclusion_isOpenImmersion K i
  let _ : UniqueFactorizationMonoid R := maximalChartRing_uniqueFactorization K i
  have hn : d ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro b _ hb
    exact hBranchFunctionFieldValue_ne_zero K i b (by simp [hBranchFunctionFieldValue, hb])
  let _ : IsDomain S := Localization.Away.isDomain hn
  let _ : UniqueFactorizationMonoid S := UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers d) S
  have hUnit (b : Fin 4) : IsUnit (s b) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R S) (Finset.dvd_prod_of_mem r (Finset.mem_univ b)))
      (IsLocalization.Away.algebraMap_isUnit d)
  have hThree : IsUnit (3 : S) := by
    have h : IsUnit (algebraMap K S (3 : K)) :=
      (isUnit_iff_ne_zero.mpr (by norm_num : (3 : K) ≠ 0)).map (algebraMap K S)
    simpa only [map_ofNat] using h
  have hField : (affineChartFunctionFieldMap f).hom ∘ s = hBranchFunctionFieldValue K i := by
    funext b
    let h := affineChartFunctionFieldMap_restrict j₀ (CommRingCat.ofHom (algebraMap R S)) f rfl
    exact congrArg (fun φ : CommRingCat.of R ⟶ (toricScheme K).functionField => φ (r b)) h
  have hχ : BranchAlgebra ((affineChartFunctionFieldMap f).hom ∘ s) ≃ₐ[(toricScheme K).functionField]
      KummerField (hBranchRatio K) := by
    rw [hField]
    exact hBranchGenericFiberEquiv K i hω
  have hConst : g ∘ s = algebraMap K Q ∘ (fun _ => 1) := by
    funext b
    change g (algebraMap R S (r b)) = algebraMap K Q 1
    rw [map_one]
    exact (IsLocalization.Away.lift_eq d _ (r b)).trans (hBranchBoundaryRestriction_eq_one K i j hj b)
  exact branchNormalization_splitRestriction_on_specChart (toricScheme K) (KummerField (hBranchRatio K))
    S f (hBranchUnramifiedChart_isAffine K i) s hUnit hThree hχ g (fun _ => 1)
    (fun _ => one_ne_zero) hConst hζ

end

end Uniruledness.AbelianCover
