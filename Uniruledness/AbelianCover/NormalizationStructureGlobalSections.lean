import Uniruledness.AbelianCover.ExplicitNormalizationCechExactness
import Uniruledness.AbelianCover.NormalizationFaceSectionsBasePullback
import Uniruledness.AbelianCover.ToricCechZeroCycles
import Uniruledness.AbelianCover.ToricFaceCotangentPullbackGeneric

/-!
# Global functions of the explicit normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance globalSectionsBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance globalSectionsFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
private theorem closedBranchCechZero_constant (a : BranchCechZero K)
    (ha : ∀ i j, branchCechDifferentialZero K a i j = 0) :
    ∃ c : K, ∀ i : MaximalChart, a i =
      algebraMap (ChartRing K (cechCommonRays {i})) (BranchAlgebra _) (algebraMap K _ c) := by
  have h (q : CoverCharacter) :
      toricCechDifferentialZero K (branchCharacterDivisor q) (branchCechZeroCoordinate K a q) = 0 := by
    funext i j
    simp only [← branchCechDifferentialZero_coordinate, ha, branchCechOneCoordinate, map_zero,
      Finsupp.zero_apply, Pi.zero_apply]
  have hd₀ : branchCharacterDivisor 0 = 0 := by
    rw [branchCharacterDivisor, show characterDegree 0 = 0 by decide, zero_nsmul, neg_zero]
  have h₀ : toricCechDifferentialZero K 0 (branchCechZeroCoordinate K a 0) = 0 := by
    simpa only [hd₀] using h 0
  obtain ⟨c, hc⟩ := (toricTrivialCechZero_closed_iff K _).mp h₀
  refine ⟨c, fun i => ?_⟩
  apply (branchAlgebraCoordinates (branchCechSections K {i} i (by simp))).injective
  apply Finsupp.ext
  intro q
  change branchCechZeroCoordinate K a q i =
    Finsupp.single (0 : CoverCharacter) (algebraMap K (ChartRing K (cechCommonRays {i})) c) q
  by_cases hq : q = 0
  · subst q
    rw [Finsupp.single_eq_same]
    exact hc i
  · have hk : 0 < (characterDegree q : ℤ) := by
      rcases characterDegree_eq_one_or_two q hq with h₁ | h₂
      · rw [h₁]
        decide
      · rw [h₂]
        decide
    have hZero := negativeHCechZero_cocycle_eq_zero K _ hk (branchCechZeroCoordinate K a q)
      (branchCharacterDivisor_eq_lift q ▸ h q)
    rw [hZero, Pi.zero_apply, Finsupp.single_eq_of_ne hq]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationCechConstant_coordinates (i : MaximalChart) {ζ : F K}
    (hζ : IsPrimitiveRoot ζ 3) (c : K) :
    let V := p K ⁻¹ᵁ ({i} : Finset MaximalChart).inf (toricCechChartOpen K)
    normalizationCechSectionEquiv K {i} (by simp) i (by simp) hζ (schemeSectionsGroundHom K (g K) V c) =
      algebraMap (ChartRing K (cechCommonRays {i})) (BranchAlgebra _) (algebraMap K _ c) := by
  let J : Finset MaximalChart := {i}
  let hJ : J.Nonempty := Finset.singleton_nonempty i
  let s := cechCommonFace J hJ
  let hs : s.val ⊆ chartFacets i := fun r hr => mem_cechCommonRays.mp hr i (by simp [J])
  let W := toricFaceOpen K s
  let T := p K ⁻¹ᵁ W
  let V := p K ⁻¹ᵁ J.inf (toricCechChartOpen K)
  let hTV : T = V := congrArg (fun W => p K ⁻¹ᵁ W) (cechFaceOpen_eq K J hJ)
  let j := (eqToHom hTV).op
  let e := normalizationFaceSectionEquiv K i s hs hζ
  let b := algebraMap K (ChartRing K s.val) c
  have hR : (Z K).presheaf.map j (schemeSectionsGroundHom K (g K) V c) =
      schemeSectionsGroundHom K (g K) T c :=
    ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality K (g K) j) c
  have hb : (affineChartCoordinates (toricFaceInclusion K s)).hom b = schemeSectionsGroundHom K (f K) W c :=
    (toricFaceSectionAlgEquiv K i s hs).commutes c
  have hp : schemeSectionsGroundHom K (f K) W ≫ (p K).app W =
      schemeSectionsGroundHom K (g K) T := by
    rw [Scheme.Hom.app_eq_appLE]
    simp only [schemeSectionsGroundHom, Category.assoc, Scheme.Hom.appLE_comp_appLE] <;> rfl
  have hp' : (p K).app W (schemeSectionsGroundHom K (f K) W c) = schemeSectionsGroundHom K (g K) T c :=
    ConcreteCategory.congr_hom hp c
  change e ((Z K).presheaf.map j (schemeSectionsGroundHom K (g K) V c)) = _
  rw [hR, ← hp', ← hb]
  exact normalizationFaceSectionEquiv_pullback K i s hs hζ b

set_option maxRecDepth 2048 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every global regular function on the actual explicit cover is a
scalar pulled back from the ground field. -/
theorem normalizationStructureGlobalSections_surjective {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    Function.Surjective (schemeSectionsGroundHom K (g K) ⊤) := by
  intro x
  let V (i : MaximalChart) := p K ⁻¹ᵁ ({i} : Finset MaximalChart).inf (toricCechChartOpen K)
  let a : NormalizationCechZero K := fun i => (Z K).presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op x
  have ha (i j : MaximalChart) : normalizationCechDifferentialZero K a i j = 0 := by
    unfold normalizationCechDifferentialZero
    apply sub_eq_zero.mpr
    let J : Finset MaximalChart := {i, j}
    let W := p K ⁻¹ᵁ J.inf (toricCechChartOpen K)
    let r (k : MaximalChart) : op (⊤ : (Z K).Opens) ⟶ op (V k) :=
      (homOfLE le_top).op
    let e (k : MaximalChart) (hk : ({k} : Finset MaximalChart) ⊆ J) : op (V k) ⟶ op W :=
      (homOfLE ((p K).preimage_mono (cechOpen_le K hk))).op
    let hi : ({i} : Finset MaximalChart) ⊆ J := by simp [J]
    let hj : ({j} : Finset MaximalChart) ⊆ J := by simp [J]
    have hRes (k : MaximalChart) (hk : ({k} : Finset MaximalChart) ⊆ J) :
        (Z K).presheaf.map (e k hk) (a k) = (Z K).presheaf.map (r k ≫ e k hk) x := by
      rw [Functor.map_comp] <;> rfl
    change (Z K).presheaf.map (e j hj) (a j) = (Z K).presheaf.map (e i hi) (a i)
    rw [hRes j hj, hRes i hi, show r j ≫ e j hj = r i ≫ e i hi from Subsingleton.elim _ _]
  have h (i j : MaximalChart) :
      branchCechDifferentialZero K (normalizationCechZeroCoordinates K hζ a) i j = 0 := by
    rw [← normalizationCechDifferentialZero_coordinates, normalizationCechOneCoordinates, ha, map_zero]
  obtain ⟨c, hc⟩ := closedBranchCechZero_constant K _ h
  refine ⟨c, ?_⟩
  have hCover : iSup V = ⊤ := by
    have hV : IsOpenCover (toricCechChartOpen K) := toricCechChartOpen_iSup K
    have h : (⨆ i, p K ⁻¹ᵁ toricCechChartOpen K i) = ⊤ := hV.comap (p K).base.hom
    simpa only [V, Finset.inf_singleton] using h
  apply (Z K).ringCatSheaf.eq_of_locally_eq' V ⊤ (fun _ => homOfLE le_top) hCover.ge
  intro i
  have hRes : (Z K).presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op
      (schemeSectionsGroundHom K (g K) ⊤ c) = schemeSectionsGroundHom K (g K) (V i) c :=
    ConcreteCategory.congr_hom
      (schemeSectionsGroundHom_naturality K (g K) (homOfLE (le_top : V i ≤ ⊤)).op) c
  change (Z K).presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op
      (schemeSectionsGroundHom K (g K) ⊤ c) = a i
  rw [hRes]
  apply (normalizationCechSectionEquiv K {i} (by simp) i (by simp) hζ).injective
  exact (normalizationCechConstant_coordinates K i hζ c).trans (hc i).symm

end

end Uniruledness.AbelianCover
