import Uniruledness.AbelianCover.TwoSphereSurgeryTraceRegularLevelPieces
import Uniruledness.AbelianCover.CircleSurgeryTraceSmoothMarkedLevels
import Uniruledness.AbelianCover.OpenOverlapSmoothHeight
import Uniruledness.AbelianCover.DiffeomorphismFromOpenPieceMaps

/-! The marked topological identifications of a framed surgery
trace are diffeomorphisms for the induced regular-level atlases. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev OutsideModel := ℝ × Euc 6
private abbrev HandleModel := Euc 3 × Euc 4
private abbrev LowerModel := (𝓡 2).prod (J (Euc 4))
private abbrev UpperModel := (J (Euc 3)).prod (𝓡 3)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Euc 6) M] [IsManifold (J (Euc 6)) ∞ M]

local instance smoothMarkedTwoSphereTraceCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance smoothMarkedTwoSphereTraceBeltDimension : Fact (finrank ℝ (Euc 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 360000 in
omit [T2Space M] in
/-- The original manifold and the prescribed surgery gluing
identify smoothly with the two marked regular levels. -/
theorem exists_twoSphereSurgeryTrace_smooth_marked_levels
    (T : OpenPartialHomeomorph (sphere (0 : Euc 3) 1 × Euc 4) M) {R₀ : ℝ}
    (hSrc : T.source = univ ×ˢ ball (0 : Euc 4) R₀)
    (hSmooth : ContMDiffOn LowerModel (J (Euc 6)) ∞ T T.source)
    (hInv : ContMDiffOn (J (Euc 6)) LowerModel ∞ T.symm T.target)
    {τ l u a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hb : b < R₀)
    (ht₀ : -τ ∈ Ioo l u) (ht₁ : τ ∈ Ioo l u)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hBelow : ρ ⁻¹' Iio b = T '' (univ ×ˢ ball (0 : Euc 4) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (twoSphereSurgeryCap b)) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let X := circleSurgeryTraceOutside U l u
    let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    letI := twoSphereSurgeryCap_isManifold b
    letI : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
    letI : IsManifold (J (OutsideModel)) ∞ (ℝ × U) := by
      rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
      exact IsManifold.prod ℝ U
    letI : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
    letI := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
    ∀ (he : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e e.source)
      (hei : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e.symm e.target)
      (G : OpenPartialHomeomorph X Y)
      (hG : ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G G.source)
      (hGi : ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G.symm G.target),
      let W := OpenOverlapGlue G
      letI := openOverlapChartedSpace (E := OutsideModel) G
      letI := openOverlapGlue_isManifold G hG hGi
      letI := openOverlapChartedSpace (E := Euc 6) e
      letI := openOverlapGlue_isManifold e he hei
      ∀ (F : W → ℝ) (_ : ContMDiff (J (OutsideModel)) R ∞ F)
        (_ : ∀ x, F (openOverlapGlueInl G x) = x.val.1)
        (_ : ∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val),
        (∀ z, mfderiv (J (OutsideModel)) R F z = 0 → F z = 0) →
        ∀ (D₀ : M ≃ₜ {z : W // F z = -τ}) (D₁ : OpenOverlapGlue e ≃ₜ {z : W // F z = τ}),
          (∀ x : U, (D₀ x.val).val =
            openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).val)) →
          (∀ z : twoSphereSurgeryTraceLowerDisk b, (D₀ (T z.val)).val =
            openOverlapGlueInr G ((twoSphereSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ z).val)) →
          (∀ x, (D₁ (openOverlapGlueInl e x)).val =
            openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u τ ht₁ x).val)) →
          (∀ y, (D₁ (openOverlapGlueInr e y)).val =
            openOverlapGlueInr G ((twoSphereSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).val)) →
          letI := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates 4)
          letI := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
          ∃ (A₀ : RegularLevelAtlas (I := Fin 7) F (-τ) 6)
            (A₁ : RegularLevelAtlas (I := Fin 7) F τ 6),
            letI := A₀.chartedSpace
            letI := A₁.chartedSpace
            ∃ (E₀ : M ≃ₘ^∞⟮J (Euc 6), J (Fin 6 → ℝ)⟯ {z : W // F z = -τ})
              (E₁ : OpenOverlapGlue e ≃ₘ^∞⟮J (Euc 6), J (Fin 6 → ℝ)⟯ {z : W // F z = τ}),
              (∀ x, E₀ x = D₀ x) ∧ ∀ y, E₁ y = D₁ y := by
  intro U X Y
  let := twoSphereSurgeryCapEuclideanChartedSpace b
  let := twoSphereSurgeryCap_isManifold b
  let : ChartedSpace (OutsideModel) (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel)) ∞ (ℝ × U) := by
    rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let := realLinearChartedSpace (M := Y) (twoSphereSurgeryTraceHandleCoordinates)
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  intro he hei G hG hGi W
  let := openOverlapChartedSpace (E := OutsideModel) G
  let := openOverlapGlue_isManifold G hG hGi
  let := openOverlapChartedSpace (E := Euc 6) e
  let := openOverlapGlue_isManifold e he hei
  intro F hF hLeft hRight hCritical D₀ D₁ hD₀L hD₀R hD₁L hD₁R
  obtain ⟨hi, hj⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
  let DW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  let := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates 4)
  let := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates 4)
  have hF' : ContMDiff (J (Fin 7 → ℝ)) R ∞ F := hF.comp DW.symm.contMDiff
  have hCritical' (x : W) (hx : mfderiv (J (Fin 7 → ℝ)) R F x = 0) : F x = 0 :=
    hCritical x ((smoothHeight_critical_iff_in_localDiffeomorph_piece
      (fun _ => rfl) DW.symm.isLocalDiffeomorph hF x).mpr hx)
  obtain ⟨A₀⟩ := exists_regularLevelAtlas F (-τ) 6 (by simp) hF'
    (fun x hx h => hτ.ne' (neg_eq_zero.mp (hx.symm.trans (hCritical' x h))))
  obtain ⟨A₁⟩ := exists_regularLevelAtlas F τ 6 (by simp) hF'
    (fun x hx h => hτ.ne' (hx.symm.trans (hCritical' x h)))
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  have hI : IsLocalDiffeomorph (J (OutsideModel)) (J (Fin 7 → ℝ)) ∞ (openOverlapGlueInl G) :=
    fun x => (hi x).comp _ _ (DW.isLocalDiffeomorph (openOverlapGlueInl G x))
  have hJ : IsLocalDiffeomorph (J (HandleModel)) (J (Fin 7 → ℝ)) ∞ (openOverlapGlueInr G) :=
    fun x => ((DY.isLocalDiffeomorph x).comp _ _ (hj x)).comp _ _ (DW.isLocalDiffeomorph (openOverlapGlueInr G x))
  let B := twoSphereSurgeryTraceLowerDisk b
  let C := twoSphereSurgeryCap b
  let f₀ : U → M := Subtype.val
  let g₀ (z : B) : M := T z.val
  have hf₀ : IsLocalDiffeomorph (J (Euc 6)) (J (Euc 6)) ∞ f₀ :=
    isLocalDiffeomorph_opensInclusion U
  have hBS : (B : Set (sphere (0 : Euc 3) 1 × Euc 4)) ⊆ T.source := by
    intro z hz
    rw [hSrc]
    exact ⟨hz.1, ball_subset_ball hb.le hz.2⟩
  have hg₀ : IsLocalDiffeomorph (LowerModel) (J (Euc 6)) ∞ g₀ :=
    isLocalDiffeomorph_openPartialHomeomorph_on_opens T hSmooth hInv B hBS
  have hCover₀ (z : M) : z ∈ range f₀ ∪ range g₀ := by
    by_cases hz : a < ρ z
    · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
    · have hZ : z ∈ ρ ⁻¹' Iio b := (le_of_not_gt hz).trans_lt hab
      obtain ⟨y, hy, rfl⟩ := hBelow ▸ hZ
      exact Or.inr ⟨⟨y, hy⟩, rfl⟩
  have hf₀D : IsLocalDiffeomorph (J (Euc 6)) (J (Fin 6 → ℝ)) ∞ (D₀ ∘ f₀) := by
    have h := A₀.circleSurgeryTraceOutside_isLocalDiffeomorph (n := 4) ht₀
      (openOverlapGlueInl G) hI (openOverlapGlueInl_isOpenEmbedding G) hLeft
    have hEq (x : U) : (D₀ ∘ f₀) x =
        (⟨openOverlapGlueInl G (circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).val,
          (hLeft _).trans (circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).property⟩ : {z : W // F z = -τ}) :=
      Subtype.ext (hD₀L x)
    exact (funext hEq).symm ▸ h
  have hg₀D : IsLocalDiffeomorph (LowerModel) (J (Fin 6 → ℝ)) ∞ (D₀ ∘ g₀) := by
    have h := A₀.twoSphereSurgeryTraceLowerDisk_isLocalDiffeomorph hτ (ha.trans hab) ht₀
      (openOverlapGlueInr G) hJ (openOverlapGlueInr_isOpenEmbedding G) hRight
    have hEq (y : B) : (D₀ ∘ g₀) y =
        (⟨openOverlapGlueInr G (twoSphereSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ y).val,
          (hRight _).trans (twoSphereSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ y).property⟩ :
          {z : W // F z = -τ}) := Subtype.ext (hD₀R y)
    exact (funext hEq).symm ▸ h
  obtain ⟨E₀, hE₀⟩ := exists_diffeomorph_of_homeomorph_and_open_piece_maps D₀ f₀ g₀ hf₀ hg₀ hf₀D hg₀D hCover₀
  obtain ⟨hf₁, hg₁⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hf₁D : IsLocalDiffeomorph (J (Euc 6)) (J (Fin 6 → ℝ)) ∞ (D₁ ∘ openOverlapGlueInl e) := by
    have h := A₁.circleSurgeryTraceOutside_isLocalDiffeomorph (n := 4) ht₁
      (openOverlapGlueInl G) hI (openOverlapGlueInl_isOpenEmbedding G) hLeft
    have hEq (x : U) : (D₁ ∘ openOverlapGlueInl e) x =
        (⟨openOverlapGlueInl G (circleSurgeryTraceOutsideLevel l u τ ht₁ x).val,
          (hLeft _).trans (circleSurgeryTraceOutsideLevel l u τ ht₁ x).property⟩ : {z : W // F z = τ}) :=
      Subtype.ext (hD₁L x)
    exact (funext hEq).symm ▸ h
  have hg₁D : IsLocalDiffeomorph (J (Euc 6)) (J (Fin 6 → ℝ)) ∞ (D₁ ∘ openOverlapGlueInr e) := by
    let : ChartedSpace (Euc 3 × Euc 3) C := inferInstanceAs (ChartedSpace (ModelProd (Euc 3) (Euc 3)) C)
    have hNative : IsManifold ((J (Euc 3)).prod (𝓡 3)) ∞ C := by infer_instance
    let : IsManifold (J (Euc 3 × Euc 3)) ∞ C := by
      rw [show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
      exact hNative
    let DC := diffeomorphToRealLinearChartedSpace (M := C) (n := ∞) (twoSphereSurgeryCapModelCoordinates)
    have h := A₁.twoSphereSurgeryTraceUpperCap_isLocalDiffeomorph hτ (ha.trans hab) ht₁
      (openOverlapGlueInr G) hJ (openOverlapGlueInr_isOpenEmbedding G) hRight
    have h₀ : IsLocalDiffeomorph (J (Euc 3 × Euc 3)) (J (Fin 6 → ℝ)) ∞
        (fun x : C => D₁ (openOverlapGlueInr e x)) := by
      rw [show J (Euc 3 × Euc 3) = UpperModel from modelWithCornersSelf_prod]
      have hEq (y : C) : D₁ (openOverlapGlueInr e y) =
          (⟨openOverlapGlueInr G (twoSphereSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).val,
            (hRight _).trans (twoSphereSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).property⟩ :
            {z : W // F z = τ}) := Subtype.ext (hD₁R y)
      exact (funext hEq).symm ▸ h
    exact fun x => (DC.symm.isLocalDiffeomorph x).comp _ _ (h₀ (DC.symm x))
  obtain ⟨E₁, hE₁⟩ := exists_diffeomorph_of_homeomorph_and_open_piece_maps D₁
    (openOverlapGlueInl e) (openOverlapGlueInr e) hf₁ hg₁ hf₁D hg₁D (openOverlapGlue_cover e)
  exact ⟨A₀, A₁, E₀, E₁, hE₀, hE₁⟩

end

end Uniruledness.AbelianCover
