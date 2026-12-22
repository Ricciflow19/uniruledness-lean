import Uniruledness.AbelianCover.CircleSurgeryTraceRegularLevelPieces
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
private abbrev OutsideModel (n : ℕ) := ℝ × Euc (n + 2)
private abbrev HandleModel (n : ℕ) := ℂ × Euc (n + 1)
private abbrev LowerModel (n : ℕ) := (𝓡 1).prod (J (Euc (n + 1)))
private abbrev UpperModel (n : ℕ) := (J ℂ).prod (𝓡 n)

/-- Linear coordinates for taking regular levels of the trace in
the standard finite-coordinate model. -/
def circleSurgeryTraceRealCoordinates (n : ℕ) : OutsideModel n ≃L[ℝ] (Fin (n + 3) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change finrank ℝ (ℝ × Euc (n + 2)) = finrank ℝ (Fin (n + 3) → ℝ)
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J (Euc (n + 2))) ∞ M]

local instance smoothMarkedTraceCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance smoothMarkedTraceNormalDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 360000 in
omit [T2Space M] in
/-- The original manifold and the prescribed surgery gluing
identify smoothly with the two marked regular levels. -/
theorem exists_circleSurgeryTrace_smooth_marked_levels
    (T : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1))
    {τ l u a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (hb : b < T.radius)
    (ht₀ : -τ ∈ Ioo l u) (ht₁ : τ ∈ Ioo l u)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hBelow : ρ ⁻¹' Iio b = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (circleSurgeryCap n b)) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let X := circleSurgeryTraceOutside U l u
    let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCap_isManifold n b
    letI : ChartedSpace (OutsideModel n) (ℝ × U) := productSelfChartedSpace
    letI : IsManifold (J (OutsideModel n)) ∞ (ℝ × U) := by
      rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
      exact IsManifold.prod ℝ U
    letI : ChartedSpace (OutsideModel n) Y := realLinearChartedSpace (circleSurgeryTraceHandleCoordinates n)
    letI := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
    ∀ (he : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e e.source)
      (hei : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e.symm e.target)
      (G : OpenPartialHomeomorph X Y)
      (hG : ContMDiffOn (J (OutsideModel n)) (J (OutsideModel n)) ∞ G G.source)
      (hGi : ContMDiffOn (J (OutsideModel n)) (J (OutsideModel n)) ∞ G.symm G.target),
      let W := OpenOverlapGlue G
      letI := openOverlapChartedSpace (E := OutsideModel n) G
      letI := openOverlapGlue_isManifold G hG hGi
      letI := openOverlapChartedSpace (E := Euc (n + 2)) e
      letI := openOverlapGlue_isManifold e he hei
      ∀ (F : W → ℝ) (_ : ContMDiff (J (OutsideModel n)) R ∞ F)
        (_ : ∀ x, F (openOverlapGlueInl G x) = x.val.1)
        (_ : ∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val),
        (∀ z, mfderiv (J (OutsideModel n)) R F z = 0 → F z = 0) →
        ∀ (D₀ : M ≃ₜ {z : W // F z = -τ}) (D₁ : OpenOverlapGlue e ≃ₜ {z : W // F z = τ}),
          (∀ x : U, (D₀ x.val).val =
            openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).val)) →
          (∀ z : circleSurgeryTraceLowerDisk n b, (D₀ (T.tube z.val)).val =
            openOverlapGlueInr G ((circleSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ z).val)) →
          (∀ x, (D₁ (openOverlapGlueInl e x)).val =
            openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u τ ht₁ x).val)) →
          (∀ y, (D₁ (openOverlapGlueInr e y)).val =
            openOverlapGlueInr G ((circleSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).val)) →
          letI := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates n)
          letI := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates n)
          ∃ (A₀ : RegularLevelAtlas (I := Fin (n + 3)) F (-τ) (n + 2))
            (A₁ : RegularLevelAtlas (I := Fin (n + 3)) F τ (n + 2)),
            letI := A₀.chartedSpace
            letI := A₁.chartedSpace
            ∃ (E₀ : M ≃ₘ^∞⟮J (Euc (n + 2)), J (Fin (n + 2) → ℝ)⟯ {z : W // F z = -τ})
              (E₁ : OpenOverlapGlue e ≃ₘ^∞⟮J (Euc (n + 2)), J (Fin (n + 2) → ℝ)⟯ {z : W // F z = τ}),
              (∀ x, E₀ x = D₀ x) ∧ ∀ y, E₁ y = D₁ y := by
  intro U X Y
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let : ChartedSpace (OutsideModel n) (ℝ × U) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel n)) ∞ (ℝ × U) := by
    rw [show J (OutsideModel n) = (J ℝ).prod (J (Euc (n + 2))) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ U
  let := realLinearChartedSpace (M := Y) (circleSurgeryTraceHandleCoordinates n)
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
  intro he hei G hG hGi W
  let := openOverlapChartedSpace (E := OutsideModel n) G
  let := openOverlapGlue_isManifold G hG hGi
  let := openOverlapChartedSpace (E := Euc (n + 2)) e
  let := openOverlapGlue_isManifold e he hei
  intro F hF hLeft hRight hCritical D₀ D₁ hD₀L hD₀R hD₁L hD₁R
  obtain ⟨hi, hj⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions G hG hGi
  let DW := diffeomorphToRealLinearChartedSpace (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates n)
  let DY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (circleSurgeryTraceHandleCoordinates n)
  let := realLinearChartedSpace (M := W) (circleSurgeryTraceRealCoordinates n)
  let := realLinearChartedSpace_isManifold (M := W) (n := ∞) (circleSurgeryTraceRealCoordinates n)
  have hF' : ContMDiff (J (Fin (n + 3) → ℝ)) R ∞ F := hF.comp DW.symm.contMDiff
  have hCritical' (x : W) (hx : mfderiv (J (Fin (n + 3) → ℝ)) R F x = 0) : F x = 0 :=
    hCritical x ((smoothHeight_critical_iff_in_localDiffeomorph_piece
      (fun _ => rfl) DW.symm.isLocalDiffeomorph hF x).mpr hx)
  obtain ⟨A₀⟩ := exists_regularLevelAtlas F (-τ) (n + 2) (by simp) hF'
    (fun x hx h => hτ.ne' (neg_eq_zero.mp (hx.symm.trans (hCritical' x h))))
  obtain ⟨A₁⟩ := exists_regularLevelAtlas F τ (n + 2) (by simp) hF'
    (fun x hx h => hτ.ne' (hx.symm.trans (hCritical' x h)))
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  have hI : IsLocalDiffeomorph (J (OutsideModel n)) (J (Fin (n + 3) → ℝ)) ∞ (openOverlapGlueInl G) :=
    fun x => (hi x).comp _ _ (DW.isLocalDiffeomorph (openOverlapGlueInl G x))
  have hJ : IsLocalDiffeomorph (J (HandleModel n)) (J (Fin (n + 3) → ℝ)) ∞ (openOverlapGlueInr G) :=
    fun x => ((DY.isLocalDiffeomorph x).comp _ _ (hj x)).comp _ _ (DW.isLocalDiffeomorph (openOverlapGlueInr G x))
  let B := circleSurgeryTraceLowerDisk n b
  let C := circleSurgeryCap n b
  let f₀ : U → M := Subtype.val
  let g₀ (z : B) : M := T.tube z.val
  have hf₀ : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ f₀ :=
    isLocalDiffeomorph_opensInclusion U
  have hBS : (B : Set (Circle × Euc (n + 1))) ⊆ T.tube.source := by
    intro z hz
    rw [T.tube_source]
    exact ⟨hz.1, ball_subset_ball hb.le hz.2⟩
  have hg₀ : IsLocalDiffeomorph (LowerModel n) (J (Euc (n + 2))) ∞ g₀ :=
    isLocalDiffeomorph_openPartialHomeomorph_on_opens T.tube T.smooth T.inv_smooth B hBS
  have hCover₀ (z : M) : z ∈ range f₀ ∪ range g₀ := by
    by_cases hz : a < ρ z
    · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
    · have hZ : z ∈ ρ ⁻¹' Iio b := (le_of_not_gt hz).trans_lt hab
      obtain ⟨y, hy, rfl⟩ := hBelow ▸ hZ
      exact Or.inr ⟨⟨y, hy⟩, rfl⟩
  have hf₀D : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Fin (n + 2) → ℝ)) ∞ (D₀ ∘ f₀) := by
    have h := A₀.circleSurgeryTraceOutside_isLocalDiffeomorph (n := n) ht₀
      (openOverlapGlueInl G) hI (openOverlapGlueInl_isOpenEmbedding G) hLeft
    have hEq (x : U) : (D₀ ∘ f₀) x =
        (⟨openOverlapGlueInl G (circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).val,
          (hLeft _).trans (circleSurgeryTraceOutsideLevel l u (-τ) ht₀ x).property⟩ : {z : W // F z = -τ}) :=
      Subtype.ext (hD₀L x)
    exact (funext hEq).symm ▸ h
  have hg₀D : IsLocalDiffeomorph (LowerModel n) (J (Fin (n + 2) → ℝ)) ∞ (D₀ ∘ g₀) := by
    have h := A₀.circleSurgeryTraceLowerDisk_isLocalDiffeomorph hτ (ha.trans hab) ht₀
      (openOverlapGlueInr G) hJ (openOverlapGlueInr_isOpenEmbedding G) hRight
    have hEq (y : B) : (D₀ ∘ g₀) y =
        (⟨openOverlapGlueInr G (circleSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ y).val,
          (hRight _).trans (circleSurgeryTraceLowerHandleLevel hτ (ha.trans hab) ht₀ y).property⟩ :
          {z : W // F z = -τ}) := Subtype.ext (hD₀R y)
    exact (funext hEq).symm ▸ h
  obtain ⟨E₀, hE₀⟩ := exists_diffeomorph_of_homeomorph_and_open_piece_maps D₀ f₀ g₀ hf₀ hg₀ hf₀D hg₀D hCover₀
  obtain ⟨hf₁, hg₁⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hf₁D : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Fin (n + 2) → ℝ)) ∞ (D₁ ∘ openOverlapGlueInl e) := by
    have h := A₁.circleSurgeryTraceOutside_isLocalDiffeomorph (n := n) ht₁
      (openOverlapGlueInl G) hI (openOverlapGlueInl_isOpenEmbedding G) hLeft
    have hEq (x : U) : (D₁ ∘ openOverlapGlueInl e) x =
        (⟨openOverlapGlueInl G (circleSurgeryTraceOutsideLevel l u τ ht₁ x).val,
          (hLeft _).trans (circleSurgeryTraceOutsideLevel l u τ ht₁ x).property⟩ : {z : W // F z = τ}) :=
      Subtype.ext (hD₁L x)
    exact (funext hEq).symm ▸ h
  have hg₁D : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Fin (n + 2) → ℝ)) ∞ (D₁ ∘ openOverlapGlueInr e) := by
    let : ChartedSpace (ℂ × Euc n) C := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) C)
    have hNative : IsManifold ((J ℂ).prod (𝓡 n)) ∞ C := by infer_instance
    let : IsManifold (J (ℂ × Euc n)) ∞ C := by
      rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact hNative
    let DC := diffeomorphToRealLinearChartedSpace (M := C) (n := ∞) (circleSurgeryCapModelCoordinates n)
    have h := A₁.circleSurgeryTraceUpperCap_isLocalDiffeomorph hτ (ha.trans hab) ht₁
      (openOverlapGlueInr G) hJ (openOverlapGlueInr_isOpenEmbedding G) hRight
    have h₀ : IsLocalDiffeomorph (J (ℂ × Euc n)) (J (Fin (n + 2) → ℝ)) ∞
        (fun x : C => D₁ (openOverlapGlueInr e x)) := by
      rw [show J (ℂ × Euc n) = UpperModel n from modelWithCornersSelf_prod]
      have hEq (y : C) : D₁ (openOverlapGlueInr e y) =
          (⟨openOverlapGlueInr G (circleSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).val,
            (hRight _).trans (circleSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht₁ y).property⟩ :
            {z : W // F z = τ}) := Subtype.ext (hD₁R y)
      exact (funext hEq).symm ▸ h
    exact fun x => (DC.symm.isLocalDiffeomorph x).comp _ _ (h₀ (DC.symm x))
  obtain ⟨E₁, hE₁⟩ := exists_diffeomorph_of_homeomorph_and_open_piece_maps D₁
    (openOverlapGlueInl e) (openOverlapGlueInr e) hf₁ hg₁ hf₁D hg₁D (openOverlapGlue_cover e)
  exact ⟨A₀, A₁, E₀, E₁, hE₀, hE₁⟩

end

end Uniruledness.AbelianCover
