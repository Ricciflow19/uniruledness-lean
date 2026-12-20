import Uniruledness.AbelianCover.SmoothDualSphereOuterDisk

/-! Glue the embedded outer disk to a smaller cap disk inside
the fixed collar. The resulting sphere is injective, retains the
single belt crossing, and has explicit formulas on two open charts. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  [T2Space Y] {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

private abbrev R₀ : ℝ := 5 / 2
private abbrev smallCapRadius (r : ℝ) : ℝ := r / R₀

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- The embedded outer disk and its fixed cap collar determine a
closed embedded sphere. Its first affine expression agrees with the
smaller cap plane beyond the equator, and its other affine expression
agrees with the scaled outer disk inside the equator. -/
theorem exists_embedded_dual_sphere_of_outer_disk_with_full_right_mark [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hb : 0 < b) (i : ι) (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b)
    (F : C(OnePoint ℂ, Y))
    (hF : ∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q hr hrb i z)
    (g : ℂ → Y)
    (hg : ContMDiffOn (J ℂ) (H n) ∞ g (closedBall 0 3))
    (hEmb : IsClosedEmbedding (fun z : closedBall (0 : ℂ) 3 => g z.val))
    (hEq : EqOn g (F.comp complexSphereInverseAffineChart) (closedBall 0 3 \ ball 0 2))
    (hAvoid : Disjoint (g '' ball 0 2) (range (S.capNormalDisk i q)))
    (hBelt : MapsTo g (closedBall 0 3) (⋃ j, range (S.beltSphere hb j))ᶜ) :
    ∃ G : C(OnePoint ℂ, Y),
      IsClosedEmbedding G ∧
      (∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
        G (z : OnePoint ℂ) = S.capNormalDisk i q
          ⟨smallCapRadius r • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < smallCapRadius r)]
            exact (show smallCapRadius r * ‖z‖ < r by dsimp [smallCapRadius, R₀]; nlinarith).trans hrb)⟩) ∧
      (∀ z : ℂ, ‖z‖ < 1 → G (complexSphereInverseAffineChart z) = g (R₀ • z)) ∧
      G ((0 : ℂ) : OnePoint ℂ) = S.beltSphere hb i q ∧
      (∀ z : D, G (wallSphereDiskChart 1 z) = g (R₀ • z.val)) ∧
      ∀ j z v, G z = S.beltSphere hb j v →
        j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ v = q := by
  let c := smallCapRadius r
  have hc : 0 < c := by dsimp [c, smallCapRadius, R₀]; positivity
  have hcb : c < b := (show c < r by dsimp [c, smallCapRadius, R₀]; linarith).trans hrb
  let k := S.capNormalDisk i q
  obtain ⟨hk, _⟩ := S.capNormalDisk_smooth_immersion i q
  let toCap (z : D) : circleSurgeryComplexDisk b :=
    ⟨c • z.val, mem_ball_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_of_le_one_right hc.le (mem_closedBall_zero_iff.mp z.property)).trans_lt hcb)⟩
  have hCapC : Continuous toCap := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun z : D => z.val)).const_smul c
  let In : C(D, Y) := ⟨k ∘ toCap, hk.continuous.comp hCapC⟩
  have hScaled (z : D) : R₀ • z.val ∈ closedBall (0 : ℂ) 3 := by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [R₀])]
    exact (mul_le_of_le_one_right (by norm_num [R₀]) (mem_closedBall_zero_iff.mp z.property)).trans (by norm_num [R₀])
  let Out : C(D, Y) := ⟨fun z => g (R₀ • z.val),
    hg.continuousOn.comp_continuous ((continuous_subtype_val : Continuous (fun z : D => z.val)).const_smul R₀) hScaled⟩
  have hInjIn : Injective In := by
    intro z w he
    have he' := S.capNormalDisk_injective i q he
    have hCoord := congrArg Subtype.val he'
    change c • z.val = c • w.val at hCoord
    exact Subtype.ext ((smul_right_injective ℂ hc.ne') hCoord)
  have hInjOut : Injective Out := by
    intro z w he
    let z' : closedBall (0 : ℂ) 3 := ⟨R₀ • z.val, hScaled z⟩
    let w' : closedBall (0 : ℂ) 3 := ⟨R₀ • w.val, hScaled w⟩
    have he' : z' = w' := hEmb.injective he
    have hCoord := congrArg Subtype.val he'
    change R₀ • z.val = R₀ • w.val at hCoord
    exact Subtype.ext ((smul_right_injective ℂ (by norm_num [R₀] : (R₀ : ℝ) ≠ 0)) hCoord)
  have hOuterFixed (z : D) (hz : 2 ≤ ‖R₀ • z.val‖) :
      Out z = k ⟨c • z.val⁻¹, mem_ball_zero_iff.mpr (by
        have hz₀ : z.val ≠ 0 := by
          intro h; norm_num [h] at hz
        have hInv : ‖(R₀ • z.val : ℂ)⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ (one_le_two.trans hz)
        have he : c • z.val⁻¹ = r • (R₀ • z.val : ℂ)⁻¹ := by
          simp only [Complex.real_smul]
          have hR : (R₀ : ℂ) ≠ 0 := by norm_num [R₀]
          change (↑(r / R₀) : ℂ) * z.val⁻¹ = ↑r * (↑R₀ * z.val)⁻¹
          push_cast
          field_simp [hR, hz₀]
        rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact (mul_le_of_le_one_right hr.le hInv).trans_lt hrb)⟩ := by
    have hz₀ : z.val ≠ 0 := by intro hz₀; norm_num [hz₀] at hz
    have hRz : (R₀ • z.val : ℂ) ≠ 0 := smul_ne_zero (by norm_num [R₀]) hz₀
    have hInv : ‖(R₀ • z.val : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (one_le_two.trans hz)
    let w : D := ⟨(R₀ • z.val : ℂ)⁻¹, mem_closedBall_zero_iff.mpr hInv⟩
    change g (R₀ • z.val) = _
    rw [hEq ⟨hScaled z, fun h => hz.not_gt (mem_ball_zero_iff.mp h)⟩]
    change F (complexSphereInverseAffineChart (R₀ • z.val)) = _
    rw [complexSphereInverseAffineChart_apply, ite_eq_right hRz]
    change F (wallSphereDiskChart 0 w) = _
    rw [hF]
    change S.cap i ⟨(r • w.val, q), _⟩ = S.cap i ⟨(c • z.val⁻¹, q), _⟩
    apply congrArg (S.cap i)
    apply Subtype.ext
    apply Prod.ext
    · change r • (R₀ • z.val : ℂ)⁻¹ = c • z.val⁻¹
      simp only [Complex.real_smul]
      change ↑r * (↑R₀ * z.val)⁻¹ = (↑(r / R₀) : ℂ) * z.val⁻¹
      push_cast
      field_simp [show (R₀ : ℂ) ≠ 0 by norm_num [R₀], hz₀]
    · rfl
  have hEquator (z : Circle) : In (exceptionalWallLeftBoundary z) = Out (exceptionalWallRightBoundary z) := by
    have hN : ‖R₀ • (exceptionalWallRightBoundary z).val‖ = R₀ := by
      change ‖(R₀ • z.val⁻¹ : ℂ)‖ = R₀
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [R₀]), norm_inv,
        mem_sphere_zero_iff_norm.mp z.property, inv_one, mul_one]
    rw [hOuterFixed _ (hN.symm ▸ (by norm_num [R₀] : (2 : ℝ) ≤ R₀))]
    apply congrArg k
    apply Subtype.ext
    change c • z.val = c • (z.val⁻¹)⁻¹
    rw [inv_inv]
  obtain ⟨G, hG, hG'⟩ := exists_twoDiskSphere_map In Out hEquator
  have hMixed (z w : D) (he : In z = Out w) :
      wallSphereDiskChart 0 z = wallSphereDiskChart 1 w := by
    by_cases hw : ‖R₀ • w.val‖ < 2
    · exact (disjoint_left.mp hAvoid ⟨R₀ • w.val, mem_ball_zero_iff.mpr hw, rfl⟩
        (show Out w ∈ range k from ⟨toCap z, he⟩)).elim
    have hw₀ : w.val ≠ 0 := by intro h; simp [h] at hw
    rw [hOuterFixed w (le_of_not_gt hw)] at he
    have he' := S.capNormalDisk_injective i q he
    have he'' : c • z.val = c • w.val⁻¹ := congrArg Subtype.val he'
    have hz := (smul_right_injective ℂ hc.ne') he''
    change (z.val : OnePoint ℂ) = if w.val = 0 then OnePoint.infty else (w.val⁻¹ : ℂ)
    rw [ite_eq_right hw₀, hz]
  have hInj : Injective G := by
    intro x y he
    rcases wallSphereDiskChart_cover x with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;>
      rcases wallSphereDiskChart_cover y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hG, hG] at he
      exact congrArg (wallSphereDiskChart 0) (hInjIn he)
    · rw [hG, hG'] at he
      exact hMixed z w he
    · rw [hG', hG] at he
      exact (hMixed w z he.symm).symm
    · rw [hG', hG'] at he
      exact congrArg (wallSphereDiskChart 1) (hInjOut he)
  have hLeft (z : ℂ) (hz : ‖z‖ < 5 / 4) :
      G (z : OnePoint ℂ) = k ⟨c • z, mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        exact (show c * ‖z‖ < r by dsimp [c, smallCapRadius, R₀]; nlinarith).trans hrb)⟩ := by
    by_cases hz' : ‖z‖ ≤ 1
    · exact hG ⟨z, mem_closedBall_zero_iff.mpr hz'⟩
    have hz₀ : z ≠ 0 := by intro h; norm_num [h] at hz'
    have hInv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hz'))
    let w : D := ⟨z⁻¹, mem_closedBall_zero_iff.mpr hInv⟩
    have hChart : wallSphereDiskChart 1 w = (z : OnePoint ℂ) := by
      change (if z⁻¹ = 0 then OnePoint.infty else ((z⁻¹⁻¹ : ℂ) : OnePoint ℂ)) = _
      rw [ite_eq_right (inv_ne_zero hz₀), inv_inv]
    have hN : 2 ≤ ‖R₀ • w.val‖ := by
      change 2 ≤ ‖(R₀ • z⁻¹ : ℂ)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [R₀]), norm_inv]
      rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hz₀)]
      dsimp [R₀]
      linarith
    rw [← hChart, hG', hOuterFixed w hN]
    apply congrArg k
    apply Subtype.ext
    change c • z⁻¹⁻¹ = c • z
    rw [inv_inv]
  have hRight (z : ℂ) (hz : ‖z‖ < 1) : G (complexSphereInverseAffineChart z) = g (R₀ • z) :=
    hG' ⟨z, mem_closedBall_zero_iff.mpr hz.le⟩
  have hZero : G ((0 : ℂ) : OnePoint ℂ) = S.beltSphere hb i q := by
    rw [hLeft 0 (by norm_num)]
    change S.cap i ⟨(c • (0 : ℂ), q), _⟩ = S.cap i ⟨(0, q), _⟩
    congr 1
    exact Subtype.ext (by simp)
  refine ⟨G, G.continuous.isClosedEmbedding hInj, hLeft, hRight, hZero, hG', ?_⟩
  intro j z v hz
  rcases wallSphereDiskChart_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have he : In w = S.beltSphere hb j v := (hG w).symm.trans hz
    have hij : i = j := by
      by_contra h
      exact disjoint_left.mp (S.disjoint_caps h) (mem_range_self _)
        (show In w ∈ range (S.cap j) from ⟨_, he.symm⟩)
    subst j
    have hCap := S.cap_injective i he
    have hv : q = v := congrArg (fun z : circleSurgeryCap n b => z.val.2) hCap
    have hZeroW : c • w.val = (0 : ℂ) := congrArg (fun z : circleSurgeryCap n b => z.val.1) hCap
    have hw : w.val = 0 := (smul_eq_zero.mp hZeroW).resolve_left hc.ne'
    exact ⟨rfl, congrArg ((↑) : ℂ → OnePoint ℂ) hw, hv.symm⟩
  · have he := hBelt (hScaled w)
    exact (he (mem_iUnion.mpr ⟨j, v, (hG' w).symm.trans hz |>.symm⟩)).elim

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- The embedded outer disk and its fixed cap collar determine a
closed embedded sphere. Its first affine expression agrees with the
smaller cap plane beyond the equator, and its other affine expression
agrees with the scaled outer disk inside the equator. -/
theorem exists_embedded_dual_sphere_of_outer_disk [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hb : 0 < b) (i : ι) (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b)
    (F : C(OnePoint ℂ, Y))
    (hF : ∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q hr hrb i z)
    (g : ℂ → Y)
    (hg : ContMDiffOn (J ℂ) (H n) ∞ g (closedBall 0 3))
    (hEmb : IsClosedEmbedding (fun z : closedBall (0 : ℂ) 3 => g z.val))
    (hEq : EqOn g (F.comp complexSphereInverseAffineChart) (closedBall 0 3 \ ball 0 2))
    (hAvoid : Disjoint (g '' ball 0 2) (range (S.capNormalDisk i q)))
    (hBelt : MapsTo g (closedBall 0 3) (⋃ j, range (S.beltSphere hb j))ᶜ) :
    ∃ G : C(OnePoint ℂ, Y),
      IsClosedEmbedding G ∧
      (∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
        G (z : OnePoint ℂ) = S.capNormalDisk i q
          ⟨smallCapRadius r • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < smallCapRadius r)]
            exact (show smallCapRadius r * ‖z‖ < r by dsimp [smallCapRadius, R₀]; nlinarith).trans hrb)⟩) ∧
      (∀ z : ℂ, ‖z‖ < 1 → G (complexSphereInverseAffineChart z) = g (R₀ • z)) ∧
      G ((0 : ℂ) : OnePoint ℂ) = S.beltSphere hb i q ∧
      ∀ j z v, G z = S.beltSphere hb j v →
        j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ v = q := by
  obtain ⟨G, hEmbG, hLeft, hRight, hZero, _, hUnique⟩ :=
    S.exists_embedded_dual_sphere_of_outer_disk_with_full_right_mark hb i q hr hrb F hF
      g hg hEmb hEq hAvoid hBelt
  exact ⟨G, hEmbG, hLeft, hRight, hZero, hUnique⟩

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
