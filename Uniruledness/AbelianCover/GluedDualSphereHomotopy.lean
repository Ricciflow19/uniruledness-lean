import Uniruledness.AbelianCover.EmbeddedDualSphereGluing
import Uniruledness.AbelianCover.CompactifiedComplexScaleHomotopy

/-! Gluing the smoothed outer disk to the smaller cap disk preserves
the free homotopy class of the original marked dual sphere. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev D := closedBall (0 : ℂ) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1
private abbrev R₀ : ℝ := 5 / 2

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 10500000 in
/-- A relative homotopy of the outer disk extends over the
unchanged inner cap after rescaling its radius. The resulting
glued sphere is freely homotopic to the given sphere. -/
theorem glued_dual_sphere_homotopic
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (i : ι) (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b)
    (F G : C(OnePoint ℂ, Y))
    (hF : ∀ z : D, F (wallSphereDiskChart 0 z) = S.beltCrossingDisk q hr hrb i z)
    (g : ℂ → Y) (hg : ContMDiffOn (J ℂ) (H n) ∞ g (closedBall 0 3))
    (hLeft : ∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
      G (z : OnePoint ℂ) = S.capNormalDisk i q ⟨(r / R₀) • z, mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [R₀]; positivity : 0 < r / R₀)]
        exact (show r / R₀ * ‖z‖ < r by dsimp [R₀]; nlinarith).trans hrb)⟩)
    (hRight : ∀ z : D, G (wallSphereDiskChart 1 z) = g (R₀ • z.val))
    (hHom : ((F.comp complexSphereInverseAffineChart).comp (ContinuousMap.subtypeVal (closedBall (0 : ℂ) 3))).HomotopicRel
      ⟨fun z : closedBall (0 : ℂ) 3 => g z.val,
        continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
      (Subtype.val ⁻¹' (closedBall 0 3 \ ball 0 2))) :
    F.Homotopic G := by
  let c : ℝ := R₀⁻¹
  have hc : 0 < c := by dsimp [c, R₀]; norm_num
  have hc₁ : c ≤ 1 := by dsimp [c, R₀]; norm_num
  obtain ⟨H₀, hH₀, hHLeft, hHRight⟩ := exists_complexSphere_scale_homotopy c hc
  let F₁ : C(OnePoint ℂ, Y) := ⟨fun z => F (H₀ (1, z)),
    F.continuous.comp (H₀.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hScale : F.Homotopic F₁ :=
    ⟨⟨F.comp H₀, fun z => congrArg F (hH₀ z), fun _ => rfl⟩⟩
  have hF₁Left (z : D) : F₁ (wallSphereDiskChart 0 z) = G (wallSphereDiskChart 0 z) := by
    have hz := mem_closedBall_zero_iff.mp z.property
    have hz' : ‖z.val‖ < 5 / 4 := hz.trans_lt (by norm_num)
    have hcZ : ‖c • z.val‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_of_le_one_right hc.le hz).trans hc₁
    let w : D := ⟨c • z.val, mem_closedBall_zero_iff.mpr hcZ⟩
    change F (H₀ (1, wallSphereDiskChart 0 z)) = G (z.val : OnePoint ℂ)
    rw [hHLeft]
    change F (wallSphereDiskChart 0 w) = _
    rw [hF, hLeft z.val hz']
    change S.cap i ⟨(r • w.val, q), _⟩ = S.cap i ⟨((r / R₀) • z.val, q), _⟩
    apply congrArg (S.cap i)
    apply Subtype.ext
    apply Prod.ext
    · change r • c • z.val = (r / R₀) • z.val
      rw [smul_smul]
      rfl
    · rfl
  have hF₁Right (z : D) : F₁ (wallSphereDiskChart 1 z) =
      F (complexSphereInverseAffineChart (R₀ • z.val)) := by
    change F (H₀ (1, wallSphereDiskChart 1 z)) = _
    rw [hHRight, show c⁻¹ = R₀ from inv_inv _]
  let K := closedBall (0 : ℂ) 3
  let L := K \ ball 0 2
  let scale (z : D) : K := ⟨R₀ • z.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [R₀])]
    exact (mul_le_of_le_one_right (by norm_num [R₀]) (mem_closedBall_zero_iff.mp z.property)).trans (by norm_num [R₀]))⟩
  have hScaleC : Continuous scale := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun z : D => z.val)).const_smul R₀
  obtain ⟨H₁⟩ := hHom
  let In : C(I × D, Y) := ⟨fun z => G (wallSphereDiskChart 0 z.2),
    G.continuous.comp ((wallSphereDiskChart 0).continuous.comp continuous_snd)⟩
  let Out : C(I × D, Y) := ⟨fun z => H₁ (z.1, scale z.2),
    H₁.continuous.comp (continuous_fst.prodMk (hScaleC.comp continuous_snd))⟩
  have hEquator (t : I) (z : Circle) : In (t, exceptionalWallLeftBoundary z) =
      Out (t, exceptionalWallRightBoundary z) := by
    let w := exceptionalWallRightBoundary z
    have hN : ‖R₀ • w.val‖ = R₀ := by
      change ‖(R₀ • z.val⁻¹ : ℂ)‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [R₀]), norm_inv,
        mem_sphere_zero_iff_norm.mp z.property, inv_one, mul_one]
    have hFixed : scale w ∈ Subtype.val ⁻¹' L := by
      refine ⟨(scale w).property, ?_⟩
      intro ht
      exact (show ¬ R₀ < 2 by norm_num [R₀]) (hN ▸ mem_ball_zero_iff.mp ht)
    change G (wallSphereDiskChart 0 (exceptionalWallLeftBoundary z)) = H₁ (t, scale w)
    rw [H₁.eq_fst t hFixed]
    change G (wallSphereDiskChart 0 (exceptionalWallLeftBoundary z)) =
      F (complexSphereInverseAffineChart (R₀ • w.val))
    exact (hF₁Left (exceptionalWallLeftBoundary z)).symm.trans
      ((congrArg F₁ (wallSphereDiskChart_equator z).symm).trans (hF₁Right w))
  obtain ⟨H₂, hHIn, hHOut⟩ := exists_twoDiskSphere_map_family In Out hEquator
  have hG : F₁.Homotopic G := by
    refine ⟨⟨H₂, ?_, ?_⟩⟩
    · intro z
      change H₂ (0, z) = F₁ z
      rcases wallSphereDiskChart_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hHIn]
        exact (hF₁Left w).symm
      · rw [hHOut]
        change H₁ (0, scale w) = _
        rw [H₁.apply_zero]
        exact (hF₁Right w).symm
    · intro z
      change H₂ (1, z) = G z
      rcases wallSphereDiskChart_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [hHIn]
        rfl
      · rw [hHOut]
        change H₁ (1, scale w) = _
        rw [H₁.apply_one]
        exact (hRight w).symm
  exact hScale.trans hG

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
