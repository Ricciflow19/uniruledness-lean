import Uniruledness.AbelianCover.FramedSurgeryCylinderCharts
import Uniruledness.AbelianCover.FramedSurgeryCompactGluing

/-! A shared smooth parametrization of the actual framed surgery overlap. -/

namespace Uniruledness.AbelianCover

open Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

/-- A smooth partial homeomorphism whose image lies in an open submanifold
can be regarded as a smooth partial homeomorphism to that submanifold. -/
theorem exists_smoothChart_restrictTarget {P M E F H K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace H P] [ChartedSpace K M]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (e : OpenPartialHomeomorph P M) (U : Opens M) (hU : Nonempty U) (hSub : e.target ⊆ U)
    (he : ContMDiffOn I J ∞ e e.source) (he' : ContMDiffOn J I ∞ e.symm e.target) :
    ∃ F : OpenPartialHomeomorph P U, F.source = e.source ∧
      (∀ x ∈ F.source, (F x).1 = e x) ∧
      ContMDiffOn I J ∞ F F.source ∧ ContMDiffOn J I ∞ F.symm F.target := by
  let u := U.openPartialHomeomorphSubtypeCoe hU
  let F := e.trans u.symm
  have hS : F.source = e.source := by
    rw [show F.source = e.source ∩ e ⁻¹' u.target from OpenPartialHomeomorph.trans_source e u.symm,
      Opens.openPartialHomeomorphSubtypeCoe_target]
    exact inter_eq_left.mpr fun x hx => hSub (e.map_source hx)
  have hFwd (x : P) (hx : x ∈ F.source) : (F x).1 = e x := u.right_inv hx.2
  have hInv : ContMDiffOn J I ∞ F.symm F.target := he'.comp (contMDiff_subtype_val (U := U) (I := J)).contMDiffOn
    (fun _ hx => hx.2)
  refine ⟨F, hS, hFwd, ?_, hInv⟩
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff U F F.source x).mp
  exact ((he.mono (hS ▸ Subset.rfl)) x hx).congr hFwd (hFwd x hx)

universe u

variable {E V M A H : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [ChartedSpace H M]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Cylinder (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] :=
  (ℝ × Sphere E) × Sphere V
private abbrev Model (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)

/-- The actual exterior and handle overlap are covered by a shared
smooth logarithmic cylinder, on which the surgery transition is the
identity on all three cylinder coordinates. -/
theorem exists_framedSurgery_commonCylinder
    (I : ModelWithCorners ℝ A H)
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTube : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) I ∞ tube tube.source)
    (hTubeInv : ContMDiffOn I ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a b R : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b ≤ R)
    (hSource : tube.source = univ ×ˢ ball (0 : V) R)
    (ρ : M → ℝ) (hρ : Continuous ρ) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
    ∀ (e : OpenPartialHomeomorph U D)
      (_ : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
      (_ : e.source = {x | ρ x.1 < b})
      (_ : ∀ x ∈ e.source, let z := tube.symm x.1;
        (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2)
      (_ : ∀ x ∈ e.source, ∃ (t : ℝ) (p : Sphere E) (q : Sphere V),
        t ∈ Ioo (Real.log a) (Real.log b) ∧ x.1 = tube (p, Real.exp t • (q : V)) ∧
        (e x).1 = (Real.exp t • (p : E), q)),
    ∃ (F : OpenPartialHomeomorph (Cylinder E V) U) (G : OpenPartialHomeomorph (Cylinder E V) D),
      F.source = {z | z.1.1 ∈ Ioo (Real.log a) (Real.log b)} ∧ G.source = F.source ∧
      F.target = e.source ∧
      (∀ z ∈ F.source, (F z).1 = tube (z.1.2, Real.exp z.1.1 • (z.2 : V))) ∧
      (∀ z ∈ G.source, (G z).1 = (Real.exp z.1.1 • (z.1.2 : E), z.2)) ∧
      EqOn (e ∘ F) G F.source ∧
      ContMDiffOn (Model m n) I ∞ F F.source ∧ ContMDiffOn I (Model m n) ∞ F.symm F.target ∧
      ContMDiffOn (Model m n) ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ G G.source ∧
      ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) (Model m n) ∞ G.symm G.target := by
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
  change ∀ e : OpenPartialHomeomorph U D, _
  intro e hρR hSourceE hSwap hCover
  obtain ⟨F₀, G₀, hF₀, hG₀, hF₀Target, hG₀Target, hF₀Eq, hG₀Eq, hFwd, hFInv, hGwd, hGInv⟩ :=
    exists_framedSurgeryCylinder_charts I (m := m) (n := n) p₀ q₀ tube hTube hTubeInv ha hab hbR hSource
  have hFSub : F₀.target ⊆ U := by
    rw [hF₀Target]
    rintro _ ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩
    change a < ρ (tube (p, v))
    rw [hρR _ _ hv.2.le]
    exact hv.1
  have hGSub : G₀.target ⊆ D := by
    rw [hG₀Target]
    exact fun _ h => h.1.2
  have hStrip : ((Real.log a + Real.log b) / 2) ∈ Ioo (Real.log a) (Real.log b) := by
    have h := Real.log_lt_log ha hab
    exact ⟨by linarith, by linarith⟩
  let z₀ : Cylinder E V := (((Real.log a + Real.log b) / 2, p₀), q₀)
  have hz₀ : z₀ ∈ F₀.source := hF₀.symm ▸ hStrip
  have hUN : Nonempty U := ⟨⟨F₀ z₀, hFSub (F₀.map_source hz₀)⟩⟩
  have hDN : Nonempty D := ⟨⟨G₀ z₀, hGSub (G₀.map_source (hG₀.symm ▸ hz₀))⟩⟩
  obtain ⟨F, hFS, hFEq, hFSm, hFInvSm⟩ := exists_smoothChart_restrictTarget
    (Model m n) I F₀ U hUN hFSub hFwd hFInv
  obtain ⟨G, hGS, hGEq, hGSm, hGInvSm⟩ := exists_smoothChart_restrictTarget
    (Model m n) ((𝓘(ℝ, E)).prod (𝓡 n)) G₀ D hDN hGSub hGwd hGInv
  have hFS' : F.source = {z | z.1.1 ∈ Ioo (Real.log a) (Real.log b)} := hFS.trans hF₀
  have hCommonS : G.source = F.source := hGS.trans (hG₀.trans hFS.symm)
  have hFFormula (z : Cylinder E V) (hz : z ∈ F.source) :
      (F z).1 = tube (z.1.2, Real.exp z.1.1 • (z.2 : V)) := (hFEq z hz).trans (hF₀Eq z)
  have hGFormula (z : Cylinder E V) (hz : z ∈ G.source) :
      (G z).1 = (Real.exp z.1.1 • (z.1.2 : E), z.2) := (hGEq z hz).trans (hG₀Eq z)
  have hR (z : Cylinder E V) (hz : z ∈ F.source) : Real.exp z.1.1 < b := by
    rw [hFS'] at hz
    have h := Real.exp_lt_exp.mpr hz.2
    rwa [Real.exp_log (ha.trans hab)] at h
  have hRad (z : Cylinder E V) (hz : z ∈ F.source) : ρ (F z).1 = Real.exp z.1.1 := by
    have hNorm : ‖Real.exp z.1.1 • (z.2 : V)‖ = Real.exp z.1.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eq_of_mem_sphere, mul_one]
    rw [hFFormula z hz, hρR _ _ ((hNorm.symm ▸ hR z hz).le), hNorm]
  have hFT : F.target = e.source := by
    rw [← F.image_source_eq_target]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hSourceE]
      change ρ (F z).1 < b
      rw [hRad z hz]
      exact hR z hz
    · intro hx
      obtain ⟨t, p, q, ht, hext, _⟩ := hCover x hx
      let z : Cylinder E V := ((t, p), q)
      have hz : z ∈ F.source := hFS'.symm ▸ ht
      exact ⟨z, hz, Subtype.ext ((hFFormula z hz).trans hext.symm)⟩
  refine ⟨F, G, hFS', hCommonS, hFT, hFFormula, hGFormula, ?_, hFSm, hFInvSm, hGSm, hGInvSm⟩
  intro z hz
  have hz' : F z ∈ e.source := hFT ▸ F.map_source hz
  have hSourceTube : (z.1.2, Real.exp z.1.1 • (z.2 : V)) ∈ tube.source := by
    rw [hSource]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_eq_of_mem_sphere, mul_one]
    exact (hR z hz).trans_le hbR
  obtain ⟨hL, hR'⟩ := hSwap (F z) hz'
  rw [hRad z hz, hFFormula z hz, tube.left_inv hSourceTube] at hL hR'
  apply Subtype.ext
  change (e (F z)).1 = (G z).1
  rw [hGFormula z (hCommonS.symm ▸ hz)]
  refine Prod.ext hL (Subtype.ext ?_)
  rw [hR', smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]

end

end Uniruledness.AbelianCover
