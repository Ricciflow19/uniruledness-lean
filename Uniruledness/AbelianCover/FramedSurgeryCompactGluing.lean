import Uniruledness.AbelianCover.CollaredOpenOverlapGluing
import Uniruledness.AbelianCover.FramedSurgeryAnnulus
import Uniruledness.AbelianCover.FramedSurgeryRadialCutoff

/-! The compact Hausdorff space obtained by attaching a framed surgery handle. -/

namespace Uniruledness.AbelianCover

open Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E V M : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [T2Space M] [CompactSpace M]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- A framed tubular embedding in a compact Hausdorff space gives a compact
Hausdorff surgery gluing along the annulus, with exactly matched radii. -/
theorem exists_framedSurgery_compactHausdorff_of_cutoff
    {A H : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ A H)
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTubeSmooth : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) I ∞ tube tube.source)
    (hTubeInvSmooth : ContMDiffOn I ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b)) :
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
      ∃ e : OpenPartialHomeomorph U D,
        (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        (∀ x ∈ e.source, ∃ (t : ℝ) (p : Sphere E) (q : Sphere V),
          t ∈ Ioo (Real.log a) (Real.log b) ∧ x.1 = tube (p, Real.exp t • (q : V)) ∧
          (e x).1 = (Real.exp t • (p : E), q)) ∧
        ContMDiffOn I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ e e.source ∧
        ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ e.symm e.target ∧
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
        ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) := by
  have hab := hac.trans hcb
  have hb := ha.trans hab
  obtain ⟨swap, hSwapSource, hSwapTarget, hSwap, hSwapFwd, hSwapInv⟩ :=
    exists_framed_surgeryAnnulus_swap (m := m) (n := n) p₀ q₀ ha hab
  let F := tube.symm.trans swap
  have hMono : swap.source ⊆ tube.source := by
    rw [hSwapSource, hTube]
    exact prod_mono Subset.rfl fun v hv => by
      rw [mem_ball, dist_zero_right]
      exact hv.2.trans hbr
  have hFSource : F.source = ρ ⁻¹' Ioo a b := by
    rw [show F.source = _ from OpenPartialHomeomorph.trans_source tube.symm swap]
    ext x
    constructor
    · rintro ⟨hx, hxSwap⟩
      have hv : ‖(tube.symm x).2‖ ∈ Ioo a b := by rw [hSwapSource] at hxSwap; exact hxSwap.2
      have hrx := hRadius (tube.symm x).1 (tube.symm x).2 hv.2.le
      change ρ (tube (tube.symm x)) = ‖(tube.symm x).2‖ at hrx
      rw [tube.right_inv hx] at hrx
      change ρ x ∈ Ioo a b
      rwa [hrx]
    · intro hx
      have hx' : ρ x ∈ Ioo a b := hx
      have hxB : x ∈ ρ ⁻¹' Iio b := hx'.2
      rw [hBelow] at hxB
      obtain ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩ := hxB
      have hv' : ‖v‖ < b := by simpa only [mem_ball, dist_zero_right] using hv
      have hSource : (p, v) ∈ tube.source := by
        rw [hTube]
        exact ⟨mem_univ _, ball_subset_ball hbr.le hv⟩
      refine ⟨tube.map_source hSource, ?_⟩
      change tube.symm (tube (p, v)) ∈ swap.source
      rw [tube.left_inv hSource, hSwapSource]
      refine ⟨mem_univ _, ?_, hv'⟩
      rw [← hRadius p v hv'.le]
      exact hx'.1
  have hFTarget : F.target = {u : E | ‖u‖ ∈ Ioo a b} ×ˢ univ := by
    calc
      F.target = swap '' (swap.source ∩ tube.source) := OpenPartialHomeomorph.trans_target'' tube.symm swap
      _ = swap.target := by rw [inter_eq_left.mpr hMono, swap.image_source_eq_target]
      _ = _ := hSwapTarget
  have hFRad (x : M) (hx : x ∈ F.source) : ρ x = ‖(F x).1‖ := by
    have hx' : x ∈ tube.target ∩ tube.symm ⁻¹' swap.source := hx
    have hy : ‖(tube.symm x).2‖ ∈ Ioo a b := by
      have h := hx'.2
      rw [hSwapSource] at h
      exact h.2
    have hZ := hRadius (tube.symm x).1 (tube.symm x).2 hy.2.le
    change ρ (tube (tube.symm x)) = _ at hZ
    rw [tube.right_inv hx'.1] at hZ
    change ρ x = ‖(swap (tube.symm x)).1‖
    rw [(hSwap _ hx'.2).1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      norm_eq_of_mem_sphere, mul_one]
    exact hZ
  let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
  let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b},
    isOpen_lt continuous_fst.norm continuous_const⟩
  have hUN : Nonempty U := by
    have hv : ‖c • (q₀ : V)‖ = c := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hac), norm_eq_of_mem_sphere, mul_one]
    have hp : a < ρ (tube (p₀, c • (q₀ : V))) := by
      have hb' : ‖c • (q₀ : V)‖ ≤ b := hv.symm ▸ hcb.le
      rw [hRadius _ _ hb', hv]
      exact hac
    exact ⟨⟨_, hp⟩⟩
  have hDN : Nonempty D :=
    ⟨⟨(0, q₀), show ‖(0 : E)‖ < b from by rw [norm_zero]; exact hb⟩⟩
  let L := F.subtypeRestr hUN
  let R := D.openPartialHomeomorphSubtypeCoe hDN
  let e := L.trans R.symm
  have hLSource : L.source = {x | ρ x.1 < b} := by
    rw [F.subtypeRestr_source hUN, hFSource]
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  have hLTarget : L.target = F.target := by
    apply subset_antisymm (F.subtypeRestr_target_subset hUN)
    intro y hy
    have hx : F.symm y ∈ F.source := F.map_target hy
    have hxU : F.symm y ∈ U := by
      rw [hFSource] at hx
      exact hx.1
    have hL : (⟨F.symm y, hxU⟩ : U) ∈ L.source := by rw [F.subtypeRestr_source hUN]; exact hx
    exact (F.right_inv hy) ▸ L.map_source hL
  have hESource : e.source = {x | ρ x.1 < b} := by
    rw [OpenPartialHomeomorph.trans_source L R.symm, hLSource]
    ext x
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    have h := L.map_source (hLSource.symm ▸ hx)
    rw [hLTarget, hFTarget] at h
    change L x ∈ R.target
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact h.1.2
  have hETarget : e.target = {y | a < ‖y.1.1‖} := by
    rw [OpenPartialHomeomorph.trans_target L R.symm, hLTarget, hFTarget]
    ext y
    change (True ∧ ((a < ‖y.1.1‖ ∧ ‖y.1.1‖ < b) ∧ True)) ↔ a < ‖y.1.1‖
    simp only [true_and, and_true]
    exact ⟨And.left, fun h => ⟨h, y.2⟩⟩
  have hEComp (x : U) (hx : x ∈ e.source) : (e x).1 = F x.1 :=
    R.right_inv (show L x ∈ R.target from hx.2)
  have hEInvComp (y : D) (hy : y ∈ e.target) : (e.symm y).1 = F.symm y.1 :=
    F.subtypeRestr_symm_apply hUN (show y.1 ∈ L.target from hy.2)
  have hSIn (x : U) (hx : x ∈ e.source) : x.1 ∈ F.source := by
    have h := hx.1
    change x ∈ L.source at h
    rw [F.subtypeRestr_source hUN] at h
    exact h
  have hTIn (y : D) (hy : y ∈ e.target) : y.1 ∈ F.target :=
    hLTarget ▸ (show y.1 ∈ L.target from hy.2)
  have hE (x : U) (hx : x ∈ e.source) : ρ x.1 = ‖(e x).1.1‖ := by
    rw [hEComp x hx]
    exact hFRad x.1 (hSIn x hx)
  have hESwap (x : U) (hx : x ∈ e.source) : let z := tube.symm x.1;
      (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2 := by
    have hz : x.1 ∈ F.source := hSIn x hx
    have hz' : (tube.symm x.1) ∈ swap.source := hz.2
    obtain ⟨h₁, h₂⟩ := hSwap _ hz'
    have hr : ρ x.1 = ‖(tube.symm x.1).2‖ := by
      rw [hFRad x.1 hz]
      change ‖(swap (tube.symm x.1)).1‖ = _
      rw [h₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere, mul_one]
    rw [hEComp x hx, hr]
    exact ⟨h₁, h₂⟩
  have hCylinder (x : U) (hx : x ∈ e.source) : ∃ (t : ℝ) (p : Sphere E) (q : Sphere V),
      t ∈ Ioo (Real.log a) (Real.log b) ∧ x.1 = tube (p, Real.exp t • (q : V)) ∧
      (e x).1 = (Real.exp t • (p : E), q) := by
    let z := tube.symm x.1
    have hxT : x.1 ∈ tube.target := (hSIn x hx).1
    have hRad := hESwap x hx
    have hSwapZ : z ∈ swap.source := (hSIn x hx).2
    have hNorm : ‖z.2‖ ∈ Ioo a b := by rw [hSwapSource] at hSwapZ; exact hSwapZ.2
    have hNormPos : 0 < ‖z.2‖ := ha.trans hNorm.1
    have hρz : ρ x.1 = ‖z.2‖ := by
      have h := hRadius z.1 z.2 hNorm.2.le
      change ρ (tube (tube.symm x.1)) = ‖z.2‖ at h
      rwa [tube.right_inv hxT] at h
    let t := Real.log ‖z.2‖
    let q : Sphere V := ⟨‖z.2‖⁻¹ • z.2, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNormPos), inv_mul_cancel₀ hNormPos.ne'])⟩
    refine ⟨t, z.1, q, ⟨Real.log_lt_log ha hNorm.1, Real.log_lt_log hNormPos hNorm.2⟩, ?_, ?_⟩
    · have hv : Real.exp t • (q : V) = z.2 := by
        change Real.exp (Real.log ‖z.2‖) • (‖z.2‖⁻¹ • z.2) = z.2
        rw [Real.exp_log hNormPos, smul_smul, mul_inv_cancel₀ hNormPos.ne', one_smul]
      rw [hv]
      exact (tube.right_inv hxT).symm
    · rw [show Real.exp t = ‖z.2‖ from Real.exp_log hNormPos]
      apply Prod.ext (hρz ▸ hRad.1)
      apply Subtype.ext
      change ((e x).1.2 : V) = ‖z.2‖⁻¹ • z.2
      rw [← hρz]
      exact hRad.2
  have hFwd : ContMDiffOn I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ F F.source :=
    hSwapFwd.comp (hTubeInvSmooth.mono inter_subset_left) (fun _ hx => hx.2)
  have hInv : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ F.symm F.target :=
    hTubeSmooth.comp (hSwapInv.mono inter_subset_left) (fun _ hx => hx.2)
  have hEFwd : ContMDiffOn I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ e e.source := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff D e e.source x).mp
    have hLocal := hFwd.comp (contMDiff_subtype_val (U := U) (I := I)).contMDiffOn (fun z hz => hSIn z hz)
    exact (hLocal x hx).congr hEComp (hEComp x hx)
  have hEInv : ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ e.symm e.target := by
    intro y hy
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
    have hLocal := hInv.comp (contMDiff_subtype_val (U := D) (I := (𝓘(ℝ, E)).prod (𝓡 n))).contMDiffOn
      (fun z hz => hTIn z hz)
    exact (hLocal y hy).congr hEInvComp (hEInvComp y hy)
  have hK := isCompact_radialExterior_cutoff ρ hρ hac
  have : CompactSpace (Sphere V) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hDcut : IsCompact {y : D | ‖y.1.1‖ ≤ c} := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have hIm : Subtype.val '' {y : D | ‖y.1.1‖ ≤ c} =
        closedBall (0 : E) c ×ˢ (univ : Set (Sphere V)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        change ‖x.1.1‖ ≤ c at hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx, mem_univ _⟩
      · rintro ⟨hy, _⟩
        have hy' : ‖y.1‖ ≤ c := by simpa only [mem_closedBall, dist_zero_right] using hy
        exact ⟨⟨y, hy'.trans_lt hcb⟩, hy', rfl⟩
    rw [hIm]
    exact (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨hCompact, hT2⟩ := collaredOpenOverlapGlue_compactHausdorff e (ρ ∘ Subtype.val) (fun y => ‖y.1.1‖)
    (hρ.comp continuous_subtype_val) (continuous_fst.comp continuous_subtype_val).norm
    a c b hac hcb (fun y => y.2) hESource hETarget hE hK hDcut
  exact ⟨e, hRadius, hESource, hETarget, hE, hESwap, hCylinder, hEFwd, hEInv, hCompact, hT2, hBelow⟩

/-- Form framed surgery using a radial cutoff on the original tube. -/
theorem exists_framedSurgery_compactHausdorff_with_cutoff
    {A H : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ A H)
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTubeSmooth : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) I ∞ tube tube.source)
    (hTubeInvSmooth : ContMDiffOn I ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r) :
    ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
      ∃ e : OpenPartialHomeomorph U D,
        (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        (∀ x ∈ e.source, ∃ (t : ℝ) (p : Sphere E) (q : Sphere V),
          t ∈ Ioo (Real.log a) (Real.log b) ∧ x.1 = tube (p, Real.exp t • (q : V)) ∧
          (e x).1 = (Real.exp t • (p : E), q)) ∧
        ContMDiffOn I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ e e.source ∧
        ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ e.symm e.target ∧
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) ∧
        ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b) := by
  have : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨ρ, hρ, hRadius, hBelow⟩ := exists_framedTube_radial_cutoff tube hTube hbr
  obtain ⟨e, hRadius', hES, hET, hE, hSwap, hCylinder, he, hei, hC, hT, hBelow'⟩ :=
    exists_framedSurgery_compactHausdorff_of_cutoff I (m := m) (n := n) p₀ q₀ tube hTubeSmooth hTubeInvSmooth
      ha hac hcb hbr hTube ρ hρ hRadius (hBelow b le_rfl)
  exact ⟨ρ, hρ, e, hRadius', hES, hET, hE, hSwap, hCylinder, he, hei, hC, hT, hBelow'⟩

/-- The surgery is compact Hausdorff with both parametrizations smooth
and the actual radii matched on the gluing overlap. -/
theorem exists_framedSurgery_compactHausdorff
    {A H : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ A H)
    {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
    (p₀ : Sphere E) (q₀ : Sphere V) (tube : OpenPartialHomeomorph (Sphere E × V) M)
    (hTubeSmooth : ContMDiffOn ((𝓡 m).prod (𝓘(ℝ, V))) I ∞ tube tube.source)
    (hTubeInvSmooth : ContMDiffOn I ((𝓡 m).prod (𝓘(ℝ, V))) ∞ tube.symm tube.target)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r) :
    ∃ (ρ : M → ℝ) (hρ : Continuous ρ),
      let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
      let D : Opens (E × Sphere V) := ⟨{x | ‖x.1‖ < b}, isOpen_lt continuous_fst.norm continuous_const⟩
      ∃ e : OpenPartialHomeomorph U D,
        (∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖) ∧
        e.source = {x | ρ x.1 < b} ∧ e.target = {y | a < ‖y.1.1‖} ∧
        (∀ x ∈ e.source, ρ x.1 = ‖(e x).1.1‖) ∧
        (∀ x ∈ e.source, let z := tube.symm x.1;
          (e x).1.1 = ρ x.1 • (z.1 : E) ∧ ((e x).1.2 : V) = (ρ x.1)⁻¹ • z.2) ∧
        (∀ x ∈ e.source, ∃ (t : ℝ) (p : Sphere E) (q : Sphere V),
          t ∈ Ioo (Real.log a) (Real.log b) ∧ x.1 = tube (p, Real.exp t • (q : V)) ∧
          (e x).1 = (Real.exp t • (p : E), q)) ∧
        ContMDiffOn I ((𝓘(ℝ, E)).prod (𝓡 n)) ∞ e e.source ∧
        ContMDiffOn ((𝓘(ℝ, E)).prod (𝓡 n)) I ∞ e.symm e.target ∧
        CompactSpace (OpenOverlapGlue e) ∧ T2Space (OpenOverlapGlue e) := by
  obtain ⟨ρ, hρ, e, hRadii, hSrc, hTgt, hRad, hSwap, hCyl, hF, hG, hCompact, hT2, _⟩ :=
    exists_framedSurgery_compactHausdorff_with_cutoff I (m := m) (n := n) p₀ q₀ tube hTubeSmooth hTubeInvSmooth
      ha hac hcb hbr hTube
  exact ⟨ρ, hρ, e, hRadii, hSrc, hTgt, hRad, hSwap, hCyl, hF, hG, hCompact, hT2⟩

end

end Uniruledness.AbelianCover
