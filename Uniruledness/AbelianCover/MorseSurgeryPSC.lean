import Uniruledness.AbelianCover.MorseSurgeryRealization
import Uniruledness.AbelianCover.RadialMorseSurgeryGluing
import Uniruledness.AbelianCover.SurgeryTubeNormalComparison
import Uniruledness.AbelianCover.FramedSurgeryTransitionCoordinates
import Uniruledness.AbelianCover.AlignedTubeRadius
import Uniruledness.AbelianCover.DiffeomorphismPSC

/-! Positive scalar curvature survives a single Morse critical value
when the attaching sphere has codimension at least three. -/

namespace Uniruledness.AbelianCover

open Bundle Function Matrix Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {I J K M E V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [hDimE : Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]
  {f : M → ℝ} {c t : ℝ} {d : ℕ}

private abbrev Sphere (V : Type) [NormedAddCommGroup V] := sphere (0 : V) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Model (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Level (f : M → ℝ) (h : ℝ) := {x // f x = h}
private abbrev Coord (J : Type) (n : ℕ) := J ⊕ Fin n → ℝ
private abbrev SurgeryModel (J : Type) [Fintype J] (n : ℕ) := Model (Coord J n)
private abbrev LevelModel (d : ℕ) := Model (Fin d → ℝ)
private abbrev NativeMetric (J : Type) [Fintype J] (P : Type) [TopologicalSpace P]
    [ChartedSpace (J → ℝ) P] [IsManifold (Model (J → ℝ)) ∞ P] :=
  ContMDiffRiemannianMetric (Model (J → ℝ)) ∞ (J → ℝ) (TangentSpace (M := P) (Model (J → ℝ)))

set_option maxHeartbeats 11500000 in
set_option synthInstance.maxHeartbeats 260000 in
include hDimE in
/-- If a compact lower regular level has a PSC metric, so does the
upper regular level across a single Morse critical value of forward
surgery codimension at least three. -/
theorem exists_pscMetric_across_morseSurgery
    (hf : ContMDiff (Model (I → ℝ)) (Model ℝ) ∞ f)
    (A : RegularLevelAtlas (I := I) f (c - t) d) (B : RegularLevelAtlas (I := I) f (c + t) d)
    [CompactSpace (Level f (c - t))]
    (e : OpenPartialHomeomorph M (E × V))
    (he : ContMDiffOn (Model (I → ℝ)) (Model (E × V)) ∞ e e.source)
    (hei : ContMDiffOn (Model (E × V)) (Model (I → ℝ)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    {l u r₀ r₃ Rmax : ℝ}
    (ha : c - t ∈ Ioo l u) (hb : c + t ∈ Ioo l u)
    (ht : 0 < t) (hr₀ : 0 < r₀) (hr₃ : 0 < r₃)
    (hOuter : morseSurgeryRadius t r₃ ≤ Rmax) (hMax : Rmax < r₀ ^ 2)
    (hChart : ball (0 : E × V) r₀ ⊆ e.target)
    (hComp : IsCompact (f ⁻¹' Icc l u))
    (hRegular : ∀ x, f x ∈ Icc l u → x ≠ e.symm 0 →
      mfderiv (Model (I → ℝ)) (Model ℝ) f x ≠ 0)
    (L : (Fin d → ℝ) ≃L[ℝ] Coord J n)
    (eDisk : (J → ℝ) ≃L[ℝ] E) (hDisk : ∀ x y, ⟪eDisk x, eDisk y⟫_ℝ = x ⬝ᵥ y)
    (b : (K → ℝ) ≃L[ℝ] V) (hbasis : ∀ x y, ⟪b x, b y⟫_ℝ = x ⬝ᵥ y)
    (hn : 1 < n) (p₀ : Sphere E) (q₀ : Sphere V) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI := B.chartedSpace
    letI := B.isManifold
    ∀ (G : NativeMetric (Fin d) (Level f (c - t))),
      (∀ x, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Fin d → ℝ) x x)) →
      ∃ G' : NativeMetric (Fin d) (Level f (c + t)), ∀ x,
        positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G' x) (chartAt (Fin d → ℝ) x x) := by
  let Lower := Level f (c - t)
  let Upper := Level f (c + t)
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  intro G hG
  obtain ⟨ρ₀, _, hExact, hInside⟩ := exists_smoothMorseRadiusCutoff e he hr₀ hMax hChart
  obtain ⟨T, hTS, _, hT, hTi, hTE⟩ :=
    exists_negativeMorseLevelPiece (m := m) A e he hei hHeight ρ₀ ht hr₀ hr₃ hMax hOuter hChart hExact hInside p₀
  let : ChartedSpace (Coord J n) Lower := realLinearChartedSpace (M := Lower) L
  let : IsManifold (SurgeryModel J n) ∞ Lower := realLinearChartedSpace_isManifold (M := Lower) (n := ∞) L
  let Q : Lower ≃ₘ^∞⟮SurgeryModel J n, LevelModel d⟯ Lower :=
    { toEquiv := Equiv.refl _
      contMDiff_toFun := contMDiff_id_from_realLinearChartedSpace (M := Lower) L
      contMDiff_invFun := contMDiff_id_to_realLinearChartedSpace (M := Lower) L }
  let G₀ := diffeomorphPullbackRiemannianMetric Q G
  have hG₀ (x : Lower) :
      positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G₀ x) (chartAt (Coord J n) x x) :=
    diffeomorphPullbackRiemannianMetric_positive Q G x (hG (Q x))
  have hT₀ : ContMDiffOn ((𝓡 m).prod (Model V)) (SurgeryModel J n) ∞ T T.source :=
    Q.symm.contMDiff.comp_contMDiffOn hT
  have hTi₀ : ContMDiffOn (SurgeryModel J n) ((𝓡 m).prod (Model V)) ∞ T.symm T.target :=
    hTi.comp Q.contMDiff.contMDiffOn (fun _ h => h)
  have hZero (p : Sphere E) : (p, (0 : V)) ∈ T.source := by
    rw [hTS]
    exact ⟨mem_univ _, mem_ball_self hr₃⟩
  obtain ⟨r, tube, D, hr, hTube, hAlign, _, _, hSurgery⟩ :=
    exists_surgeryPSC_alignedToTube_withRadius G₀ T hT₀ hTi₀ hZero hG₀ eDisk hDisk b hbasis hn p₀ q₀
  obtain ⟨R, tube', hR, _, hTube', ⟨C⟩, τ, hτ, hEx, hCut, hBelow, g, hg, hgi, hGS, hSwap,
    _, _, G₁, hG₁⟩ := hSurgery
  let a := Real.exp 1
  let b' := Real.exp 2
  have ha₀ : 0 < a := Real.exp_pos _
  have hab : a < b' := Real.exp_lt_exp.mpr (by norm_num)
  let r₁ := C.radius a
  let r₂ := C.radius b'
  have hr₁ : 0 < r₁ := C.positive a ha₀
  have h12 : r₁ < r₂ := C.strictMonoOn ha₀ (ha₀.trans hab) hab
  have hq : ‖(q₀ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp q₀.2
  have hr₂r : r₂ < r := C.radius_lt_of_ray hTube hTube' p₀ q₀ hq (ha₀.trans hab) hR
  have hr3 : r < r₃ := by
    have hnq : ‖r • (q₀ : V)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hq, mul_one]
    have hIn := (hAlign p₀ (r • (q₀ : V)) hnq.le).1
    rw [hTS] at hIn
    exact hnq.symm.trans_lt (mem_ball_zero_iff.mp hIn.2)
  have h23 := hr₂r.trans hr3
  obtain ⟨ρ, hρ, T₁, H, hT₁S, hT₁T, hHS, hHT, _, _, hH, hHi, hRadT, hRadH, hT₁E, _,
    F, hFExt, hFMatch⟩ :=
    exists_morseSurgeryTransition_of_room (m := m) (n := n) f hf A B e he hei hHeight ha hb ht hr₀
      hr₁ h12 h23 hOuter hMax hChart hComp hRegular p₀ q₀
  let Δ := D.trans Q
  have hΔ (p : Sphere E) (v : V) (hv : ‖v‖ ≤ r) : Δ (tube (p, v)) = T₁ (p, v) := by
    have h₀ := (hAlign p v hv).1
    have h₁ : (p, v) ∈ T₁.source := by
      rw [hT₁S]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt hr3)⟩
    exact ((hAlign p v hv).2).trans (Subtype.ext ((hTE _ h₀).trans (hT₁E _ h₁).symm))
  have hDiskImage := C.aligned_closedDisk hTube hTube' (Δ : Lower → Lower) T₁ hΔ ha₀ (hab.trans hR)
  have hLowerEx := morseSurgeryExterior_eq_compl_closedDisk T₁ ρ hr₁ (h12.trans h23) hT₁S hT₁T hRadT
  let U : Opens Lower := ⟨{x | a < τ x}, isOpen_lt continuous_const hτ⟩
  let W : Opens Lower := ⟨{x | morseSurgeryRadius t r₁ < ρ x.1},
    isOpen_lt continuous_const (hρ.continuous.comp continuous_subtype_val)⟩
  let W' : Opens Upper := ⟨{x | morseSurgeryRadius t r₁ < ρ x.1},
    isOpen_lt continuous_const (hρ.continuous.comp continuous_subtype_val)⟩
  have hΔMem (x : Lower) : Δ x ∈ W ↔ x ∈ U := by
    change Δ x ∈ {y : Lower | morseSurgeryRadius t r₁ < ρ y.1} ↔ x ∈ {y : Lower | a < τ y}
    rw [hLowerEx, hEx, ← hDiskImage]
    simp only [mem_compl_iff]
    exact not_congr (by
      constructor
      · rintro ⟨y, hy, heq⟩
        rwa [Δ.injective heq] at hy
      · intro hx
        exact ⟨x, hx, rfl⟩)
  let Δ₀ := diffeomorphRestrictOpens Δ U W hΔMem
  have hWW' (x : W) : ∃ y : W', y.1.1 = F x.1.1 := by
    have h := (hFExt x.1.1).mp ⟨x.1.2, x.2⟩
    exact ⟨⟨⟨F x.1.1, h.1⟩, h.2⟩, rfl⟩
  have hW'W (y : W') : ∃ x : W, y.1.1 = F x.1.1 := by
    have hEq := F.apply_symm_apply y.1.1
    have h := (hFExt (F.symm y.1.1)).mpr (hEq.symm ▸ ⟨y.1.2, y.2⟩)
    exact ⟨⟨⟨F.symm y.1.1, h.1⟩, h.2⟩, hEq.symm⟩
  let F₀ := A.restrictOpenDiffeomorph B W W' F hWW' hW'W
  let j : U → Upper := Subtype.val ∘ (Δ₀.trans F₀)
  have hj (x : U) : (j x).1 = F (Δ x.1).1 :=
    A.restrictOpenDiffeomorph_apply B W W' F hWW' hW'W (Δ₀ x)
  have hjInj : Injective j := Subtype.val_injective.comp (Δ₀.trans F₀).injective
  have hjLocal : IsLocalDiffeomorph (SurgeryModel J n) (LevelModel d) ∞ j :=
    isLocalDiffeomorph_inclusion_comp_diffeomorph W' (Δ₀.trans F₀)
  have hjRange : range j = {x : Upper | morseSurgeryRadius t r₁ < ρ x.1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ((Δ₀.trans F₀) y).2
    · intro hx
      obtain ⟨y, hy⟩ := (Δ₀.trans F₀).surjective ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
  obtain ⟨hGT, hPolar⟩ :=
    framedSurgeryTransition_target_and_polar tube' ha₀ hab hR hTube' τ hτ hCut hBelow g hGS hSwap
  have hAnn (x : U) (hx : x ∈ g.source) : ∃ (s : ℝ) (p : Sphere E) (q : Sphere V),
      s ∈ Ioo a b' ∧ (g x).1 = (s • (p : E), q) ∧ j x = H (C.radius s • (p : E), q) := by
    obtain ⟨s, p, q, hs, hX, hSwap'⟩ := hPolar x hx
    have hs₀ := ha₀.trans hs.1
    have hrad : C.radius s ∈ Ioo r₁ r₂ :=
      ⟨C.strictMonoOn ha₀ hs₀ hs.1, C.strictMonoOn hs₀ (ha₀.trans hab) hs.2⟩
    have hRay := C.aligned_ray hTube hTube' (Δ : Lower → Lower) T₁ hΔ p q
      (mem_sphere_zero_iff_norm.mp q.2) hs₀ (hs.2.trans hR)
    refine ⟨s, p, q, hs, hSwap', Subtype.ext ?_⟩
    rw [hj, hX, hRay]
    exact hFMatch _ hrad p q
  obtain ⟨C₁, hC₀, hCRay⟩ := C.exists_handleDiffeomorph (W := E) q₀
  obtain ⟨Z, _, _⟩ := exists_radialMorseSurgeryGlue_diffeomorph eDisk ha₀ hab C.radius C.positive C.strictMonoOn
    C₁ hC₀ hCRay g hGT (fun x : Upper => ρ x.1) j hjInj hjLocal hjRange H hHS hHT hH hHi hRadH hAnn hg hgi
  let Handle := nativeSurgeryHandleOpen (E := E) (V := V) b'
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold (Model (E × Euc n)) ω (E × Sphere V) := productSelf_isManifold
  let : ChartedSpace (Coord J n) Handle := realLinearChartedSpace (M := Handle) (nativeSurgeryHandleBasis eDisk n).symm
  let : IsManifold (SurgeryModel J n) ∞ Handle :=
    realLinearChartedSpace_isManifold (M := Handle) (n := ∞) (nativeSurgeryHandleBasis eDisk n).symm
  let : ChartedSpace (Coord J n) (OpenOverlapGlue g) := openOverlapChartedSpace (E := Coord J n) g
  let : IsManifold (SurgeryModel J n) ∞ (OpenOverlapGlue g) := openOverlapGlue_isManifold g hg hgi
  exact ⟨diffeomorphPullbackRiemannianMetric Z.symm G₁,
    fun x => diffeomorphPullbackRiemannianMetric_positive Z.symm G₁ x (hG₁ (Z.symm x))⟩

end

end Uniruledness.AbelianCover
