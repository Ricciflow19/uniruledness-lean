import Uniruledness.AbelianCover.CompactNondecreasingHeightField
import Uniruledness.AbelianCover.CanonicalSmoothOpenOverlap

/-! Smooth fields and their height slopes under open chart identifications. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {D E M N : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold (J E) ∞ N]

/-- Transport the vector at the inverse-chart point by the chart differential. -/
def openChartPushforwardField (e : OpenPartialHomeomorph M N)
    (W : ∀ x : M, TangentSpace (J D) x) (y : N) : TangentSpace (J E) y :=
  mfderiv (J D) (J E) e (e.symm y) (W (e.symm y))

set_option maxHeartbeats 6500000 in
/-- The pushed field is smooth on the chart target whenever the original
field is smooth on the chart source. -/
theorem contMDiffOn_openChartPushforwardField
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    (hei : ContMDiffOn (J E) (J D) ∞ e.symm e.target)
    (W : ∀ x : M, TangentSpace (J D) x)
    (hW : ContMDiffOn (J D) ((J D).prod (J D)) ∞ (fun x => TotalSpace.mk' D x (W x)) e.source) :
    ContMDiffOn (J E) ((J E).prod (J E)) ∞
      (fun y => TotalSpace.mk' E y (openChartPushforwardField (D := D) (E := E) e W y)) e.target := by
  intro y hy
  let H (z : N) := TotalSpace.mk' D (e.symm z) (W (e.symm z))
  have hX := e.map_target hy
  have hH : ContMDiffAt (J E) ((J D).prod (J D)) ∞ H y :=
    (hW.contMDiffAt (e.open_source.mem_nhds hX)).comp y (hei.contMDiffAt (e.open_target.mem_nhds hy))
  have hDe : ContMDiffAt ((J D).prod (J D)) ((J E).prod (J E)) ∞ (tangentMap (J D) (J E) e) (H y) :=
    (he.contMDiffAt (e.open_source.mem_nhds hX)).contMDiffAt_tangentMap (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hDe.comp y hH).congr_of_eventuallyEq
  filter_upwards [e.open_target.eventually_mem hy] with z hz
  change TotalSpace.mk' E z (openChartPushforwardField (D := D) (E := E) e W z) =
    TotalSpace.mk' E (e (e.symm z)) (mfderiv (J D) (J E) e (e.symm z) (W (e.symm z)))
  rw [e.right_inv hz]
  rfl

omit [IsManifold (J D) ∞ M] [IsManifold (J E) ∞ N] in
/-- On the image of the source this is the usual pushforward formula. -/
theorem openChartPushforwardField_apply_source
    (e : OpenPartialHomeomorph M N) (W : ∀ x : M, TangentSpace (J D) x)
    {x : M} (hx : x ∈ e.source) :
    openChartPushforwardField e W (e x) = mfderiv (J D) (J E) e x (W x) := by
  unfold openChartPushforwardField
  rw [e.left_inv hx]

omit [IsManifold (J D) ∞ M] [IsManifold (J E) ∞ N] in
/-- A chart respecting the height preserves the height differential
evaluated on the pushed vector. -/
theorem openChartPushforwardField_heightSlope
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    {f : M → ℝ} {g : N → ℝ} (hg : ContMDiff (J E) R ∞ g)
    (hEq : ∀ x ∈ e.source, g (e x) = f x)
    (W : ∀ x : M, TangentSpace (J D) x) {x : M} (hx : x ∈ e.source) :
    mfderiv (J E) R g (e x) (openChartPushforwardField e W (e x)) =
      mfderiv (J D) R f x (W x) := by
  have hNear : g ∘ e =ᶠ[𝓝 x] f := (e.open_source.eventually_mem hx).mono fun z hz => hEq z hz
  have hD := mfderiv_comp x ((hg (e x)).mdifferentiableAt (by simp))
    ((he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [hNear.mfderiv_eq] at hD
  rw [openChartPushforwardField_apply_source e W hx]
  exact (DFunLike.congr_fun hD (W x)).symm

set_option maxHeartbeats 7900000 in
omit [IsManifold (J D) ∞ M] [IsManifold (J E) ∞ N] in
/-- An embedded open piece can be viewed as one ambient partial
diffeomorphism. Its source is the original open piece in the ambient space. -/
theorem exists_ambient_partialDiffeomorph_of_open_piece
    (U : Opens M) (x₀ : U) (i : U → N)
    (hi : IsLocalDiffeomorph (J D) (J E) ∞ i) (hInj : Injective i) :
    ∃ e : OpenPartialHomeomorph M N,
      e.source = (U : Set M) ∧ e.target = range i ∧
      ContMDiffOn (J D) (J E) ∞ e e.source ∧ ContMDiffOn (J E) (J D) ∞ e.symm e.target ∧
      ∀ x : U, e x.val = i x := by
  let : Nonempty U := ⟨x₀⟩
  let A := opensInclusion_partialDiffeomorph (I := J D) U ⟨x₀⟩
  let B := IsLocalDiffeomorph.partialDiffeomorphOfInjective hi hInj
  let C := A.symm.trans B
  let e := C.toOpenPartialHomeomorph
  let F := IsLocalDiffeomorph.diffeomorphToOpenRange hi hInj
  have hAT : A.target = (U : Set M) := Opens.openPartialHomeomorphSubtypeCoe_target U _
  have hB : B.source = univ := by
    ext x
    change (x ∈ univ ∧ F x ∈ (univ : Set hi.image)) ↔ x ∈ univ
    simp
  have hES : e.source = (U : Set M) := by
    change A.target ∩ A.symm ⁻¹' B.source = (U : Set M)
    rw [hAT, hB, preimage_univ, inter_univ]
  have hE (x : U) : e x.val = i x := by
    have hLeft : A.symm x.val = x := A.left_inv (mem_univ _)
    change B (A.symm x.val) = i x
    rw [hLeft]
    rfl
  have hET : e.target = range i := by
    rw [← e.image_source_eq_target, hES]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (hE ⟨x, hx⟩).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, hE x⟩
  exact ⟨e, hES, hET, C.contMDiffOn_toFun, C.contMDiffOn_invFun, hE⟩

set_option maxHeartbeats 6400000 in
/-- A smooth cutoff supported inside an open chart globalizes the
transported field and preserves compact support. -/
theorem smooth_weighted_openChartPushforward
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn (J D) (J E) ∞ e e.source)
    (hei : ContMDiffOn (J E) (J D) ∞ e.symm e.target)
    (W : ∀ x : M, TangentSpace (J D) x)
    (hW : ContMDiff (J D) ((J D).prod (J D)) ∞ (fun x => TotalSpace.mk' D x (W x)))
    {K L : Set M} (hK : IsCompact K) (hL : IsClosed L) (hLS : L ⊆ e.source)
    (hOff : ∀ x ∉ K, W x = 0)
    (κ : N → ℝ) (hκ : ContMDiff (J E) R ∞ κ)
    (O : Set N) (hO : IsOpen O) (hCover : e.target ∪ O = univ)
    (hZero : ∀ y ∈ O, κ y = 0)
    (hSub : ∀ y ∈ e.target, κ y ≠ 0 → e.symm y ∈ L) :
    let V (y : N) : TangentSpace (J E) y := κ y • openChartPushforwardField (D := D) (E := E) e W y
    IsCompact (e '' (K ∩ L)) ∧
      ContMDiff (J E) ((J E).prod (J E)) ∞ (fun y => TotalSpace.mk' E y (V y)) ∧
      ∀ y ∉ e '' (K ∩ L), V y = 0 := by
  intro V
  have hC := (hK.inter_right hL).image_of_continuousOn (e.continuousOn.mono (inter_subset_right.trans hLS))
  have hVOn : ContMDiffOn (J E) ((J E).prod (J E)) ∞ (fun y => TotalSpace.mk' E y (V y)) e.target :=
    hκ.contMDiffOn.smul_section (contMDiffOn_openChartPushforwardField e he hei W hW.contMDiffOn)
  have hVO : ContMDiffOn (J E) ((J E).prod (J E)) ∞ (fun y => TotalSpace.mk' E y (V y)) O :=
    (contMDiffOn_zeroSection ℝ (TangentSpace (M := N) (J E))).congr fun y hy => by
      change TotalSpace.mk' E y (V y) = TotalSpace.mk' E y (0 : TangentSpace (J E) y)
      dsimp [V]
      rw [hZero y hy, zero_smul]
  refine ⟨hC, contMDiffOn_univ.mp (hCover ▸ hVOn.union_of_isOpen hVO e.open_target hO), ?_⟩
  intro y hy
  by_cases h : κ y = 0
  · simp [V, h]
  · have hyT : y ∈ e.target := by
      rcases (show y ∈ e.target ∪ O by rw [hCover]; trivial) with ht | ho
      · exact ht
      · exact (h (hZero y ho)).elim
    have hx : e.symm y ∈ L := hSub y hyT h
    have hxK : e.symm y ∉ K := fun hK' => hy ⟨e.symm y, ⟨hK', hx⟩, e.right_inv hyT⟩
    dsimp [V, openChartPushforwardField]
    rw [hOff _ hxK, map_zero]
    change κ y • (0 : E) = 0
    exact smul_zero _

/-- The sum of two smooth tangent sections is smooth. -/
theorem contMDiff_add_tangentSections
    (V W : ∀ y : N, TangentSpace (J E) y)
    (hV : ContMDiff (J E) ((J E).prod (J E)) ∞ (fun y => TotalSpace.mk' E y (V y)))
    (hW : ContMDiff (J E) ((J E).prod (J E)) ∞ (fun y => TotalSpace.mk' E y (W y))) :
    ContMDiff (J E) ((J E).prod (J E)) ∞ (fun y => TotalSpace.mk' E y (V y + W y)) := by
  intro y
  let T := TangentSpace (M := N) (J E)
  let e := trivializationAt E T y
  have hy := mem_baseSet_trivializationAt E T y
  have hV' := (e.contMDiffAt_section_iff hy).mp (hV y)
  have hW' := (e.contMDiffAt_section_iff hy).mp (hW y)
  apply (e.contMDiffAt_section_iff hy).mpr
  apply (hV'.add hW').congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.eventually_mem hy] with z hz
  exact (e.linear ℝ hz).1 _ _

end

end Uniruledness.AbelianCover
