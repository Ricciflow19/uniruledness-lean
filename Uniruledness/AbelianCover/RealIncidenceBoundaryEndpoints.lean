import Uniruledness.AbelianCover.RealIncidenceLocalCharts
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-!
# The two actual open-and-closed parts of the smooth incidence boundary
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Topology Manifold LinearAlgebra.Projectivization

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev M := ↥normalizationRealIncidence
private abbrev F := ↥normalizationRealPoints
private abbrev B := ↥toricRealPoints
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev Z := ↥normalizationComplexPoints
private abbrev T := ↥(Set.Icc (0 : ℝ) 1)
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, U)

local instance : ChartedSpace (EuclideanHalfSpace 4) M := normalizationRealIncidenceChartedSpace
local instance : IsManifold I ∞ M := normalizationRealIncidence_isManifold

/-- The actual boundary of the compact incidence manifold. -/
abbrev normalizationRealIncidenceBoundary := I.boundary M

private abbrev Bd := ↥normalizationRealIncidenceBoundary

/-- The induced ordinary three-dimensional linear boundary atlas. -/
@[instance_reducible]
def normalizationRealIncidenceBoundaryChartedSpace : ChartedSpace U Bd :=
  linearBoundaryChartedSpace I (halfSpaceLinearBoundaryCoordinates 3)

local instance : ChartedSpace U Bd := normalizationRealIncidenceBoundaryChartedSpace
local instance : IsManifold J ∞ Bd := linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 3)
local instance : ChartedSpace U F := normalizationRealFixedChartedSpace
local instance : IsManifold J ∞ F := normalizationRealFixedPoints_isManifold
local instance : ChartedSpace U B := toricFixedRealChartedSpace
local instance : IsManifold J ∞ B := toricFixedRealPoints_isManifold

private def boundaryParameter (p : Bd) : ℝ := p.val.val.1.val

private theorem boundaryParameter_continuous : Continuous boundaryParameter :=
  continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))

/-- The part of the actual boundary at parameter zero is an open submanifold. -/
def normalizationRealIncidenceZeroBoundary : Opens Bd :=
  ⟨{p | boundaryParameter p < 1 / 2}, isOpen_lt boundaryParameter_continuous continuous_const⟩

/-- The part of the actual boundary at parameter one is an open submanifold. -/
def normalizationRealIncidenceOneBoundary : Opens Bd :=
  ⟨{p | 1 / 2 < boundaryParameter p}, isOpen_lt continuous_const boundaryParameter_continuous⟩

theorem normalizationRealIncidenceBoundary_zero_or_one (p : Bd) :
    p.val.val.1.val = 0 ∨ p.val.val.1.val = 1 :=
  (normalizationRealIncidence_isBoundaryPoint_iff p.val).mp p.property

theorem normalizationRealIncidenceZeroBoundary_mem_iff (p : Bd) :
    p ∈ normalizationRealIncidenceZeroBoundary ↔ p.val.val.1.val = 0 := by
  change boundaryParameter p < 1 / 2 ↔ boundaryParameter p = 0
  rcases normalizationRealIncidenceBoundary_zero_or_one p with hp | hp
  · change boundaryParameter p = 0 at hp
    rw [hp]
    norm_num
  · change boundaryParameter p = 1 at hp
    rw [hp]
    norm_num

theorem normalizationRealIncidenceOneBoundary_mem_iff (p : Bd) :
    p ∈ normalizationRealIncidenceOneBoundary ↔ p.val.val.1.val = 1 := by
  change 1 / 2 < boundaryParameter p ↔ boundaryParameter p = 1
  rcases normalizationRealIncidenceBoundary_zero_or_one p with hp | hp
  · change boundaryParameter p = 0 at hp
    rw [hp]
    norm_num
  · change boundaryParameter p = 1 at hp
    rw [hp]
    norm_num

theorem normalizationRealIncidenceBoundary_cover :
    (normalizationRealIncidenceZeroBoundary : Set Bd) ∪ normalizationRealIncidenceOneBoundary = univ := by
  ext p
  simp only [mem_union, mem_univ, iff_true]
  rcases normalizationRealIncidenceBoundary_zero_or_one p with hp | hp
  · exact Or.inl ((normalizationRealIncidenceZeroBoundary_mem_iff p).mpr hp)
  · exact Or.inr ((normalizationRealIncidenceOneBoundary_mem_iff p).mpr hp)

theorem normalizationRealIncidenceBoundary_disjoint :
    Disjoint (normalizationRealIncidenceZeroBoundary : Set Bd) normalizationRealIncidenceOneBoundary := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have h₀ := (normalizationRealIncidenceZeroBoundary_mem_iff p).mp hp
  have h₁ := (normalizationRealIncidenceOneBoundary_mem_iff p).mp hq
  exact zero_ne_one (h₀.symm.trans h₁)

private abbrev Z0 := ↥normalizationRealIncidenceZeroBoundary
private abbrev Z1 := ↥normalizationRealIncidenceOneBoundary

/-- The zero-endpoint inclusion, valued in the actual open boundary component. -/
def normalizationRealIncidenceZeroBoundaryMap (q : F) : Z0 := by
  let p := normalizationRealIncidenceZeroInclusion q
  let b : Bd := ⟨p, (normalizationRealIncidence_isBoundaryPoint_iff p).mpr (Or.inl rfl)⟩
  exact ⟨b, (normalizationRealIncidenceZeroBoundary_mem_iff b).mpr rfl⟩

/-- The one-endpoint inclusion, valued in the other actual open boundary component. -/
def normalizationRealIncidenceOneBoundaryMap (q : B) : Z1 := by
  let p := normalizationRealIncidenceOneInclusion q
  let b : Bd := ⟨p, (normalizationRealIncidence_isBoundaryPoint_iff p).mpr (Or.inr rfl)⟩
  exact ⟨b, (normalizationRealIncidenceOneBoundary_mem_iff b).mpr rfl⟩

theorem normalizationRealIncidenceZeroBoundaryMap_contMDiff :
    ContMDiff J J ∞ normalizationRealIncidenceZeroBoundaryMap := by
  apply (ContMDiff.subtypeVal_comp_iff normalizationRealIncidenceZeroBoundary
    normalizationRealIncidenceZeroBoundaryMap).mp
  exact (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 3) J
    (Subtype.val ∘ normalizationRealIncidenceZeroBoundaryMap)).mpr
    normalizationRealIncidenceZeroInclusion_contMDiff

theorem normalizationRealIncidenceOneBoundaryMap_contMDiff :
    ContMDiff J J ∞ normalizationRealIncidenceOneBoundaryMap := by
  apply (ContMDiff.subtypeVal_comp_iff normalizationRealIncidenceOneBoundary
    normalizationRealIncidenceOneBoundaryMap).mp
  exact (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 3) J
    (Subtype.val ∘ normalizationRealIncidenceOneBoundaryMap)).mpr
    normalizationRealIncidenceOneInclusion_contMDiff

/-- The toric real base is recovered by projection from the one boundary piece. -/
def normalizationRealIncidenceOneBoundaryInverse (p : Z1) : B := p.val.val.val.2.1

private theorem zeroBoundary_parameter (p : Z0) : p.val.val.val.1 = (⟨0, by simp⟩ : T) :=
  Subtype.ext ((normalizationRealIncidenceZeroBoundary_mem_iff p.val).mp p.property)

private theorem oneBoundary_parameter (p : Z1) : p.val.val.val.1 = (⟨1, by simp⟩ : T) :=
  Subtype.ext ((normalizationRealIncidenceOneBoundary_mem_iff p.val).mp p.property)

/-- At parameter zero the incidence equations are exactly the original
normalization equations, so the pair reconstructs an actual real normalization point. -/
def normalizationRealIncidenceZeroBoundaryInverse (p : Z0) : F := by
  let y := p.val.val.val.2.1
  let r := p.val.val.val.2.2
  have h : realProjectiveCubicMap (⟨0, by simp⟩ : T) r = toricRealBranchProjectiveMap y := by
    have he := p.val.val.property
    change realProjectiveCubicMap p.val.val.val.1 r = toricRealBranchProjectiveMap y at he
    rw [zeroBoundary_parameter p] at he
    exact he
  let q : Z := ⟨(y.val.val, r.val), (normalizationRealIncidence_zero_iff y r).mpr h⟩
  refine ⟨q, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change (toricComplexConjugation y.val).val = y.val.val
    exact congrArg Subtype.val y.property
  · exact r.property

theorem normalizationRealIncidenceZeroBoundaryInverse_continuous :
    Continuous normalizationRealIncidenceZeroBoundaryInverse := by
  have h₁ : Continuous (fun p : Z0 => p.val.val.val.2.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))))
  have h₂ : Continuous (fun p : Z0 => p.val.val.val.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
  exact ((h₁.prodMk h₂).subtype_mk _).subtype_mk _

theorem normalizationRealIncidenceZeroBoundary_left_inv :
    Function.LeftInverse normalizationRealIncidenceZeroBoundaryInverse normalizationRealIncidenceZeroBoundaryMap :=
  fun q => Subtype.ext (Subtype.ext (Prod.ext rfl rfl))

theorem normalizationRealIncidenceZeroBoundary_right_inv :
    Function.RightInverse normalizationRealIncidenceZeroBoundaryInverse normalizationRealIncidenceZeroBoundaryMap := by
  intro p
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (zeroBoundary_parameter p).symm (Prod.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext rfl))

theorem normalizationRealIncidenceOneBoundary_left_inv :
    Function.LeftInverse normalizationRealIncidenceOneBoundaryInverse normalizationRealIncidenceOneBoundaryMap :=
  fun _ => rfl

theorem normalizationRealIncidenceOneBoundary_right_inv :
    Function.RightInverse normalizationRealIncidenceOneBoundaryInverse normalizationRealIncidenceOneBoundaryMap := by
  intro p
  have h := p.val.val.property
  change realProjectiveCubicMap p.val.val.val.1 p.val.val.val.2.2 =
    toricRealBranchProjectiveMap p.val.val.val.2.1 at h
  rw [oneBoundary_parameter p, realProjectiveCubicMap_one] at h
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (oneBoundary_parameter p).symm (Prod.ext rfl h.symm)

theorem normalizationRealIncidenceOneBoundaryInverse_contMDiff :
    ContMDiff J J ∞ normalizationRealIncidenceOneBoundaryInverse :=
  normalizationRealIncidenceToricProjection_contMDiff.comp
    ((linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 3)).comp
      (_root_.contMDiff_subtype_val (U := normalizationRealIncidenceOneBoundary)))

/-- The one boundary component is smoothly diffeomorphic to the original real toric threefold. -/
def normalizationRealIncidenceOneBoundaryDiffeomorph :
    B ≃ₘ^∞⟮J, J⟯ Z1 :=
  { toFun := normalizationRealIncidenceOneBoundaryMap
    invFun := normalizationRealIncidenceOneBoundaryInverse
    left_inv := normalizationRealIncidenceOneBoundary_left_inv
    right_inv := normalizationRealIncidenceOneBoundary_right_inv
    contMDiff_toFun := normalizationRealIncidenceOneBoundaryMap_contMDiff
    contMDiff_invFun := normalizationRealIncidenceOneBoundaryInverse_contMDiff }

private abbrev V := Fin 3 → ℂ
private abbrev R (d : Fin 4) := {j : Fin 4 // j ≠ d} → ℝ

private def radicalRepresentative (d : Fin 4) (u : R d) : Fin 4 → ℂ :=
  fun k => (realProjectiveChartVector d u k : ℂ)

private theorem radicalRepresentative_ne_zero (d : Fin 4) (u : R d) :
    radicalRepresentative d u ≠ 0 := by
  intro h
  have h' := congrFun h d
  simp [radicalRepresentative] at h'

private theorem radicalRepresentative_contDiff (d : Fin 4) : ContDiff ℝ ∞ (radicalRepresentative d) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hk : k = d
  · subst k
    simpa [radicalRepresentative] using (contDiff_const : ContDiff ℝ ∞ (fun _ : R d => (1 : ℂ)))
  · simp only [radicalRepresentative, realProjectiveChartVector, dite_eq_right hk]
    exact Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.proj ⟨k, hk⟩ : R d →L[ℝ] ℝ).contDiff

/-- The map from the open zero-boundary piece to the compact incidence manifold is smooth. -/
theorem normalizationRealIncidenceZeroBoundaryAmbient_contMDiff :
    ContMDiff J I ∞ (fun p : Z0 => p.val.val) :=
  (linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 3)).comp
    (_root_.contMDiff_subtype_val (U := normalizationRealIncidenceZeroBoundary))

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse from the zero boundary of the compact incidence manifold
to the original real normalization is smooth in its original reflection atlas. -/
theorem normalizationRealIncidenceZeroBoundaryInverse_contMDiff :
    ContMDiff J J ∞ normalizationRealIncidenceZeroBoundaryInverse := by
  intro p
  let e := chartAt U p
  let z := e p
  have hp : p ∈ e.source := mem_chart_source U p
  have hz : z ∈ e.target := e.map_source hp
  let q := normalizationRealIncidenceZeroBoundaryInverse p
  let u (w : U) : Z0 := e.symm w
  let m (w : U) : M := (u w).val.val
  let g (w : U) : F := normalizationRealIncidenceZeroBoundaryInverse (u w)
  have hUz : u z = p := e.left_inv hp
  have hMz : m z = p.val.val := congrArg (fun r : Z0 => r.val.val) hUz
  have hGz : g z = q := congrArg normalizationRealIncidenceZeroBoundaryInverse hUz
  have hU : ContMDiffAt J J ∞ u z :=
    (contMDiffOn_chart_symm (I := J) (n := ∞) (x := p)).contMDiffAt (e.open_target.mem_nhds hz)
  have hM : ContMDiffAt J I ∞ m z :=
    (normalizationRealIncidenceZeroBoundaryAmbient_contMDiff (u z)).comp z hU
  obtain ⟨i, d, hi, hd, hCoords⟩ := normalizationRealIncidence_exists_smooth_affineCoordinates p.val.val
  let K (w : U) := incidenceCoords i d (m w)
  have hCoordAt : ContMDiffAt I (𝓘(ℝ, ℝ × (U × R d))) ∞ (incidenceCoords i d) (m z) := hMz.symm ▸ hCoords
  have hK : ContDiffAt ℝ ∞ K z := contMDiffAt_iff_contDiffAt.mp (hCoordAt.comp z hM)
  let b (w : U) := realToricCoordinateInclusion (K w).2.1
  let v (w : U) := radicalRepresentative d (K w).2.2
  have hb : ContDiffAt ℝ ∞ b z := by
    have hB : ContDiffAt ℝ ∞ (fun w => (K w).2.1) z := (contDiff_fst.comp contDiff_snd).contDiffAt.comp z hK
    exact realToricCoordinateInclusion.contDiff.contDiffAt.comp z hB
  have hv : ContDiffAt ℝ ∞ v z := by
    have hR : ContDiffAt ℝ ∞ (fun w => (K w).2.2) z := (contDiff_snd.comp contDiff_snd).contDiffAt.comp z hK
    exact (radicalRepresentative_contDiff d).contDiffAt.comp z hR
  have hG : ContinuousAt g z :=
    normalizationRealIncidenceZeroBoundaryInverse_continuous.continuousAt.comp (e.symm.continuousAt hz)
  have hY : ContinuousAt (fun w => (m w).val.2.1) z :=
    ContinuousAt.comp (f := m) (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousAt hM.continuousAt
  have hR : ContinuousAt (fun w => (m w).val.2.2) z :=
    ContinuousAt.comp (f := m) (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).continuousAt hM.continuousAt
  have hi' : (m z).val.2.1 ∈ (toricRealVertexChart i).source := by rw [hMz]; exact hi
  have hd' : (m z).val.2.2 ∈ (realProjectiveCoordinateChart d).source := by rw [hMz]; exact hd
  have hBaseNear : ∀ᶠ w in 𝓝 z, (m w).val.2.1 ∈ (toricRealVertexChart i).source :=
    hY.eventually ((toricRealVertexChart i).open_source.eventually_mem hi')
  have hRadNear : ∀ᶠ w in 𝓝 z, (m w).val.2.2 ∈ (realProjectiveCoordinateChart d).source :=
    hR.eventually ((realProjectiveCoordinateChart d).open_source.eventually_mem hd')
  have hBase : ∀ᶠ w in 𝓝 z, normalizationComplexProjection (g w).val = toricComplexVertexMap i (b w) := by
    filter_upwards [hBaseNear] with w hw
    change (m w).val.2.1.val = (toricRealVertexMap i (toricRealVertexChart i (m w).val.2.1)).val
    exact (congrArg Subtype.val ((toricRealVertexChart i).left_inv hw)).symm
  have hRad : ∀ᶠ w in 𝓝 z, ∃ hn : v w ≠ 0, (g w).val.val.2 = Projectivization.mk ℂ (v w) hn := by
    filter_upwards [hRadNear] with w hw
    refine ⟨radicalRepresentative_ne_zero d _, ?_⟩
    have hEq : realProjectiveCoordinateMap d (realProjectiveCoordinateChart d (m w).val.2.2) = (m w).val.2.2 :=
      (realProjectiveCoordinateChart d).left_inv hw
    exact (congrArg Subtype.val hEq).symm
  let C := Classical.choice (normalizationRealPoint_exists_involutionChart q.val q.property)
  let t := chartAt U q
  have hChart : t = C.fixedChart := rfl
  have hSource : (g z).val ∈ C.base.chart.source := hGz.symm ▸ C.base_mem
  have hEnc := C.base.contDiffAt_of_radicalRepresentative (fun w => (g w).val) z hSource
    (continuous_subtype_val.continuousAt.comp hG) i b v hb hv hBase hRad
  have hCoordSource : C.base.chart (g z).val ∈ C.coordinates.source := hGz.symm ▸ C.center_mem
  have hMap := (C.smooth.contDiffAt (C.coordinates.open_source.mem_nhds hCoordSource)).comp z hEnc
  have hSmooth : ContDiffAt ℝ ∞ (fun w => (C.coordinates (C.base.chart (g w).val)).1) z :=
    contDiff_fst.contDiffAt.comp z hMap
  rw [contMDiffAt_iff]
  refine ⟨normalizationRealIncidenceZeroBoundaryInverse_continuous.continuousAt, ?_⟩
  have he : writtenInExtChartAt J J p normalizationRealIncidenceZeroBoundaryInverse =
      (fun w => (C.coordinates (C.base.chart (g w).val)).1) := by
    funext w
    change t (g w) = _
    rw [hChart]
    rfl
  change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt J J p normalizationRealIncidenceZeroBoundaryInverse) (range J) z
  rw [he]
  exact hSmooth.contDiffWithinAt

/-- The zero boundary component is smoothly diffeomorphic to the original real normalization. -/
def normalizationRealIncidenceZeroBoundaryDiffeomorph :
    F ≃ₘ^∞⟮J, J⟯ Z0 :=
  { toFun := normalizationRealIncidenceZeroBoundaryMap
    invFun := normalizationRealIncidenceZeroBoundaryInverse
    left_inv := normalizationRealIncidenceZeroBoundary_left_inv
    right_inv := normalizationRealIncidenceZeroBoundary_right_inv
    contMDiff_toFun := normalizationRealIncidenceZeroBoundaryMap_contMDiff
    contMDiff_invFun := normalizationRealIncidenceZeroBoundaryInverse_contMDiff }

end

end Uniruledness.AbelianCover
