import Uniruledness.AbelianCover.ComplexProjectiveLineCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The explicit complex line-bundle resolution of the two-dimensional quadratic cone
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

noncomputable section

private abbrev P := ComplexProjectiveLine
private abbrev V := Fin 3 → ℂ
private abbrev W := ℂ × ℂ

/-- The homogeneous quadratic vector in the zero or one pivot of the projective line. -/
def complexQuadraticResolutionVector (d : Fin 2) (z s : ℂ) : V :=
  if d = 0 then ![s, s * z, s * z ^ 2] else ![s * z ^ 2, s * z, s]

/-- The raw chart parametrization of the quadratic line-bundle resolution,
inside the actual projective line times ordinary complex three-space. -/
def complexQuadraticResolutionRaw (d : Fin 2) (u : W) : P × V :=
  (complexProjectiveLineMap d u.1, complexQuadraticResolutionVector d u.1 u.2)

/-- The actual resolution space, including its exceptional projective line. -/
def complexQuadraticResolution : Set (P × V) :=
  ⋃ d : Fin 2, range (complexQuadraticResolutionRaw d)

private abbrev E := ↥complexQuadraticResolution

/-- The resolution chart map with its actual inherited topology. -/
def complexQuadraticResolutionMap (d : Fin 2) (u : W) : E :=
  ⟨complexQuadraticResolutionRaw d u, mem_iUnion.mpr ⟨d, mem_range_self _⟩⟩

/-- The opposite-pivot coordinate change of the quadratic resolution
is the line inversion and multiplication of the fiber by the square of the old base coordinate. -/
theorem complexQuadraticResolutionRaw_change (i j : Fin 2) (hij : i ≠ j) (z s : ℂ) (hz : z ≠ 0) :
    complexQuadraticResolutionRaw j (z⁻¹, s * z ^ 2) = complexQuadraticResolutionRaw i (z, s) := by
  apply Prod.ext
  · exact complexProjectiveLineMap_change i j hij z hz
  · change complexQuadraticResolutionVector j z⁻¹ (s * z ^ 2) = complexQuadraticResolutionVector i z s
    funext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact (hij rfl).elim | simp [complexQuadraticResolutionVector] <;> field_simp <;> ring

/-- All points over a given affine projective-line chart are represented by
the corresponding quadratic resolution chart itself. -/
theorem complexQuadraticResolutionMap_range_iff (d : Fin 2) (p : E) :
    p ∈ range (complexQuadraticResolutionMap d) ↔ p.val.1 ∈ (complexProjectiveLineChart d).source := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [complexProjectiveLineChart_source]
    exact mem_range_self _
  · intro hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp p.property
    obtain ⟨u, hu⟩ := hj
    by_cases he : j = d
    · subst j
      exact ⟨u, Subtype.ext hu⟩
    · have hBaseEq : complexProjectiveLineMap j u.1 = p.val.1 := congrArg Prod.fst hu
      have hBase : complexProjectiveLineMap j u.1 ∈ (complexProjectiveLineChart d).source := hBaseEq.symm ▸ hp
      have hNZ := (complexProjectiveLineMap_mem_other_chart_iff j d he u.1).mp hBase
      refine ⟨(u.1⁻¹, u.2 * u.1 ^ 2), Subtype.ext ?_⟩
      exact (complexQuadraticResolutionRaw_change j d he u.1 u.2 hNZ).trans hu

private def fiberCoordinateIndex (d : Fin 2) : Fin 3 := if d = 0 then 0 else 2

private theorem complexQuadraticResolutionVector_fiber (d : Fin 2) (z s : ℂ) :
    complexQuadraticResolutionVector d z s (fiberCoordinateIndex d) = s := by
  fin_cases d <;> simp [complexQuadraticResolutionVector, fiberCoordinateIndex]

private theorem complexQuadraticResolutionVector_continuous (d : Fin 2) :
    Continuous (fun u : W => complexQuadraticResolutionVector d u.1 u.2) := by
  apply continuous_pi
  intro k
  fin_cases d <;> fin_cases k <;> simp [complexQuadraticResolutionVector] <;> fun_prop

theorem complexQuadraticResolutionMap_continuous (d : Fin 2) :
    Continuous (complexQuadraticResolutionMap d) :=
  (((complexProjectiveLineMap_isOpenEmbedding d).continuous.comp continuous_fst).prodMk
    (complexQuadraticResolutionVector_continuous d)).subtype_mk _

private def readResolutionCoordinates (d : Fin 2) (p : E) : W :=
  (complexProjectiveLineChart d p.val.1, p.val.2 (fiberCoordinateIndex d))

private theorem readResolutionCoordinates_map (d : Fin 2) (u : W) :
    readResolutionCoordinates d (complexQuadraticResolutionMap d u) = u :=
  Prod.ext (complexProjectiveLineChart_apply_map d u.1) (complexQuadraticResolutionVector_fiber d u.1 u.2)

/-- The ordinary four-real-dimensional open charts of the quadratic resolution. -/
def complexQuadraticResolutionChart (d : Fin 2) : OpenPartialHomeomorph E W := by
  let c := complexProjectiveLineChart d
  let S : Set E := (fun p : E => p.val.1) ⁻¹' c.source
  refine
    { toFun := readResolutionCoordinates d
      invFun := complexQuadraticResolutionMap d
      source := S
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := ?_
      left_inv' := ?_
      right_inv' := fun u _ => readResolutionCoordinates_map d u
      open_source := c.open_source.preimage (continuous_fst.comp continuous_subtype_val)
      open_target := isOpen_univ
      continuousOn_toFun := ?_
      continuousOn_invFun := (complexQuadraticResolutionMap_continuous d).continuousOn }
  · intro u _
    exact (complexQuadraticResolutionMap_range_iff d _).mp (mem_range_self _)
  · intro p hp
    obtain ⟨u, rfl⟩ := (complexQuadraticResolutionMap_range_iff d p).mpr hp
    rw [readResolutionCoordinates_map]
  · have hC : ContinuousOn (fun p : E => c p.val.1) S :=
      c.continuousOn.comp (continuous_fst.comp continuous_subtype_val).continuousOn (fun _ hp => hp)
    have hF : Continuous (fun p : E => p.val.2 (fiberCoordinateIndex d)) :=
      (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)
    exact hC.prodMk hF.continuousOn

@[simp] theorem complexQuadraticResolutionChart_target (d : Fin 2) :
    (complexQuadraticResolutionChart d).target = univ := rfl

@[simp] theorem complexQuadraticResolutionChart_source (d : Fin 2) :
    (complexQuadraticResolutionChart d).source = (fun p : E => p.val.1) ⁻¹' (complexProjectiveLineChart d).source := rfl

@[simp] theorem complexQuadraticResolutionChart_symm (d : Fin 2) (u : W) :
    (complexQuadraticResolutionChart d).symm u = complexQuadraticResolutionMap d u := rfl

theorem complexQuadraticResolutionChart_cover (p : E) : ∃ d, p ∈ (complexQuadraticResolutionChart d).source :=
  complexProjectiveLineChart_cover p.val.1

/-- The transition in the two affine resolution charts is the precise
holomorphic coordinate change of the complex line bundle of degree minus two. -/
theorem complexQuadraticResolutionChart_change (i j : Fin 2) (hij : i ≠ j) (u : W)
    (hu : complexQuadraticResolutionMap i u ∈ (complexQuadraticResolutionChart j).source) :
    complexQuadraticResolutionChart j (complexQuadraticResolutionMap i u) = (u.1⁻¹, u.2 * u.1 ^ 2) := by
  have hu' : complexProjectiveLineMap i u.1 ∈ (complexProjectiveLineChart j).source := hu
  have hNZ := (complexProjectiveLineMap_mem_other_chart_iff i j hij u.1).mp hu'
  have h : complexQuadraticResolutionMap j (u.1⁻¹, u.2 * u.1 ^ 2) = complexQuadraticResolutionMap i u :=
    Subtype.ext (complexQuadraticResolutionRaw_change i j hij u.1 u.2 hNZ)
  rw [← h]
  exact (complexQuadraticResolutionChart j).right_inv (by simp)

/-- The quadratic resolution carries the usual smooth four-manifold atlas. -/
@[instance_reducible]
def complexQuadraticResolutionChartedSpace : ChartedSpace W E where
  atlas := range complexQuadraticResolutionChart
  chartAt p := complexQuadraticResolutionChart (complexQuadraticResolutionChart_cover p).choose
  mem_chart_source p := (complexQuadraticResolutionChart_cover p).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- Smoothness of the resolution atlas extends across the zero section. -/
theorem complexQuadraticResolution_isManifold :
    letI := complexQuadraticResolutionChartedSpace
    IsManifold (𝓘(ℝ, W)) ∞ E := by
  let := complexQuadraticResolutionChartedSpace
  apply isManifold_of_contDiffOn
  intro c d hc hd
  obtain ⟨i, rfl⟩ := hc
  obtain ⟨j, rfl⟩ := hd
  intro u hu
  have hu' : complexQuadraticResolutionMap i u ∈ (complexQuadraticResolutionChart j).source := hu.1.2
  by_cases hij : i = j
  · subst j
    have hEq : ∀ w : W, complexQuadraticResolutionChart i (complexQuadraticResolutionMap i w) = w :=
      fun _ => (complexQuadraticResolutionChart i).right_inv (by simp)
    have hNear : (fun w => complexQuadraticResolutionChart i (complexQuadraticResolutionMap i w)) =ᶠ[𝓝 u] id :=
      Eventually.of_forall hEq
    exact (contDiffAt_id.congr_of_eventuallyEq hNear).contDiffWithinAt
  · have hu'' : complexProjectiveLineMap i u.1 ∈ (complexProjectiveLineChart j).source := hu'
    have hNZ := (complexProjectiveLineMap_mem_other_chart_iff i j hij u.1).mp hu''
    have hF : ContDiffAt ℝ ∞ (fun w : W => (w.1⁻¹, w.2 * w.1 ^ 2)) u :=
      (contDiff_fst.contDiffAt.inv hNZ).prodMk
        (contDiff_snd.contDiffAt.mul (contDiff_fst.contDiffAt.pow 2))
    have hC : Continuous (complexQuadraticResolutionMap i) := complexQuadraticResolutionMap_continuous i
    have hNear : (fun w => complexQuadraticResolutionChart j (complexQuadraticResolutionMap i w)) =ᶠ[𝓝 u]
        (fun w : W => (w.1⁻¹, w.2 * w.1 ^ 2)) := by
      filter_upwards [hC.continuousAt.eventually ((complexQuadraticResolutionChart j).open_source.eventually_mem hu')] with w hw
      exact complexQuadraticResolutionChart_change i j hij w hw
    exact (hF.congr_of_eventuallyEq hNear).contDiffWithinAt

end

end Uniruledness.AbelianCover
