import Uniruledness.AbelianCover.NormalizationResolvedNullBordismConnected
import Uniruledness.AbelianCover.NormalizationCircleSurgery
import Uniruledness.AbelianCover.HalfSpaceProductModel

/-!
# The actual connected oriented collared filling supplies the initial surgery state
-/

namespace Uniruledness.AbelianCover

open Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev W := NormalizationResolvedConnectedFilling
private abbrev V := Fin 3 → ℂ
private abbrev H := EuclideanHalfSpace 7
private abbrev I := 𝓡∂ 7
private abbrev K := 𝓘(ℝ,V)
private abbrev T := EuclideanHalfSpace 1
private abbrev Time := Ico (0 : ℝ) 1

local instance resolvedStateNativeCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
local instance resolvedStateNativeSmooth : IsManifold K ω Z := normalizationComplexPoints_isRealManifold
local instance resolvedStateNativePath : PathConnectedSpace Z := normalizationComplexPoints_pathConnected
local instance resolvedStateAmbientCharts : ChartedSpace H NormalizationResolvedNullBordism := normalizationResolvedNullBordismChartedSpace
local instance resolvedStateAmbientSmooth : IsManifold I ∞ NormalizationResolvedNullBordism := normalizationResolvedNullBordism_isManifold
local instance resolvedStateAmbientChartsPlus : ChartedSpace (EuclideanHalfSpace (6+1)) NormalizationResolvedNullBordism :=
  normalizationResolvedNullBordismChartedSpace
local instance resolvedStateAmbientSmoothPlus : IsManifold (𝓡∂ (6+1)) ∞ NormalizationResolvedNullBordism :=
  normalizationResolvedNullBordism_isManifold
local instance resolvedStateFillingChartsPlus : ChartedSpace (EuclideanHalfSpace (6+1)) W := inferInstance
local instance resolvedStateFillingCompact : CompactSpace W := normalizationResolvedConnectedFilling_compactHausdorff.1
local instance resolvedStateFillingT2 : T2Space W := normalizationResolvedConnectedFilling_compactHausdorff.2
local instance resolvedStateFillingPath : PathConnectedSpace W := normalizationResolvedConnectedFilling_pathConnected

/-- The initial open segment of the one-dimensional half-space. -/
def halfSpaceInitialCollarInterval (r : ℝ) : Opens T :=
  ⟨{t | t.val 0 < r}, isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val)
    continuous_const⟩

/-- The rescaling of the ordinary time interval used in the topological
full boundary collar to the smaller open smooth half-space interval. -/
def halfSpaceInitialCollarTimeHomeomorph (r : ℝ) (hr : 0 < r) :
    Time ≃ₜ halfSpaceInitialCollarInterval r := by
  let S := halfSpaceInitialCollarInterval r
  let f (t : Time) : S :=
    ⟨⟨halfSpaceTimeVector (r*t.val),by
      rw [halfSpaceTimeVector_first]
      exact mul_nonneg hr.le t.property.1⟩,by
      change halfSpaceTimeVector (r*t.val) 0 < r
      rw [halfSpaceTimeVector_first]
      exact mul_lt_of_lt_one_right hr t.property.2⟩
  let g (t : S) : Time := ⟨t.val.val 0 / r,div_nonneg t.val.property hr.le,
    (div_lt_one hr).mpr t.property⟩
  refine ⟨⟨f,g,?_,?_⟩,?_,?_⟩
  · intro t
    apply Subtype.ext
    change halfSpaceTimeVector (r*t.val) 0 / r = t.val
    rw [halfSpaceTimeVector_first]
    exact mul_div_cancel_left₀ _ hr.ne'
  · intro t
    apply Subtype.ext
    apply Subtype.ext
    change halfSpaceTimeVector (r*(t.val.val 0/r)) = t.val.val
    rw [mul_div_cancel₀ _ hr.ne']
    exact halfSpaceTimeVector_of_coordinate _
  · exact ((halfSpaceTimeVector.continuous.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _).subtype_mk _
  · exact ((((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val).comp
      continuous_subtype_val).div_const r).subtype_mk _

@[simp] theorem halfSpaceInitialCollarTimeHomeomorph_coordinate (r : ℝ) (hr : 0 < r) (t : Time) :
    (halfSpaceInitialCollarTimeHomeomorph r hr t).val.val 0 = r*t.val :=
  halfSpaceTimeVector_first _

theorem halfSpaceInitialCollarTimeHomeomorph_zero (r : ℝ) (hr : 0 < r) :
    (halfSpaceInitialCollarTimeHomeomorph r hr ⟨0,le_rfl,zero_lt_one⟩).val = 0 := by
  apply Subtype.ext
  ext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rw [halfSpaceInitialCollarTimeHomeomorph_coordinate]
  change r * 0 = 0
  exact mul_zero r

set_option maxHeartbeats 8000000 in
/-- The concrete compact connected oriented filling of the genuine
complex normalization meets every input condition of the existing
native PSC surgery reduction. -/
theorem normalizationResolvedFilling_exists_orientedCircleState :
    ∃ C : CollaredNormalizationCircleState Z,
      PositiveJacobianAtlas I C.carrier ∧
      I.boundary C.carrier ⊆ range C.toCollaredNormalizationManifold.incoming := by
  obtain ⟨C,hC⟩ := normalizationResolvedConnectedFilling_exists_markedBoundaryCollar
  obtain ⟨r,hr,hR⟩ := exists_halfSpaceCollar_closed_radius C.interval C.zero_mem
  let S := halfSpaceInitialCollarInterval r
  have hS : S ≤ C.interval := fun t ht => hR t (show t.val 0 < r from ht).le
  have hZero : (0 : T) ∈ S := hr
  let D := restrictSmoothProductCollar C.identify S hS
  let A := restrictedSmoothProductCollarRegion C.identify S
  let C' : SmoothMarkedBoundaryCollar K I Z W := ⟨A,S,hZero,D⟩
  have hMark (z : Z) : C'.zeroSection z = normalizationResolvedConnectedFillingOuterInclusion z := hC z
  have hCover : I.boundary W ⊆ range C'.zeroSection := by
    intro x hx
    rw [normalizationResolvedConnectedFilling_boundary_eq] at hx
    obtain ⟨z,rfl⟩ := hx
    exact ⟨z,hMark z⟩
  have hBoundary (z : Z) : C'.zeroSection z ∈ I.boundary W := by
    rw [normalizationResolvedConnectedFilling_boundary_eq,hMark]
    exact mem_range_self z
  let R := halfSpaceInitialCollarTimeHomeomorph r hr
  let E := ((Homeomorph.refl Z).prodCongr R).trans D.toHomeomorph
  have hEzero (z : Z) : (E (z,⟨0,le_rfl,zero_lt_one⟩)).val = C'.zeroSection z := by
    change (D (z,R ⟨0,le_rfl,zero_lt_one⟩)).val = (D (z,⟨0,hZero⟩)).val
    rw [show R ⟨0,le_rfl,zero_lt_one⟩ = ⟨0,hZero⟩ from Subtype.ext (halfSpaceInitialCollarTimeHomeomorph_zero r hr)]
  let z₀ : Z := Classical.choice (inferInstance : Nonempty Z)
  let M : CollaredNormalizationManifold Z :=
    { carrier := W
      incomingRegion := A
      incomingInterval := S
      incomingZero := hZero
      incomingCollar := D
      boundaryRegion := A
      boundaryCollar := E
      boundary_subset := fun x hx => by
        obtain ⟨z,rfl⟩ := hCover hx
        exact (D (z,⟨0,hZero⟩)).property
      boundary_zero_mem_boundary := fun z => by rw [hEzero]; exact hBoundary z
      positive_interior := fun z t ht => by
        change (D (z,R t)).val ∈ I.interior W
        apply (smoothHalfSpaceCollar_mem_interior_iff D (z,R t)).mpr
        rw [halfSpaceInitialCollarTimeHomeomorph_coordinate]
        exact mul_pos hr ht }
  let state : CollaredNormalizationCircleState Z :=
    { toCollaredNormalizationManifold := M
      connected := resolvedStateFillingPath
      point := C'.zeroSection z₀
      point_boundary := hBoundary z₀ }
  refine ⟨state,normalizationResolvedConnectedFilling_positiveJacobianAtlas,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := hCover hx
  exact ⟨z,hz⟩

end

end Uniruledness.AbelianCover
