import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates
import Uniruledness.AbelianCover.EuclideanSpinClutchingSquare

/-! A frame extending over both simply connected pieces forces the
based clutching loop of local orthonormal frames to be nullhomotopic. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [SimplyConnectedSpace Y] [SimplyConnectedSpace Z]

private abbrev Coord := EuclideanSpace ℝ J
private abbrev A := CliffordAlgebra (negativeInnerProductForm (Coord (J := J)))
private abbrev S := spinGroup (negativeInnerProductForm (Coord (J := J)))
private abbrev basedRotation := euclideanSpinProjection (1 : S (J := J))

local instance twoChartFrameClutchingNormedGroup : NormedAddCommGroup (A (J := J)) :=
  euclideanCliffordNormedGroup (Coord (J := J))
local instance twoChartFrameClutchingNormedSpace : NormedSpace ℝ (A (J := J)) :=
  euclideanCliffordNormedSpace (Coord (J := J))

/-- If local orthonormal frames on two simply connected pieces can
be compared with frames agreeing along the common loop, the based
clutching rotation has trivial Spin sign. -/
theorem twoChartFrameClutching_spinSign_eq_one {y : Y} {z : Z}
    (l : Path y y) (r : Path z z) (f₀ g₀ : C(Y, J → E)) (f₁ g₁ : C(Z, J → E))
    (hf₀ : ∀ p, Orthonormal ℝ (f₀ p)) (hg₀ : ∀ p, Orthonormal ℝ (g₀ p))
    (hf₁ : ∀ p, Orthonormal ℝ (f₁ p)) (hg₁ : ∀ p, Orthonormal ℝ (g₁ p))
    (h₀ : ∀ p, Submodule.span ℝ (range (f₀ p)) = Submodule.span ℝ (range (g₀ p)))
    (h₁ : ∀ p, Submodule.span ℝ (range (f₁ p)) = Submodule.span ℝ (range (g₁ p)))
    (hCommon : ∀ t, g₀ (l t) = g₁ (r t))
    (u : sphere (0 : Coord (J := J)) 1) (hJ : 3 ≤ Fintype.card J)
    (p : Path (basedRotation (J := J)) (basedRotation (J := J)))
    (hp : ∀ t, (p t).val = orthonormalFrameCoordinateMap (f₀ (l t)) (f₁ (r t)) *
      (orthonormalFrameCoordinateMap (f₀ y) (f₁ z)).adjoint) :
    euclideanSpinLoopSign u (FundamentalGroup.fromPath (.mk p)) = 1 := by
  obtain ⟨L⟩ := ((simply_connected_iff_loops_nullhomotopic (Y := Y)).mp inferInstance).2 y l
  obtain ⟨R⟩ := ((simply_connected_iff_loops_nullhomotopic (Y := Z)).mp inferInstance).2 z r
  let a : C(Y, Coord →L[ℝ] Coord) := ⟨fun c => orthonormalFrameCoordinateMap (f₀ c) (g₀ c),
    orthonormalFrameCoordinateMap_continuous f₀.continuous g₀.continuous⟩
  let b : C(Z, Coord →L[ℝ] Coord) := ⟨fun c => orthonormalFrameCoordinateMap (g₁ c) (f₁ c),
    orthonormalFrameCoordinateMap_continuous g₁.continuous f₁.continuous⟩
  have hA (c : Y) : Isometry (a c) := orthonormalFrameCoordinateMap_isometry (hf₀ c) (hg₀ c) (h₀ c)
  have hB (c : Z) : Isometry (b c) := orthonormalFrameCoordinateMap_isometry (hg₁ c) (hf₁ c) (h₁ c).symm
  have hComp (t : I) : a (l t) * b (r t) = orthonormalFrameCoordinateMap (f₀ (l t)) (f₁ (r t)) := by
    let V := Submodule.span ℝ (range (g₀ (l t)))
    change orthonormalFrameCoordinateMap (f₀ (l t)) (g₀ (l t)) *
      orthonormalFrameCoordinateMap (g₁ (r t)) (f₁ (r t)) = _
    rw [← hCommon t]
    apply orthonormalFrameCoordinateMap_comp (V := V) (hf₀ _) (hg₀ _) (hf₁ _) (h₀ _) rfl
    exact (h₁ (r t)).trans (congrArg (fun f => Submodule.span ℝ (range f)) (hCommon t).symm)
  let T := orthonormalFrameCoordinateMap (f₀ y) (f₁ z)
  have hT : a y * b z = T := by
    have h := hComp 0
    rwa [l.source, r.source] at h
  have hIsoT : Isometry T := hT ▸ (hA y).comp (hB z)
  let TU : unitary (Coord →L[ℝ] Coord) := ⟨T, euclideanIsometry_mem_unitary T hIsoT⟩
  have hAdj : Isometry T.adjoint :=
    (AddMonoidHomClass.isometry_iff_norm T.adjoint).mpr (Unitary.norm_map TU⁻¹)
  have hTA : T * T.adjoint = 1 := Unitary.mul_star_self_of_mem TU.property
  let C : C(I × I, Coord →L[ℝ] Coord) := ⟨fun w => a (L w) * b (R w) * T.adjoint,
    ((a.continuous.comp L.continuous).mul (b.continuous.comp R.continuous)).mul continuous_const⟩
  have hC (w : I × I) : Isometry (C w) := ((hA (L w)).comp (hB (R w))).comp hAdj
  have hCLeft (s : I) : C (s, 0) = 1 := by
    change a (L (s, 0)) * b (R (s, 0)) * T.adjoint = 1
    rw [Path.Homotopy.source L, Path.Homotopy.source R, hT, hTA]
  have hCRight (s : I) : C (s, 1) = 1 := by
    change a (L (s, 1)) * b (R (s, 1)) * T.adjoint = 1
    rw [Path.Homotopy.target L, Path.Homotopy.target R, hT, hTA]
  have hEnd (t : I) : C (1, t) = 1 := by
    change a (L (1, t)) * b (R (1, t)) * T.adjoint = 1
    rw [L.apply_one, R.apply_one]
    change a y * b z * T.adjoint = 1
    rw [hT, hTA]
  let H := continuousRotationsOfIsometries C hC (0, 0) (by rw [hCLeft]; exact LinearMap.det_id)
  have hRank : 3 ≤ Module.finrank ℝ (Coord (J := J)) := by rwa [finrank_euclideanSpace]
  apply (euclideanSpinLoopSign_eq_one_iff_fills_square u hRank p).mpr
  refine ⟨H, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · apply Subtype.ext
    change a (L (0, t)) * b (R (0, t)) * T.adjoint = (p t).val
    rw [L.apply_zero, R.apply_zero]
    change a (l t) * b (r t) * T.adjoint = _
    rw [hComp, hp]
  · apply Subtype.ext
    exact (hEnd t).trans (congrArg Subtype.val (map_one euclideanSpinProjectionHom)).symm
  · apply Subtype.ext
    exact (hCLeft s).trans (congrArg Subtype.val (map_one euclideanSpinProjectionHom)).symm
  · apply Subtype.ext
    exact (hCRight s).trans (congrArg Subtype.val (map_one euclideanSpinProjectionHom)).symm

end

end Uniruledness.AbelianCover
