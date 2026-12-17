import Uniruledness.AbelianCover.NormalizationExceptionalWallSpinStructure

/-!
# Restricting an ambient Spin covering to the exceptional wall
-/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev E := Fin 3 × Fin 2 → ℝ
private abbrev Q := exceptionalWallQuadraticForm

local instance wallSpinRestrictionCharts : ChartedSpace V normalizationComplexPoints := normalizationComplexAnalyticChartedSpace
local instance wallSpinRestrictionIsComplexManifold : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold

variable {Frame Lift : Type*} [TopologicalSpace Frame] [TopologicalSpace Lift]

/-- Pairs of lifts whose ambient frames are based at the same point. -/
abbrev NormalizationAmbientSpinPairs (base : Frame → normalizationComplexPoints) (p : Lift → Frame) :=
  {s : Lift × Lift // base (p s.1) = base (p s.2)}

/-- An ambient Spin covering is impossible if its frame space contains
the oriented exceptional-wall frames with their actual tangent vectors. -/
theorem normalization_no_ambientSpinCovering
    (metric : ExceptionalWallGramMetric)
    (base : Frame → normalizationComplexPoints) (evaluate : Frame → E →ₗ[ℝ] V)
    (i : NormalizationExceptionalWallOrientedFrames metric → Frame) (hi : IsEmbedding i)
    (hBase : ∀ w, base (i w) = normalizationExceptionalWallFrameBase w)
    (hEval : ∀ w, evaluate (i w) = normalizationExceptionalWallFrameLinear w)
    (p : Lift → Frame) (hCover : IsCoveringMap p) (hSurj : Function.Surjective p) :
    letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
    ¬ ∃ d : C(NormalizationAmbientSpinPairs base p, CliffordAlgebra Q),
      ∃ hSpin : ∀ s, d s ∈ spinGroup Q,
        ∀ s (v : E), evaluate (p s.val.2)
          (cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective ⟨d s, hSpin s⟩ v) =
            evaluate (p s.val.1) v := by
  letI : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ (CliffordAlgebra Q)
  rintro ⟨d, hSpin, hAct⟩
  let U := Set.range i
  let L := p ⁻¹' U
  let e := hi.toHomeomorph
  let q : L → NormalizationExceptionalWallOrientedFrames metric := e.symm ∘ U.restrictPreimage p
  have hq (a : L) : i (q a) = p a.val :=
    congrArg Subtype.val (e.apply_symm_apply (U.restrictPreimage p a))
  have hCoverWall : IsCoveringMap q := (hCover.restrictPreimage U).homeomorph_comp e.symm
  have hSurjWall : Function.Surjective q := by
    intro w
    obtain ⟨a, ha⟩ := hSurj (i w)
    let b : L := ⟨a, ⟨w, ha.symm⟩⟩
    exact ⟨b, hi.injective ((hq b).trans ha)⟩
  have hPairBase (a : NormalizationExceptionalWallSpinPairs q) :
      base (p a.val.1.val) = base (p a.val.2.val) := by
    rw [← hq a.val.1, ← hq a.val.2, hBase, hBase]
    exact a.property
  let pairs : C(NormalizationExceptionalWallSpinPairs q, NormalizationAmbientSpinPairs base p) :=
    ⟨fun a => ⟨(a.val.1.val, a.val.2.val), hPairBase a⟩,
      (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_subtype_val).subtype_mk hPairBase⟩
  let P : NormalizationExceptionalWallSpinStructure metric L :=
    { projection := q
      isCovering := hCoverWall
      surjective := hSurjWall
      difference := d.comp pairs
      difference_isSpin := fun a => hSpin (pairs a)
      difference_action := by
        intro a v
        have h := hAct (pairs a) v
        change evaluate (p a.val.2.val)
          (cliffordSpinLinearAction Q exceptionalWallCliffordVector_injective
            ⟨d (pairs a), hSpin (pairs a)⟩ v) = evaluate (p a.val.1.val) v at h
        rw [← hq a.val.1, ← hq a.val.2, hEval, hEval] at h
        exact h }
  exact (normalizationExceptionalWall_has_no_spinStructure metric L).false P

end

end Uniruledness.AbelianCover
