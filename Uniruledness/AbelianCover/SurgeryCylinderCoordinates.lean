import Uniruledness.AbelianCover.RiemannianProductSelfModel
import Uniruledness.AbelianCover.UnitSpherePositiveScalarCurvature
import Uniruledness.AbelianCover.CollarBending
import Uniruledness.AbelianCover.RealLinearManifoldModel
import Uniruledness.AbelianCover.CoordinateCollarSliceChange
import Uniruledness.AbelianCover.CoordinatePullbackComposition

/-! Normal-first real coordinates on the logarithmic surgery cylinder. -/

namespace Uniruledness.AbelianCover

open Matrix Metric Set
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Cyl (E V : Type u) [NormedAddCommGroup E] [NormedAddCommGroup V] := (ℝ × Sphere E) × Sphere V
private abbrev Model (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Coords (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m) → ℝ

/-- Split the normal-first coefficient order into time, base, and
normal coordinates in the order used by the cylinder manifold. -/
def surgeryCylinderCoordinateSplit (m n : ℕ) : Coords m n ≃L[ℝ] (ℝ × Vec m) × Vec n :=
  (realProductCoordinateBasis (ContinuousLinearEquiv.piUnique ℝ (fun _ : PUnit.{1} => ℝ))
    (realProductCoordinateBasis (ContinuousLinearEquiv.refl ℝ (Vec n)) (ContinuousLinearEquiv.refl ℝ (Vec m)))).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ (Vec n) (Vec m))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ (Vec m) (Vec n)).symm)

theorem surgeryCylinderCoordinateSplit_apply (m n : ℕ) (z : Coords m n) :
    surgeryCylinderCoordinateSplit m n z = (((collarCoordinateComponents z).1,
      secondCoordinateProjection (collarCoordinateComponents z).2),
      firstCoordinateProjection (collarCoordinateComponents z).2) := rfl

/-- The disk dimension is the base dimension plus the radial direction.
Hence the cylinder coefficients can be reordered into the surgery model. -/
def surgeryCylinderCoefficientBasis {I : Type*} [Fintype I] [DecidableEq I]
    (m n : ℕ) (hI : Fintype.card I = m + 1) : Coords m n ≃L[ℝ] (I ⊕ Fin n → ℝ) :=
  coordinateReindexEquiv (Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_punit, Fintype.card_fin, hI]
    omega))

variable {m n : ℕ} [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

/-- The rescaled stereographic chart used by the round metric. -/
def surgeryCylinderSphereChart {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {k : ℕ} [Fact (Module.finrank ℝ F = k + 1)] (p : Sphere F) :
    OpenPartialHomeomorph (Sphere F) (Vec k) :=
  realLinearModelChart (unitSphereRoundCoordinateBasis k).symm (chartAt (Euc k) p)

/-- The inverse cylinder chart places the base and normal spheres in
the order used by the native logarithmic cylinder. -/
def surgeryCylinderChartInverse (p : Sphere E) (q : Sphere V) (d : ℝ) :
    OpenPartialHomeomorph (Coords m n) (Cyl E V) :=
  (surgeryCylinderCoordinateSplit m n).toHomeomorph.toOpenPartialHomeomorph.trans
    (((Homeomorph.addRight d).toOpenPartialHomeomorph.prod (surgeryCylinderSphereChart p).symm).prod
      (surgeryCylinderSphereChart q).symm)

theorem surgeryCylinderChartInverse_apply (p : Sphere E) (q : Sphere V) (d : ℝ) (z : Coords m n) :
    surgeryCylinderChartInverse p q d z = (((collarCoordinateComponents z).1 + d,
      (surgeryCylinderSphereChart p).symm (secondCoordinateProjection (collarCoordinateComponents z).2)),
      (surgeryCylinderSphereChart q).symm (firstCoordinateProjection (collarCoordinateComponents z).2)) := rfl

theorem surgeryCylinderChartInverse_symm_apply (p : Sphere E) (q : Sphere V) (d : ℝ) (y : Cyl E V) :
    (surgeryCylinderChartInverse (m := m) (n := n) p q d).symm y = collarCoordinatePoint (y.1.1 - d)
      (Sum.elim (surgeryCylinderSphereChart (k := n) q y.2) (surgeryCylinderSphereChart (k := m) p y.1.2)) := rfl

/-- Changing stereographic charts on the two sphere factors leaves
the signed cylinder coordinate fixed. -/
theorem surgeryCylinderChart_transition (p p' : Sphere E) (q q' : Sphere V) (d : ℝ) :
    (surgeryCylinderChartInverse (m := m) (n := n) p' q' d).symm ∘ surgeryCylinderChartInverse (m := m) (n := n) p q d =
      coordinateCollarSliceMap (coordinateProductMap
        (surgeryCylinderSphereChart (k := n) q' ∘ (surgeryCylinderSphereChart (k := n) q).symm)
        (surgeryCylinderSphereChart (k := m) p' ∘ (surgeryCylinderSphereChart (k := m) p).symm)) := by
  funext z
  rw [Function.comp_apply, surgeryCylinderChartInverse_symm_apply, surgeryCylinderChartInverse_apply]
  simp only [add_sub_cancel_right]
  funext i
  cases i <;> rfl

theorem surgeryCylinderChartInverse_source (p : Sphere E) (q : Sphere V) (d : ℝ) (z : Coords m n) :
    z ∈ (surgeryCylinderChartInverse p q d).source ↔
      secondCoordinateProjection (collarCoordinateComponents z).2 ∈ (surgeryCylinderSphereChart p).target ∧
      firstCoordinateProjection (collarCoordinateComponents z).2 ∈ (surgeryCylinderSphereChart q).target := by
  change z ∈ univ ∩ (surgeryCylinderCoordinateSplit m n) ⁻¹'
    ((univ ×ˢ (surgeryCylinderSphereChart p).target) ×ˢ (surgeryCylinderSphereChart q).target) ↔ _
  simp only [univ_inter, mem_preimage, mem_prod, surgeryCylinderCoordinateSplit_apply, mem_univ, true_and]

theorem surgeryCylinderChartInverse_target (p : Sphere E) (q : Sphere V) (d : ℝ) (y : Cyl E V) :
    y ∈ (surgeryCylinderChartInverse (m := m) (n := n) p q d).target ↔
      y.1.2 ∈ (surgeryCylinderSphereChart (k := m) p).source ∧
      y.2 ∈ (surgeryCylinderSphereChart (k := n) q).source := by
  simp [surgeryCylinderChartInverse]

/-- The rescaled sphere chart and inverse are smooth on their domains. -/
theorem surgeryCylinderSphereChart_smooth {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {k : ℕ} [Fact (Module.finrank ℝ F = k + 1)] (p : Sphere F) :
    let C := surgeryCylinderSphereChart (k := k) p
    ContMDiffOn (𝓡 k) 𝓘(ℝ, Vec k) ∞ C C.source ∧
      ContMDiffOn 𝓘(ℝ, Vec k) (𝓡 k) ∞ C.symm C.target := by
  let e := unitSphereRoundCoordinateBasis k
  let c := chartAt (Euc k) p
  let C := surgeryCylinderSphereChart (k := k) p
  have hE : ContMDiff 𝓘(ℝ, Vec k) (𝓡 k) ∞ e := e.contDiff.contMDiff
  have hE' : ContMDiff (𝓡 k) 𝓘(ℝ, Vec k) ∞ e.symm := e.symm.contDiff.contMDiff
  change ContMDiffOn (𝓡 k) 𝓘(ℝ, Vec k) ∞ C C.source ∧
    ContMDiffOn 𝓘(ℝ, Vec k) (𝓡 k) ∞ C.symm C.target
  constructor
  · change ContMDiffOn (𝓡 k) 𝓘(ℝ, Vec k) ∞ (e.symm ∘ c) C.source
    rw [show C.source = c.source from realLinearModelChart_source _ _]
    exact hE'.comp_contMDiffOn contMDiffOn_chart
  · change ContMDiffOn 𝓘(ℝ, Vec k) (𝓡 k) ∞ (c.symm ∘ e) C.target
    rw [show C.target = e ⁻¹' c.target from realLinearModelChart_target _ _]
    exact contMDiffOn_chart_symm.comp hE.contMDiffOn (mapsTo_preimage _ _)

set_option maxHeartbeats 1800000 in
/-- The logarithmic cylinder coordinates are smooth in both directions. -/
theorem surgeryCylinderChartInverse_smooth (p : Sphere E) (q : Sphere V) (d : ℝ) :
    let F := surgeryCylinderChartInverse (m := m) (n := n) p q d
    ContMDiffOn 𝓘(ℝ, Coords m n) (Model m n) ∞ F F.source ∧
      ContMDiffOn (Model m n) 𝓘(ℝ, Coords m n) ∞ F.symm F.target := by
  let C := surgeryCylinderSphereChart (k := m) p
  let D := surgeryCylinderSphereChart (k := n) q
  let T := (Homeomorph.addRight d).toOpenPartialHomeomorph
  let L := surgeryCylinderCoordinateSplit m n
  let P := (T.prod C.symm).prod D.symm
  let F := surgeryCylinderChartInverse (m := m) (n := n) p q d
  let J := ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Vec m))).prod (𝓘(ℝ, Vec n))
  have hT : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ T := (contDiff_id.add contDiff_const).contMDiff
  have hT' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ T.symm := (contDiff_id.add contDiff_const).contMDiff
  have hLNorm : ContDiff ℝ ∞ L := L.contDiff
  have hL : ContMDiff 𝓘(ℝ, Coords m n) J ∞ L := by
    exact (hLNorm.fst.fst.contMDiff.prodMk hLNorm.fst.snd.contMDiff).prodMk hLNorm.snd.contMDiff
  have hId : ContMDiff J 𝓘(ℝ, (ℝ × Vec m) × Vec n) ∞ (id : (ℝ × Vec m) × Vec n → _) := by
    apply (contMDiff_prod_module_iff _).2
    refine ⟨(contMDiff_prod_module_iff _).2 ⟨contMDiff_fst.fst, contMDiff_fst.snd⟩, contMDiff_snd⟩
  have hL' : ContMDiff J 𝓘(ℝ, Coords m n) ∞ L.symm := by
    exact L.symm.contDiff.contMDiff.comp hId
  have hP : ContMDiffOn J (Model m n) ∞ P P.source :=
    (hT.contMDiffOn.prodMap (surgeryCylinderSphereChart_smooth p).2).prodMap
      (surgeryCylinderSphereChart_smooth q).2
  have hP' : ContMDiffOn (Model m n) J ∞ P.symm P.target :=
    (hT'.contMDiffOn.prodMap (surgeryCylinderSphereChart_smooth p).1).prodMap
      (surgeryCylinderSphereChart_smooth q).1
  refine ⟨hP.comp hL.contMDiffOn (fun _ hx => hx.2), hL'.comp_contMDiffOn (hP'.mono ?_)⟩
  exact inter_subset_left

end

end Uniruledness.AbelianCover
