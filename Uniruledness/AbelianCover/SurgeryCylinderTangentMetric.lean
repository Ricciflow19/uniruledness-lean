import Uniruledness.AbelianCover.SurgeryCylinderCoordinates
import Uniruledness.AbelianCover.LinearBasisChartTangentMetric
import Uniruledness.AbelianCover.CoordinateProductPullback

/-! The standard cylindrical coefficients in the native tangent spaces. -/

namespace Uniruledness.AbelianCover

open Matrix Metric Set
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E V : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m n : ℕ}
  [Fact (Module.finrank ℝ E = m + 1)] [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (F : Type u) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)
private abbrev Vec (k : ℕ) := Fin k → ℝ
private abbrev Coords (m n : ℕ) := PUnit.{1} ⊕ (Fin n ⊕ Fin m) → ℝ
private abbrev Model (m n : ℕ) := ((𝓘(ℝ, ℝ)).prod (𝓡 m)).prod (𝓡 n)
private abbrev Round (k : ℕ) := conformalCoordinateMetric (I := Fin k) roundStereographicScale

/-- The standard pairing of the log-radius direction, the round base
sphere, and the scaled round normal sphere. -/
def framedSurgeryCylinderPairing (c : ℝ) (y : (ℝ × Sphere E) × Sphere V) (u w : (ℝ × Euc m) × Euc n) : ℝ :=
  u.1.1 * w.1.1 + unitSphereRoundRiemannianMetric.inner y.1.2 u.1.2 w.1.2 +
    c * unitSphereRoundRiemannianMetric.inner y.2 u.2 w.2

set_option maxHeartbeats 1900000 in
/-- The round product coefficients in the normal-first charts give
exactly the standard cylinder pairing after the inverse chart derivative. -/
theorem surgeryCylinderChartInverse_pair (p : Sphere E) (q : Sphere V) (d c : ℝ)
    (z u w : Coords m n) (hz : z ∈ (surgeryCylinderChartInverse p q d).source) :
    let F := surgeryCylinderChartInverse (m := m) (n := n) p q d
    let A := mfderiv 𝓘(ℝ, Coords m n) (Model m n) F z
    let g := collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => c • Round n x) (Round m))
    u ⬝ᵥ (g z *ᵥ w) = framedSurgeryCylinderPairing c (F z) (A u) (A w) := by
  let F := surgeryCylinderChartInverse (m := m) (n := n) p q d
  let g := collarCoordinateMetric (fun _ => productCoordinateMetric (fun x => c • Round n x) (Round m))
  let P := collarCoordinateComponents (I := Fin n ⊕ Fin m)
  let N := firstCoordinateProjection (I := Fin n) (J := Fin m)
  let B := secondCoordinateProjection (I := Fin n) (J := Fin m)
  let L := surgeryCylinderCoordinateSplit m n
  let C := (surgeryCylinderSphereChart (k := m) p).symm
  let D := (surgeryCylinderSphereChart (k := n) q).symm
  let T (s : ℝ) := s + d
  let Q := Prod.map (Prod.map T C) D
  let J := ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Vec m))).prod (𝓘(ℝ, Vec n))
  have hSource := (surgeryCylinderChartInverse_source p q d z).mp hz
  have hP : unitSphereRoundCoordinateBasis m (B (P z).2) ∈ (chartAt (Euc m) p).target := by
    simpa only [surgeryCylinderSphereChart, realLinearModelChart_target, mem_preimage,
      ContinuousLinearEquiv.symm_symm] using hSource.1
  have hQ : unitSphereRoundCoordinateBasis n (N (P z).2) ∈ (chartAt (Euc n) q).target := by
    simpa only [surgeryCylinderSphereChart, realLinearModelChart_target, mem_preimage,
      ContinuousLinearEquiv.symm_symm] using hSource.2
  have hC : MDifferentiableAt 𝓘(ℝ, Vec m) (𝓡 m) C (B (P z).2) := by
    change MDifferentiableAt 𝓘(ℝ, Vec m) (𝓡 m)
      ((chartAt (Euc m) p).symm ∘ unitSphereRoundCoordinateBasis m) (B (P z).2)
    exact (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hP).comp _
      ((unitSphereRoundCoordinateBasis m).differentiableAt.mdifferentiableAt)
  have hD : MDifferentiableAt 𝓘(ℝ, Vec n) (𝓡 n) D (N (P z).2) := by
    change MDifferentiableAt 𝓘(ℝ, Vec n) (𝓡 n)
      ((chartAt (Euc n) q).symm ∘ unitSphereRoundCoordinateBasis n) (N (P z).2)
    exact (mdifferentiableAt_atlas_symm (chart_mem_atlas _ _) hQ).comp _
      ((unitSphereRoundCoordinateBasis n).differentiableAt.mdifferentiableAt)
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) T (P z).1 :=
    (differentiableAt_id.add_const d).mdifferentiableAt
  have hDT : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) T (P z).1 : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ :=
    (mfderiv_eq_fderiv (f := T) (x := (P z).1)).trans ((hasFDerivAt_id (P z).1).add_const d).fderiv
  let DC : Vec m →L[ℝ] Euc m := mfderiv 𝓘(ℝ, Vec m) (𝓡 m) C (B (P z).2)
  let DD : Vec n →L[ℝ] Euc n := mfderiv 𝓘(ℝ, Vec n) (𝓡 n) D (N (P z).2)
  have hQL : MDifferentiableAt J (Model m n) Q (L z) :=
    (hT.prodMap hC).prodMap hD
  have hLF := L.hasFDerivAt (x := z)
  have hML : HasMFDerivAt 𝓘(ℝ, Coords m n) J L z
      (L : Coords m n →L[ℝ] (ℝ × Vec m) × Vec n) := by
    let L' := (L : Coords m n →L[ℝ] (ℝ × Vec m) × Vec n)
    let P₁ := (ContinuousLinearMap.fst ℝ (ℝ × Vec m) (Vec n)).comp L'
    let P₂ := (ContinuousLinearMap.snd ℝ (ℝ × Vec m) (Vec n)).comp L'
    let P₁₁ := (ContinuousLinearMap.fst ℝ ℝ (Vec m)).comp P₁
    let P₁₂ := (ContinuousLinearMap.snd ℝ ℝ (Vec m)).comp P₁
    have hD' : HasMFDerivAt 𝓘(ℝ, Coords m n) J L z ((P₁₁.prod P₁₂).prod P₂) :=
      (hLF.fst.fst.hasMFDerivAt.prodMk hLF.fst.snd.hasMFDerivAt).prodMk hLF.snd.hasMFDerivAt
    have hEq : (P₁₁.prod P₁₂).prod P₂ = L' := ContinuousLinearMap.ext fun _ => rfl
    change HasMFDerivAt 𝓘(ℝ, Coords m n) J L z L'
    exact hEq ▸ hD'
  have hL := hML.mdifferentiableAt
  have hDL := hML.mfderiv
  have hDQ : (mfderiv J (Model m n) Q (L z) : (ℝ × Vec m) × Vec n →L[ℝ] (ℝ × Euc m) × Euc n) =
      ((ContinuousLinearMap.id ℝ ℝ).prodMap DC).prodMap DD := by
    have h := mfderiv_prodMap (p := L z) (hT.prodMap hC) hD
    have h' := mfderiv_prodMap (p := ((P z).1, B (P z).2)) hT hC
    change (mfderiv J (Model m n) Q (L z) : (ℝ × Vec m) × Vec n →L[ℝ] (ℝ × Euc m) × Euc n) = _ at h
    refine h.trans ?_
    have h₁ : (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Vec m))) ((𝓘(ℝ, ℝ)).prod (𝓡 m))
        (Prod.map T C) ((P z).1, B (P z).2) : ℝ × Vec m →L[ℝ] ℝ × Euc m) =
        (ContinuousLinearMap.id ℝ ℝ).prodMap DC :=
      h'.trans (congrArg (fun U : ℝ →L[ℝ] ℝ => U.prodMap DC) hDT)
    exact congrArg (fun U : ℝ × Vec m →L[ℝ] ℝ × Euc m => U.prodMap DD) h₁
  let A : Coords m n →L[ℝ] (ℝ × Euc m) × Euc n := mfderiv 𝓘(ℝ, Coords m n) (Model m n) F z
  let DL : Coords m n →L[ℝ] (ℝ × Vec m) × Vec n := mfderiv 𝓘(ℝ, Coords m n) J L z
  let DQ : (ℝ × Vec m) × Vec n →L[ℝ] (ℝ × Euc m) × Euc n := mfderiv J (Model m n) Q (L z)
  have hA : A = (((ContinuousLinearMap.id ℝ ℝ).prodMap DC).prodMap DD).comp
      (L : Coords m n →L[ℝ] (ℝ × Vec m) × Vec n) := by
    have h : (F : Coords m n → (ℝ × Sphere E) × Sphere V) = Q ∘ L := rfl
    let AQ : Coords m n →L[ℝ] (ℝ × Euc m) × Euc n := mfderiv 𝓘(ℝ, Coords m n) (Model m n) (Q ∘ L) z
    have hAf : A = AQ :=
      mfderiv_congr h
    have hComp : AQ = DQ.comp DL := mfderiv_comp z hQL hL
    have hDQ' : DQ = _ := hDQ
    have hDL' : DL = (L : Coords m n →L[ℝ] (ℝ × Vec m) × Vec n) := hDL
    rw [hAf, hComp, hDQ', hDL']
  have hAu (v : Coords m n) : A v = (((P v).1, DC (B (P v).2)), DD (N (P v).2)) :=
    congrArg (fun k : Coords m n →L[ℝ] (ℝ × Euc m) × Euc n => k v) hA
  have hBase := riemannianMetricCoordinateMatrix_pair_scaled_chartInverse unitSphereRoundRiemannianMetric p
    (unitSphereRoundCoordinateBasis m) (B (P z).2) (B (P u).2) (B (P w).2) hP
  have hNormal := riemannianMetricCoordinateMatrix_pair_scaled_chartInverse unitSphereRoundRiemannianMetric q
    (unitSphereRoundCoordinateBasis n) (N (P z).2) (N (P u).2) (N (P w).2) hQ
  rw [unitSphereRoundRiemannianMetric_coordinateMatrix] at hBase hNormal
  change B (P u).2 ⬝ᵥ (Round m (B (P z).2) *ᵥ B (P w).2) =
    unitSphereRoundRiemannianMetric.inner (C (B (P z).2)) (DC (B (P u).2)) (DC (B (P w).2)) at hBase
  change N (P u).2 ⬝ᵥ (Round n (N (P z).2) *ᵥ N (P w).2) =
    unitSphereRoundRiemannianMetric.inner (D (N (P z).2)) (DD (N (P u).2)) (DD (N (P w).2)) at hNormal
  have hTime : (firstCoordinateProjection u : PUnit.{1} → ℝ) ⬝ᵥ
      (1 : Matrix PUnit.{1} PUnit.{1} ℝ) *ᵥ firstCoordinateProjection w = (P u).1 * (P w).1 := by
    rw [Matrix.one_mulVec]
    simp [dotProduct, P, collarCoordinateComponents, firstCoordinateProjection]
  change u ⬝ᵥ (g z *ᵥ w) = framedSurgeryCylinderPairing c (F z) (A u) (A w)
  change u ⬝ᵥ (productCoordinateMetric (fun _ : PUnit.{1} → ℝ => 1)
    (productCoordinateMetric (fun x => c • Round n x) (Round m)) z *ᵥ w) = _
  rw [productCoordinateMetric_pair, productCoordinateMetric_pair, hTime, smul_mulVec, dotProduct_smul]
  rw [hAu u, hAu w]
  change (P u).1 * (P w).1 + (c * (N (P u).2 ⬝ᵥ (Round n (N (P z).2) *ᵥ N (P w).2)) +
    B (P u).2 ⬝ᵥ (Round m (B (P z).2) *ᵥ B (P w).2)) = _
  rw [hBase, hNormal]
  change (P u).1 * (P w).1 + (c * unitSphereRoundRiemannianMetric.inner (D (N (P z).2))
    (DD (N (P u).2)) (DD (N (P w).2)) +
    unitSphereRoundRiemannianMetric.inner (C (B (P z).2)) (DC (B (P u).2)) (DC (B (P w).2))) =
    (P u).1 * (P w).1 + unitSphereRoundRiemannianMetric.inner (C (B (P z).2))
      (DC (B (P u).2)) (DC (B (P w).2)) +
      c * unitSphereRoundRiemannianMetric.inner (D (N (P z).2)) (DD (N (P u).2)) (DD (N (P w).2))
  ring

end

end Uniruledness.AbelianCover
