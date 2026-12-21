import Uniruledness.AbelianCover.KahlerCoordinateScalarBridge
import Uniruledness.AbelianCover.HolomorphicAtlasDeRhamTwo

/-!
# A negative Ricci trace point gives a negative native scalar point
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Filter Matrix
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace M]
private abbrev V := I → ℂ
private abbrev E := I × Fin 2 → ℝ
private abbrev Mat := Matrix I I ℂ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transfer negativity of the real Ricci trace at a chart point to the
coordinate scalar curvature of its real Hermitian metric. -/
theorem kahlerAtlasScalar_exists_negative_of_trace
    (c : M → OpenPartialHomeomorph M (V (I := I)))
    (A : M → M → V (I := I) → V (I := I) →L[ℂ] V (I := I))
    (H : M → V (I := I) → Mat (I := I)) (η : closedChartTwoForms c A)
    (hH : ∀ i : M, ContDiffOn ℝ 2 (H i) (c i).target)
    (hPos : ∀ i : M, ∀ y ∈ (c i).target, (H i y).PosDef)
    (hAssoc : ∀ i : M, ∀ x : V (I := I), x ∈ (c i).target → ∀ j l : I, ∀ a v : ℂ,
      η.val i x ![Pi.single j a, Pi.single l v] = (star a * H i x j l * v).im)
    (D : E (I := I) ≃L[ℝ] V (I := I))
    (hTrace : ∃ q : M, ∃ hq : c q q ∈ (c q).target,
      let x := c q q
      let R := localComplexConnectionCurvature (kahlerCoordinateMatrixConnection (H q)) x
      letI : NormedAddCommGroup (V (I := I)) := (H q x).toNormedAddCommGroup (hPos q x hq)
      letI : SeminormedAddCommGroup (V (I := I)) := (H q x).toSeminormedAddCommGroup (hPos q x hq).posSemidef
      letI : InnerProductSpace ℂ (V (I := I)) := (H q x).toInnerProductSpace (hPos q x hq).posSemidef
      letI : InnerProductSpace ℝ (V (I := I)) := InnerProductSpace.complexToReal
      ∀ b : OrthonormalBasis I ℂ (V (I := I)),
        (∑ a : I × Fin 2, kahlerRealRicciContraction b (fun u v => (R u v).mulVecLin)
          (kahlerRealOrthonormalFrame b a) (kahlerRealOrthonormalFrame b a)) < 0) :
    ∃ q : M, ∃ hq : c q q ∈ (c q).target,
      let x := c q q
      let g := kahlerRealCoordinateMetric D (H q)
      coordinateScalarCurvature g (coordinateChristoffel g) (D.symm x) < 0 := by
  obtain ⟨q,hq,hNeg⟩ := hTrace
  let x := c q q
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ (c q).target := (c q).open_target.eventually_mem hq
  have hSmooth := smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) q
  refine ⟨q,hq,?_⟩
  exact kahlerCoordinateScalar_neg_of_realRicciTrace D (H q) (η.val q) x
    (hNear.mono fun y hy => (hH q).contDiffAt ((c q).open_target.mem_nhds hy))
    (hNear.mono fun y hy => hPos q y hy)
    (hNear.mono fun y hy => ⟨(hSmooth.contDiffAt ((c q).open_target.mem_nhds hy)).differentiableAt (by simp),
      closedChartTwoForms_closed η q y hy⟩)
    (hNear.mono (hAssoc q)) (hPos q x hq) hNeg

end

end Uniruledness.AbelianCover
