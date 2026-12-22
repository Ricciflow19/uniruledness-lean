import Uniruledness.AbelianCover.ProjectiveMetricLocalPositivity
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# A positive closed (1,1) form on the actual projective normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory ContinuousAlternatingMap Filter Set Topology Uniruledness.AppendixA
open scoped BigOperators ContDiff LinearAlgebra.Projectivization

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev I := ToricHomogeneousIndex
private abbrev J (i : I) := {j : I // j ≠ i}
private abbrev K (i : Fin 4) := {j : Fin 4 // j ≠ i}

local instance projectiveKahlerCharts : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i
private abbrev A := fun i j x => fderiv ℂ ((c i).symm.trans (c j)) x
private abbrev C (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose
private abbrev basePivot (i : Z) : I := Sum.inl (C i).baseIndex
private abbrev radicalPivot (i : Z) : Fin 4 := (C i).radicalOrder 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original complex threefold carries the restriction of the
positive projective metric from its actual product projective embedding.
In particular its native Kähler cone is nonempty. -/
theorem normalizationComplexPoints_exists_positiveClosedOneOneForm :
    ∃ η : closedChartTwoForms c A, η ∈ realOneOneChartForms c A ∧
      ∀ i x, x ∈ (c i).target → PositiveOnComplexLines (η.val i x) := by
  classical
  choose a F G hOpen hPoint hRange hAmbient hInv using toricComplexPoints_has_vertex_polynomial_chart
  let X (i : Z) (x : V) (j : J (basePivot i)) :=
    MvPolynomial.aeval ((C i).decode x).1 (F (C i).baseIndex j)
  let U (i : Z) (x : V) : I → ℂ := complexProjectiveChartVector (basePivot i) (X i x)
  let R (i : Z) (x : V) : Fin 4 → ℂ := branchComplexRadicalVector (C i).radicalOrder ((C i).decode x).2
  let W (i : Z) (x : V) (j : K (radicalPivot i)) := R i x j.val
  let density (i : Z) (x : V) := projectiveCoordinateNorm (X i x) * projectiveCoordinateNorm (W i x)
  let transition (i j : Z) (x : V) := U i x (basePivot j) * R i x (radicalPivot j)
  have hUOne (i : Z) (x : V) : U i x (basePivot i) = 1 := by simp [U,complexProjectiveChartVector]
  have hROne (i : Z) (x : V) : R i x (radicalPivot i) = 1 := branchComplexRadicalVector_denominator _ _
  have hUNZ (i : Z) (x : V) : U i x ≠ 0 := by
    intro h
    exact one_ne_zero ((hUOne i x).symm.trans (congrFun h (basePivot i)))
  have hRNZ (i : Z) (x : V) : R i x ≠ 0 := branchComplexRadicalVector_ne_zero _ _
  have hBaseDensity (i : Z) (x : V) : projectiveHomogeneousNormSq (U i x) = projectiveCoordinateNorm (X i x) := by
    rw [projectiveHomogeneousNormSq_eq_coordinateNorm (U i x) (basePivot i) (hUOne i x)]
    apply congrArg projectiveCoordinateNorm
    funext j
    simp [U,complexProjectiveChartVector,j.property]
  have hRadDensity (i : Z) (x : V) : projectiveHomogeneousNormSq (R i x) = projectiveCoordinateNorm (W i x) :=
    projectiveHomogeneousNormSq_eq_coordinateNorm (R i x) (radicalPivot i) (hROne i x)
  have hBaseChart (i : Z) : (C i).baseChart = a (C i).baseIndex := by
    funext z
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv I).injective
    exact Subtype.ext (((C i).baseChart_schemePoint z).symm.trans (hPoint (C i).baseIndex z))
  have hBasePoint (i : Z) (x : V) (hx : x ∈ (c i).target) :
      ((c i).symm x).val.1 = Projectivization.mk ℂ (U i x) (hUNZ i x) := by
    have h := congrArg Subtype.val ((C i).base_coordinate x hx)
    change ((c i).symm x).val.1 = ((C i).baseChart ((C i).decode x).1).val at h
    rw [hBaseChart i, hAmbient] at h
    exact h
  have hRadPoint (i : Z) (x : V) (hx : x ∈ (c i).target) :
      ((c i).symm x).val.2 = Projectivization.mk ℂ (R i x) (hRNZ i x) := by
    exact ((C i).radical_coordinate x hx).trans (branchComplexProjectiveChart_eq_mk_radicalVector _ _)
  have hOverlap (i j : Z) (x y : V) (hx : x ∈ (c i).target) (hy : y ∈ (c j).target)
      (hPointEq : (c i).symm x = (c j).symm y) :
      (U i x = U i x (basePivot j) • U j y ∧ U i x (basePivot j) ≠ 0) ∧
      (R i x = R i x (radicalPivot j) • R j y ∧ R i x (radicalPivot j) ≠ 0) := by
    have hU : Projectivization.mk ℂ (U i x) (hUNZ i x) = Projectivization.mk ℂ (U j y) (hUNZ j y) :=
      (hBasePoint i x hx).symm.trans ((congrArg (fun q : Z => q.val.1) hPointEq).trans (hBasePoint j y hy))
    have hR : Projectivization.mk ℂ (R i x) (hRNZ i x) = Projectivization.mk ℂ (R j y) (hRNZ j y) :=
      (hRadPoint i x hx).symm.trans ((congrArg (fun q : Z => q.val.2) hPointEq).trans (hRadPoint j y hy))
    exact ⟨projectiveNormalizedRepresentatives_scale (U i x) (U j y) (basePivot j) (hUOne j y) (hUNZ i x) (hUNZ j y) hU,
      projectiveNormalizedRepresentatives_scale (R i x) (R j y) (radicalPivot j) (hROne j y) (hRNZ i x) (hRNZ j y) hR⟩
  have hDecodeFst (i : Z) (x : V) (hx : x ∈ (c i).target) :
      AnalyticAt ℂ (fun y => ((C i).decode y).1) x :=
    ((ContinuousLinearMap.fst ℂ V V).analyticAt ((C i).decode x)).comp ((C i).decode_analytic x hx)
  have hDecodeSnd (i : Z) (x : V) (hx : x ∈ (c i).target) :
      AnalyticAt ℂ (fun y => ((C i).decode y).2) x :=
    ((ContinuousLinearMap.snd ℂ V V).analyticAt ((C i).decode x)).comp ((C i).decode_analytic x hx)
  have hX (i : Z) (x : V) (hx : x ∈ (c i).target) : AnalyticAt ℂ (X i) x := by
    apply AnalyticAt.pi
    intro j
    exact AnalyticAt.comp (f := fun v => ((C i).decode v).1)
      (g := fun z => MvPolynomial.aeval z (F (C i).baseIndex j)) (x := x)
      (complexPolynomial_analyticAt (F (C i).baseIndex j) ((C i).decode x).1) (hDecodeFst i x hx)
  have hU (i : Z) (x : V) (hx : x ∈ (c i).target) (j : I) : AnalyticAt ℂ (fun y => U i y j) x := by
    by_cases h : j = basePivot i
    · subst j
      rw [show (fun y => U i y (basePivot i)) = (fun _ : V => (1 : ℂ)) from funext (hUOne i)]
      exact analyticAt_const
    · let L : (J (basePivot i) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ⟨j,h⟩
      have hAna := (L.analyticAt (X i x)).comp (hX i x hx)
      change AnalyticAt ℂ (fun y => X i y ⟨j,h⟩) x at hAna
      simpa only [U,complexProjectiveChartVector,dite_eq_right h] using hAna
  have hR (i : Z) (x : V) (hx : x ∈ (c i).target) (j : Fin 4) : AnalyticAt ℂ (fun y => R i y j) x := by
    by_cases hj : j = radicalPivot i
    · subst j
      simpa only [R,branchComplexRadicalVector_denominator] using (analyticAt_const : AnalyticAt ℂ (fun _ : V => (1 : ℂ)) x)
    · let π := (C i).radicalOrder
      have hLast : π.symm j ≠ Fin.last 3 := by
        intro hEq
        apply hj
        rw [← π.apply_symm_apply j, hEq]
        rfl
      obtain ⟨k,hk⟩ := Fin.exists_castSucc_eq.mpr hLast
      have hIndex : π k.castSucc = j := by rw [hk, π.apply_symm_apply]
      rw [← hIndex]
      have hAna : AnalyticAt ℂ (fun y => ((C i).decode y).2 k) x :=
        AnalyticAt.comp (f := fun y => ((C i).decode y).2) (g := (ContinuousLinearMap.proj k : V →L[ℂ] ℂ))
          (x := x) ((ContinuousLinearMap.proj k : V →L[ℂ] ℂ).analyticAt ((C i).decode x).2) (hDecodeSnd i x hx)
      have hFun : (fun y => R i y (π k.castSucc)) = (fun y => ((C i).decode y).2 k) :=
        funext fun y => branchComplexRadicalVector_numerator π ((C i).decode y).2 k
      rw [hFun]
      exact hAna
  have hW (i : Z) (x : V) (hx : x ∈ (c i).target) : AnalyticAt ℂ (W i) x :=
    AnalyticAt.pi (fun j => hR i x hx j.val)
  have hTransition (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      AnalyticAt ℂ (transition i j) x ∧ transition i j x ≠ 0 := by
    let y := c j ((c i).symm x)
    have hy : y ∈ (c j).target := (c j).map_source hx.2
    have hEq : (c i).symm x = (c j).symm y := ((c j).left_inv hx.2).symm
    obtain ⟨⟨_,hU₀⟩,⟨_,hR₀⟩⟩ := hOverlap i j x y hx.1 hy hEq
    exact ⟨(hU i x hx.1 (basePivot j)).mul (hR i x hx.1 (radicalPivot j)),mul_ne_zero hU₀ hR₀⟩
  let metric : ChartHermitianLineMetric c transition := {
    density := density
    smooth i x hx := ((projectiveCoordinateNorm_smooth.contDiffAt.comp x
      (((hX i x hx).contDiffAt : ContDiffAt ℂ ∞ _ _).restrict_scalars ℝ)).mul
      (projectiveCoordinateNorm_smooth.contDiffAt.comp x
        (((hW i x hx).contDiffAt : ContDiffAt ℂ ∞ _ _).restrict_scalars ℝ))).contDiffWithinAt
    positive := fun i x _ => mul_pos (projectiveCoordinateNorm_pos (X i x)) (projectiveCoordinateNorm_pos (W i x))
    transition := by
      intro i j q hi hj
      let x := c i q
      let y := c j q
      obtain ⟨⟨hsU,_⟩,⟨hsR,_⟩⟩ := hOverlap i j x y ((c i).map_source hi) ((c j).map_source hj)
        (((c i).left_inv hi).trans ((c j).left_inv hj).symm)
      change projectiveCoordinateNorm (X i x) * projectiveCoordinateNorm (W i x) =
        projectiveCoordinateNorm (X j y) * projectiveCoordinateNorm (W j y) *
          Complex.normSq (U i x (basePivot j) * R i x (radicalPivot j))
      have hNormU := (congrArg projectiveHomogeneousNormSq hsU).trans
        (projectiveHomogeneousNormSq_smul _ _)
      have hNormR := (congrArg projectiveHomogeneousNormSq hsR).trans
        (projectiveHomogeneousNormSq_smul _ _)
      rw [← hBaseDensity i x, ← hRadDensity i x, ← hBaseDensity j y, ← hRadDensity j y,
        hNormU, hNormR, Complex.normSq_mul]
      ring }
  let hT (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
      AnalyticAt ℂ ((c i).symm.trans (c j)) x := (C i).transition_analyticAt (C j) x hx.1 hx.2
  let η := chartHermitianLineMetricCurvature c A transition hT
    (fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (hTransition i j x hx).1) (fun i j x hx => (hTransition i j x hx).2) metric
  refine ⟨η,?_ ,?_⟩
  · intro i x hx u v
    have hLog : ContDiffAt ℝ 2 (fun y => Real.log (density i y)) x :=
      (((metric.smooth i).log (fun z hz => (metric.positive i z hz).ne')).contDiffAt
        ((c i).open_target.mem_nhds hx)).of_le (by simp)
    exact extDeriv_complexPotentialOneForm_complexStructure_invariant hLog u v
  · intro i x hx
    let back (p : (J (basePivot i) → ℂ) × (K (radicalPivot i) → ℂ)) : V × V :=
      ((fun k => MvPolynomial.aeval p.1 (G (C i).baseIndex k)),
        fun k => p.2 ⟨(C i).radicalOrder k.castSucc,fun h => (ne_of_lt k.castSucc_lt_last) ((C i).radicalOrder.injective h)⟩)
    let forward (v : V) := (X i v,W i v)
    have hBack (v : V) : back (forward v) = (C i).decode v := by
      apply Prod.ext
      · exact hInv (C i).baseIndex ((C i).decode v).1
      · funext k
        exact branchComplexRadicalVector_numerator _ _ k
    have hForward : AnalyticAt ℂ forward x := (hX i x hx).prod (hW i x hx)
    have hBackF : AnalyticAt ℂ (fun p : J (basePivot i) → ℂ => fun k => MvPolynomial.aeval p (G (C i).baseIndex k))
        (X i x) := AnalyticAt.pi (fun k => complexPolynomial_analyticAt (G (C i).baseIndex k) (X i x))
    have hBackS : AnalyticAt ℂ (fun p : K (radicalPivot i) → ℂ =>
        fun k : Fin 3 => p ⟨(C i).radicalOrder k.castSucc,fun h => (ne_of_lt k.castSucc_lt_last) ((C i).radicalOrder.injective h)⟩) (W i x) :=
      AnalyticAt.pi (fun k => (ContinuousLinearMap.proj _ : (K (radicalPivot i) → ℂ) →L[ℂ] ℂ).analyticAt (W i x))
    have hBackA1 : AnalyticAt ℂ (fun p : (J (basePivot i) → ℂ) × (K (radicalPivot i) → ℂ) =>
        fun k => MvPolynomial.aeval p.1 (G (C i).baseIndex k)) (forward x) :=
      AnalyticAt.comp (f := Prod.fst) (g := fun p k => MvPolynomial.aeval p (G (C i).baseIndex k))
        (x := forward x) hBackF ((ContinuousLinearMap.fst ℂ _ _).analyticAt (forward x))
    have hBackA2 : AnalyticAt ℂ (fun p : (J (basePivot i) → ℂ) × (K (radicalPivot i) → ℂ) =>
        fun k : Fin 3 => p.2 ⟨(C i).radicalOrder k.castSucc,fun h => (ne_of_lt k.castSucc_lt_last) ((C i).radicalOrder.injective h)⟩) (forward x) :=
      AnalyticAt.comp (f := Prod.snd) (g := fun (p : K (radicalPivot i) → ℂ) (k : Fin 3) => p ⟨(C i).radicalOrder k.castSucc,
        fun h => (ne_of_lt k.castSucc_lt_last) ((C i).radicalOrder.injective h)⟩)
        (x := forward x) hBackS ((ContinuousLinearMap.snd ℂ _ _).analyticAt (forward x))
    have hBackA : AnalyticAt ℂ back (forward x) := hBackA1.prod hBackA2
    let inverse := (C i).encode ∘ back
    have hInverse : AnalyticAt ℂ inverse (forward x) := by
      apply AnalyticAt.comp (f := back) (g := (C i).encode) _ hBackA
      rw [hBack]
      exact (C i).encode_analytic x hx
    have hNear : inverse ∘ forward =ᶠ[𝓝 x] id := by
      filter_upwards [(c i).open_target.eventually_mem hx] with v hv
      change (C i).encode (back (forward v)) = v
      rw [hBack, (C i).encode_decode v hv]
    have hDeriv : (fderiv ℂ inverse (forward x)).comp (fderiv ℂ forward x) = ContinuousLinearMap.id ℂ V := by
      rw [← (hInverse.differentiableAt.hasFDerivAt.comp x hForward.differentiableAt.hasFDerivAt).fderiv,
        hNear.fderiv_eq, fderiv_id]
    have hJoint : Function.Injective (fun v => (fderiv ℂ (X i) x v,fderiv ℂ (W i) x v)) := by
      intro u v huv
      have hFDeriv : fderiv ℂ forward x = (fderiv ℂ (X i) x).prod (fderiv ℂ (W i) x) :=
        ((hX i x hx).differentiableAt.hasFDerivAt.prodMk (hW i x hx).differentiableAt.hasFDerivAt).fderiv
      have hEq : fderiv ℂ forward x u = fderiv ℂ forward x v := by rw [hFDeriv]; exact huv
      have h := congrArg (fderiv ℂ inverse (forward x)) hEq
      change ((fderiv ℂ inverse (forward x)).comp (fderiv ℂ forward x)) u =
        ((fderiv ℂ inverse (forward x)).comp (fderiv ℂ forward x)) v at h
      rwa [hDeriv] at h
    exact projectiveMetric_curvature_pos_of_joint_immersion (hX i x hx) (hW i x hx) hJoint

end

end Uniruledness.AbelianCover
