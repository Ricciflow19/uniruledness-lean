import Uniruledness.AbelianCover.HolomorphicAtlasFormPullback

/-!
# Writing real forms in a different holomorphic atlas
-/

namespace Uniruledness.AbelianCover

open Filter Set ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {M E I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

/-- The real form transition derivative in a holomorphic chart family. -/
abbrev holomorphicAtlasDerivative (c : I → OpenPartialHomeomorph M E) (i j : I) (x : E) :=
  fderiv ℂ ((c i).symm.trans (c j)) x

omit [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem chartTransition_eventuallyEq_comp (a b d : OpenPartialHomeomorph M E) (x : E)
    (hx : x ∈ (a.symm.trans b).source) :
    (a.symm.trans d : E → E) =ᶠ[𝓝 x] (b.symm.trans d : E → E) ∘ (a.symm.trans b : E → E) := by
  filter_upwards [(a.symm.trans b).open_source.eventually_mem hx] with y hy
  have h : a.symm y ∈ b.source := hy.2
  exact (congrArg d (b.left_inv h)).symm

private theorem chartTransition_real_fderiv_comp (a b d : OpenPartialHomeomorph M E) (x : E)
    (hx : x ∈ (a.symm.trans b).source)
    (h₁ : AnalyticAt ℂ (a.symm.trans b) x) (h₂ : AnalyticAt ℂ (b.symm.trans d) ((a.symm.trans b) x)) :
    fderiv ℝ (a.symm.trans d : E → E) x =
      (fderiv ℝ (b.symm.trans d : E → E) ((a.symm.trans b) x)).comp
        (fderiv ℝ (a.symm.trans b : E → E) x) :=
  ((chartTransition_eventuallyEq_comp a b d x hx).fderiv_eq (𝕜 := ℝ)).trans
    (fderiv_comp x (h₂.differentiableAt.restrictScalars ℝ) (h₁.differentiableAt.restrictScalars ℝ))

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph M E} {s : M → J}
  (hCC : ∀ i j, ∀ x ∈ ((c i).symm.trans (c j)).source, AnalyticAt ℂ ((c i).symm.trans (c j)) x)
  (hDD : ∀ i j, ∀ x ∈ ((d i).symm.trans (d j)).source, AnalyticAt ℂ ((d i).symm.trans (d j)) x)
  (hCD : ∀ i j, ∀ x ∈ ((c i).symm.trans (d j)).source, AnalyticAt ℂ ((c i).symm.trans (d j)) x)
  (hs : ∀ p, p ∈ (d (s p)).source)

/-- Express a form in the source atlas, choosing a target chart
containing the same point. -/
def atlasChartForm_change {n : ℕ} (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph M E)
    (s : M → J) (η : J → E → Form (E := E) n) (i : I) (x : E) : Form (E := E) n :=
  let j := s ((c i).symm x)
  let P := (c i).symm.trans (d j)
  (η j (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x)

include hDD hCD in
private theorem atlasChartForm_change_eq_target {n : ℕ}
    {η : J → E → Form (E := E) n} (hη : η ∈ smoothCompatibleChartForms d (holomorphicAtlasDerivative d) n)
    (i : I) (j k : J) (x : E) (hj : x ∈ ((c i).symm.trans (d j)).source)
    (hk : x ∈ ((c i).symm.trans (d k)).source) :
    let P := (c i).symm.trans (d j)
    let Q := (c i).symm.trans (d k)
    (η j (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) =
      (η k (Q x)).compContinuousLinearMap (fderiv ℝ (Q : E → E) x) := by
  let P := (c i).symm.trans (d j)
  let Q := (c i).symm.trans (d k)
  let T := (d j).symm.trans (d k)
  have hInv : (d j).symm (P x) = (c i).symm x := (d j).left_inv hj.2
  have hS : P x ∈ T.source := by
    change P x ∈ (d j).target ∧ (d j).symm (P x) ∈ (d k).source
    rw [hInv]
    exact ⟨(d j).map_source hj.2, hk.2⟩
  have hAt : T (P x) = Q x := congrArg (d k) hInv
  have hTP := hDD j k _ hS
  have hD := chartTransition_real_fderiv_comp (c i) (d j) (d k) x hj (hCD i j x hj) hTP
  have hForm := smoothCompatibleChartForms_pullback hη j k (P x) hS
  change η j (P x) = (η k (T (P x))).compContinuousLinearMap
    ((fderiv ℂ (T : E → E) (P x)).restrictScalars ℝ) at hForm
  change (η j (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) =
    (η k (Q x)).compContinuousLinearMap (fderiv ℝ (Q : E → E) x)
  rw [hForm, hAt, ← hTP.differentiableAt.fderiv_restrictScalars ℝ, hD]
  rfl

include hDD hCD hs in
/-- Locally the target chart in a change of atlas can be held fixed. -/
theorem atlasChartForm_change_eventuallyEq {n : ℕ}
    {η : J → E → Form (E := E) n} (hη : η ∈ smoothCompatibleChartForms d (holomorphicAtlasDerivative d) n)
    (i : I) (j : J) (x : E) (hx : x ∈ ((c i).symm.trans (d j)).source) :
    let P := (c i).symm.trans (d j)
    atlasChartForm_change c d s η i =ᶠ[𝓝 x]
      fun y => (η j (P y)).compContinuousLinearMap (fderiv ℝ (P : E → E) y) := by
  filter_upwards [((c i).symm.trans (d j)).open_source.eventually_mem hx] with y hy
  exact atlasChartForm_change_eq_target hDD hCD hη i (s ((c i).symm y)) j y ⟨hy.1, hs _⟩ hy

variable [CompleteSpace E]

include hCC hDD hCD hs in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing holomorphic coordinates preserves smoothness and overlap
compatibility of the form. -/
theorem atlasChartForm_change_mem {n : ℕ}
    {η : J → E → Form (E := E) n} (hη : η ∈ smoothCompatibleChartForms d (holomorphicAtlasDerivative d) n) :
    atlasChartForm_change c d s η ∈ smoothCompatibleChartForms c (holomorphicAtlasDerivative c) n := by
  refine ⟨?_, ?_⟩
  · intro i x hx
    let j := s ((c i).symm x)
    let P := (c i).symm.trans (d j)
    have hp : x ∈ P.source := ⟨hx, hs _⟩
    have hPR : ContDiffAt ℝ ∞ (P : E → E) x :=
      ((hCD i j x hp).contDiffAt : ContDiffAt ℂ ∞ (P : E → E) x).restrict_scalars ℝ
    have hDP : ContDiffAt ℝ ∞ (fderiv ℝ (P : E → E)) x := hPR.fderiv_right (by simp)
    have hηP : ContDiffAt ℝ ∞ (η j ∘ P) x :=
      ((smoothCompatibleChartForms_smooth hη j).contDiffAt
        ((d j).open_target.mem_nhds ((d j).map_source hp.2))).comp x hPR
    have hC : ContDiff ℝ ∞ (compContinuousLinearMapCLM :
        (E →L[ℝ] E) → (Form (E := E) n →L[ℝ] Form (E := E) n)) := by
      rw [← contDiffOn_univ]
      exact (cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
    have hF : ContDiffAt ℝ ∞ (fun y => (η j (P y)).compContinuousLinearMap (fderiv ℝ (P : E → E) y)) x :=
      (hC.contDiffAt.comp x hDP).clm_apply hηP
    exact (hF.congr_of_eventuallyEq (atlasChartForm_change_eventuallyEq hDD hCD hs hη i j x hp)).contDiffWithinAt
  · intro i j x hx
    let T := (c i).symm.trans (c j)
    let k := s ((c i).symm x)
    let P := (c i).symm.trans (d k)
    let Q := (c j).symm.trans (d k)
    have hInv : (c j).symm (T x) = (c i).symm x := (c j).left_inv hx.2
    have hK : s ((c j).symm (T x)) = k := congrArg s hInv
    have hAt : P x = Q (T x) := (chartTransition_eventuallyEq_comp (c i) (c j) (d k) x hx).eq_of_nhds
    have hQ : T x ∈ Q.source := by
      change T x ∈ (c j).target ∧ (c j).symm (T x) ∈ (d k).source
      rw [hInv]
      exact ⟨(c j).map_source hx.2, hs _⟩
    have hT := hCC i j x hx
    have hD := chartTransition_real_fderiv_comp (c i) (c j) (d k) x hx hT (hCD j k _ hQ)
    change (η k (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) =
      (atlasChartForm_change c d s η j (T x)).compContinuousLinearMap
        ((fderiv ℂ (T : E → E) x).restrictScalars ℝ)
    unfold atlasChartForm_change
    rw [hK, hAt, hD, ← hT.differentiableAt.fderiv_restrictScalars ℝ]
    rfl

include hDD hCD hs in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior differentiation commutes with the change of coordinates. -/
theorem atlasChartForm_change_extDeriv {n : ℕ}
    {η : J → E → Form (E := E) n} (hη : η ∈ smoothCompatibleChartForms d (holomorphicAtlasDerivative d) n)
    (i : I) (j : J) (x : E) (hx : x ∈ ((c i).symm.trans (d j)).source) :
    let P := (c i).symm.trans (d j)
    extDeriv (atlasChartForm_change c d s η i) x =
      (extDeriv (η j) (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) := by
  let P := (c i).symm.trans (d j)
  have hNear := atlasChartForm_change_eventuallyEq hDD hCD hs hη i j x hx
  have hPR : ContDiffAt ℝ 2 (P : E → E) x :=
    ((hCD i j x hx).contDiffAt : ContDiffAt ℂ 2 (P : E → E) x).restrict_scalars ℝ
  have hηP := ((smoothCompatibleChartForms_smooth hη j).contDiffAt
    ((d j).open_target.mem_nhds ((d j).map_source hx.2))).differentiableAt (by simp)
  rw [hNear.extDeriv_eq]
  exact extDeriv_pullback hηP hPR (by simp)

include hCC hDD hCD hs in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Express a closed two-form in a different compatible atlas. -/
def closedChartTwoForms_change :
    closedChartTwoForms d (holomorphicAtlasDerivative d) →ₗ[ℝ] closedChartTwoForms c (holomorphicAtlasDerivative c) where
  toFun η := ⟨atlasChartForm_change c d s η.val, by
    refine ⟨atlasChartForm_change_mem hCC hDD hCD hs η.property.1, ?_⟩
    intro i x hx
    let j := s ((c i).symm x)
    let P := (c i).symm.trans (d j)
    have hP : x ∈ P.source := ⟨hx, hs _⟩
    rw [atlasChartForm_change_extDeriv hDD hCD hs η.property.1 i j x hP]
    change (extDeriv (η.val j) (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) = 0
    rw [closedChartTwoForms_closed η j (P x) ((d j).map_source hP.2)]
    exact map_zero (compContinuousLinearMapₗ _)⟩
  map_add' α β := by
    apply Subtype.ext
    funext i x
    exact map_add (compContinuousLinearMapₗ _) _ _
  map_smul' r α := by
    apply Subtype.ext
    funext i x
    exact map_smul (compContinuousLinearMapₗ _) r _

include hCC hDD hCD hs in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem closedChartTwoForms_change_mem_exact {η : closedChartTwoForms d (holomorphicAtlasDerivative d)}
    (hη : η ∈ exactChartTwoForms d (holomorphicAtlasDerivative d)) :
    closedChartTwoForms_change hCC hDD hCD hs η ∈ exactChartTwoForms c (holomorphicAtlasDerivative c) := by
  obtain ⟨θ, hθ⟩ := hη
  refine ⟨⟨atlasChartForm_change c d s θ.val, atlasChartForm_change_mem hCC hDD hCD hs θ.property⟩, ?_⟩
  intro i x hx
  let j := s ((c i).symm x)
  let P := (c i).symm.trans (d j)
  have hp : x ∈ P.source := ⟨hx, hs _⟩
  change (η.val j (P x)).compContinuousLinearMap (fderiv ℝ (P : E → E) x) =
    extDeriv (atlasChartForm_change c d s θ.val i) x
  rw [atlasChartForm_change_extDeriv hDD hCD hs θ.property i j x hp, hθ j (P x) ((d j).map_source hp.2)]

include hCC hDD hCD hs in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real degree-two de Rham class expressed in a different
compatible holomorphic atlas. -/
def atlasDeRhamTwo_change : AtlasDeRhamTwo d (holomorphicAtlasDerivative d) →ₗ[ℝ]
    AtlasDeRhamTwo c (holomorphicAtlasDerivative c) := by
  let D := exactChartTwoForms d (holomorphicAtlasDerivative d)
  let P := closedChartTwoForms_change hCC hDD hCD hs
  let F (a : AtlasDeRhamTwo d (holomorphicAtlasDerivative d)) : AtlasDeRhamTwo c (holomorphicAtlasDerivative c) :=
    Quotient.liftOn a (fun η => Submodule.Quotient.mk (P η)) fun η ξ h => by
      have hD : η - ξ ∈ D := (Submodule.quotientRel_def (R := ℝ) D (x := η) (y := ξ)).mp h
      have hSub : P (η - ξ) = P η - P ξ := by
        apply Subtype.ext
        funext i x
        rfl
      rw [Submodule.Quotient.eq, ← hSub]
      exact closedChartTwoForms_change_mem_exact hCC hDD hCD hs hD
  refine ⟨⟨F, ?_⟩, ?_⟩
  · intro a b
    refine Quotient.inductionOn a fun η => Quotient.inductionOn b fun ξ => ?_
    change (Submodule.Quotient.mk (P (η + ξ)) : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) =
      Submodule.Quotient.mk (P η) + Submodule.Quotient.mk (P ξ)
    rw [P.map_add]
    rfl
  · intro r a
    refine Quotient.inductionOn a fun η => ?_
    change (Submodule.Quotient.mk (P (r • η)) : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) =
      r • Submodule.Quotient.mk (P η)
    rw [P.map_smul]
    rfl

variable {t : M → I}
  (hDC : ∀ i j, ∀ x ∈ ((d i).symm.trans (c j)).source, AnalyticAt ℂ ((d i).symm.trans (c j)) x)
  (ht : ∀ p, p ∈ (c (t p)).source)

include hCC hCD hDC hs ht in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem atlasChartForm_change_roundTrip {n : ℕ}
    {η : I → E → Form (E := E) n} (hη : η ∈ smoothCompatibleChartForms c (holomorphicAtlasDerivative c) n)
    (i : I) (x : E) (hx : x ∈ (c i).target) :
    atlasChartForm_change c d s (atlasChartForm_change d c t η) i x = η i x := by
  let p := (c i).symm x
  let j := s p
  let k := t p
  let T := (c i).symm.trans (d j)
  let S := (d j).symm.trans (c k)
  let R := (c i).symm.trans (c k)
  have hT : x ∈ T.source := ⟨hx, hs _⟩
  have hR : x ∈ R.source := ⟨hx, ht _⟩
  have hInv : (d j).symm (T x) = p := (d j).left_inv hT.2
  have hK : t ((d j).symm (T x)) = k := congrArg t hInv
  have hS : T x ∈ S.source := by
    change T x ∈ (d j).target ∧ (d j).symm (T x) ∈ (c k).source
    rw [hInv]
    exact ⟨(d j).map_source hT.2, ht _⟩
  have hAt : R x = S (T x) := (chartTransition_eventuallyEq_comp (c i) (d j) (c k) x hT).eq_of_nhds
  have hD := chartTransition_real_fderiv_comp (c i) (d j) (c k) x hT (hCD i j x hT) (hDC j k _ hS)
  have hForm := smoothCompatibleChartForms_pullback hη i k x hR
  change η i x = (η k (R x)).compContinuousLinearMap ((fderiv ℂ (R : E → E) x).restrictScalars ℝ) at hForm
  change (atlasChartForm_change d c t η j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) = η i x
  unfold atlasChartForm_change
  rw [hK, hForm, hAt, ← (hCC i k x hR).differentiableAt.fderiv_restrictScalars ℝ, hD]
  rfl

include hCC hDD hCD hDC hs ht in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing a de Rham class to a compatible atlas and back gives
the original class. -/
theorem atlasDeRhamTwo_change_roundTrip (a : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) :
    atlasDeRhamTwo_change hCC hDD hCD hs (atlasDeRhamTwo_change hDD hCC hDC ht a) = a := by
  refine Quotient.inductionOn a fun η => ?_
  change (Submodule.Quotient.mk (closedChartTwoForms_change hCC hDD hCD hs
    (closedChartTwoForms_change hDD hCC hDC ht η)) : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) =
      Submodule.Quotient.mk η
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  change atlasChartForm_change c d s (atlasChartForm_change d c t η.val) i x - η.val i x =
    extDeriv (0 : E → Form (E := E) 1) x
  rw [atlasChartForm_change_roundTrip hCC hCD hs hDC ht η.property.1 i x hx, sub_self, chartForm_extDeriv_zero]

section Composition

variable {K : Type*} {e : K → OpenPartialHomeomorph M E} {r : M → K}
  (hEE : ∀ i j, ∀ x ∈ ((e i).symm.trans (e j)).source, AnalyticAt ℂ ((e i).symm.trans (e j)) x)
  (hCE : ∀ i j, ∀ x ∈ ((c i).symm.trans (e j)).source, AnalyticAt ℂ ((c i).symm.trans (e j)) x)
  (hDE : ∀ i j, ∀ x ∈ ((d i).symm.trans (e j)).source, AnalyticAt ℂ ((d i).symm.trans (e j)) x)
  (hr : ∀ p, p ∈ (e (r p)).source)

include hCC hDD hCD hs hEE hCE hDE hr in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The successive changes of chart for a real de Rham class agree
with the direct change to the final chart family. -/
theorem atlasDeRhamTwo_change_comp (a : AtlasDeRhamTwo e (holomorphicAtlasDerivative e)) :
    atlasDeRhamTwo_change hCC hDD hCD hs (atlasDeRhamTwo_change hDD hEE hDE hr a) =
      atlasDeRhamTwo_change hCC hEE hCE hr a := by
  refine Quotient.inductionOn a fun η => ?_
  change (Submodule.Quotient.mk (closedChartTwoForms_change hCC hDD hCD hs
    (closedChartTwoForms_change hDD hEE hDE hr η)) : AtlasDeRhamTwo c (holomorphicAtlasDerivative c)) =
      Submodule.Quotient.mk (closedChartTwoForms_change hCC hEE hCE hr η)
  rw [atlasDeRhamTwo_classes_eq_iff]
  refine ⟨0, fun i x hx => ?_⟩
  let p := (c i).symm x
  let j := s p
  let k := r p
  let T := (c i).symm.trans (d j)
  let S := (d j).symm.trans (e k)
  let R := (c i).symm.trans (e k)
  have hT : x ∈ T.source := ⟨hx, hs _⟩
  have hInv : (d j).symm (T x) = p := (d j).left_inv hT.2
  have hK : r ((d j).symm (T x)) = k := congrArg r hInv
  have hS : T x ∈ S.source := by
    change T x ∈ (d j).target ∧ (d j).symm (T x) ∈ (e k).source
    rw [hInv]
    exact ⟨(d j).map_source hT.2, hr _⟩
  have hAt : R x = S (T x) := (chartTransition_eventuallyEq_comp (c i) (d j) (e k) x hT).eq_of_nhds
  have hD := chartTransition_real_fderiv_comp (c i) (d j) (e k) x hT (hCD i j x hT) (hDE j k _ hS)
  have hEq : atlasChartForm_change c d s (atlasChartForm_change d e r η.val) i x =
      atlasChartForm_change c e r η.val i x := by
    change (atlasChartForm_change d e r η.val j (T x)).compContinuousLinearMap (fderiv ℝ (T : E → E) x) =
      (η.val k (R x)).compContinuousLinearMap (fderiv ℝ (R : E → E) x)
    unfold atlasChartForm_change
    rw [hK, hAt, hD]
    rfl
  change atlasChartForm_change c d s (atlasChartForm_change d e r η.val) i x -
    atlasChartForm_change c e r η.val i x = extDeriv (0 : E → Form (E := E) 1) x
  rw [hEq, sub_self, chartForm_extDeriv_zero]

end Composition

end

end Uniruledness.AbelianCover
