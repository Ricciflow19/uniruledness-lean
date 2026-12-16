import Uniruledness.AbelianCover.ManifoldRegularHeightChart
import Uniruledness.AbelianCover.HeightPreservingJacobian

/-! The native smooth structure on a regular level of a real height. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

private abbrev V (I : Type*) := I → ℝ
private abbrev Model (I : Type*) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev Slice (d : ℕ) := V (Fin d)
private abbrev HeightModel (d : ℕ) := 𝓘(ℝ, ℝ × Slice d)

/-- Ambient charts adapted to a fixed regular level. -/
structure RegularLevelAtlas (f : M → ℝ) (a : ℝ) (d : ℕ) where
  ambient : {x : M // f x = a} → OpenPartialHomeomorph M (ℝ × Slice d)
  mem_source : ∀ p, p.1 ∈ (ambient p).source
  smooth : ∀ p, ContMDiffOn (Model I) (HeightModel d) ∞ (ambient p) (ambient p).source
  inverse_smooth : ∀ p, ContMDiffOn (HeightModel d) (Model I) ∞ (ambient p).symm (ambient p).target
  height_eq : ∀ p x, x ∈ (ambient p).source → (ambient p x).1 = f x

/-- The regular-height chart at every point provides an adapted atlas. -/
theorem exists_regularLevelAtlas (f : M → ℝ) (a : ℝ) (d : ℕ)
    (hDim : Fintype.card I = d + 1) (hf : ContMDiff (Model I) 𝓘(ℝ, ℝ) ∞ f)
    (hReg : ∀ x, f x = a → mfderiv (Model I) 𝓘(ℝ, ℝ) f x ≠ 0) :
    Nonempty (RegularLevelAtlas (I := I) f a d) := by
  choose e hE _ hSm hInv hHeight using fun p : {x : M // f x = a} =>
    exists_manifoldRegularHeightChart f p.1 hf (hReg p.1 p.2) hDim
  exact ⟨⟨e, hE, hSm, hInv, hHeight⟩⟩

variable {f : M → ℝ} {a : ℝ} {d : ℕ}

private def adaptHeightSliceChart (A : RegularLevelAtlas (I := I) f a d) (p : {x : M // f x = a}) :
    OpenPartialHomeomorph {x : M // f x = a} (Slice d) := by
  classical
  let e := A.ambient p
  let T := {v : Slice d | (a, v) ∈ e.target}
  let inv (v : Slice d) : {x : M // f x = a} :=
    if hv : v ∈ T then
      ⟨e.symm (a, v), by
        have h := A.height_eq p (e.symm (a, v)) (e.map_target hv)
        rw [e.right_inv hv] at h
        exact h.symm⟩
    else p
  have hFirst (y : {x : M // f x = a}) (hy : y.1 ∈ e.source) : (a, (e y.1).2) = e y.1 :=
    Prod.ext ((A.height_eq p y.1 hy).trans y.2).symm rfl
  refine
    { toFun := fun y => (e y.1).2
      invFun := inv
      source := Subtype.val ⁻¹' e.source
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
      continuousOn_toFun := continuous_snd.comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h))
      continuousOn_invFun := ?_ }
  · intro y hy
    change (a, (e y.1).2) ∈ e.target
    rw [hFirst y hy]
    exact e.map_source hy
  · intro v hv
    change (inv v).1 ∈ e.source
    simp only [inv, dite_eq_left hv]
    exact e.map_target hv
  · intro y hy
    have hT : (e y.1).2 ∈ T := by
      change (a, (e y.1).2) ∈ e.target
      rw [hFirst y hy]
      exact e.map_source hy
    apply Subtype.ext
    change (inv (e y.1).2).1 = _
    rw [show (inv (e y.1).2).1 = e.symm (a, (e y.1).2) by simp only [inv, dite_eq_left hT],
      hFirst y hy, e.left_inv hy]
  · intro v hv
    change (e (inv v).1).2 = v
    rw [show (inv v).1 = e.symm (a, v) by simp only [inv, dite_eq_left hv], e.right_inv hv]
  · refine (Topology.IsInducing.continuousOn_iff (f := inv) (s := T)
      (Topology.IsInducing.subtypeVal (t := {x : M | f x = a}))).mpr ?_
    apply (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)).congr
    intro v hv
    simp only [Function.comp_apply, inv, dite_eq_left hv, id_eq]

omit [DecidableEq I] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in

private theorem adaptHeightSliceChart_symm_coe (A : RegularLevelAtlas (I := I) f a d)
    (p : {x : M // f x = a}) {v : Slice d} (hv : v ∈ (adaptHeightSliceChart A p).target) :
    ((adaptHeightSliceChart A p).symm v).1 = (A.ambient p).symm (a, v) := by
  classical
  change v ∈ {v : Slice d | (a, v) ∈ (A.ambient p).target} at hv
  let e := A.ambient p
  change ((if h : (a, v) ∈ e.target then
    (⟨e.symm (a, v), by
      have h' := A.height_eq p (e.symm (a, v)) (e.map_target h)
      rw [e.right_inv h] at h'
      exact h'.symm⟩ : {x : M // f x = a}) else p)).1 = _
  rw [dite_eq_left (show (a, v) ∈ e.target from hv)]

/-- The atlas on the level itself obtained by fixing the height
coordinate in each ambient chart. -/
@[instance_reducible] def RegularLevelAtlas.chartedSpace (A : RegularLevelAtlas (I := I) f a d) :
    ChartedSpace (Slice d) {x : M // f x = a} where
  atlas := range (adaptHeightSliceChart A)
  chartAt := adaptHeightSliceChart A
  mem_chart_source p := A.mem_source p
  chart_mem_atlas p := mem_range_self p

set_option maxHeartbeats 2900000 in
/-- The sliced atlas is a smooth manifold structure on the regular
level. -/
theorem RegularLevelAtlas.isManifold (A : RegularLevelAtlas (I := I) f a d) :
    letI := A.chartedSpace
    IsManifold (Model (Fin d)) ∞ {x : M // f x = a} := by
  let := A.chartedSpace
  apply isManifold_of_contDiffOn
  intro c₁ c₂ h₁ h₂
  obtain ⟨p, rfl⟩ := h₁
  obtain ⟨q, rfl⟩ := h₂
  let c := adaptHeightSliceChart A p
  let c' := adaptHeightSliceChart A q
  let e := A.ambient p
  let e' := A.ambient q
  let B := (c.symm.trans c').source
  let J (v : Slice d) := (a, v)
  have hJ : ContMDiff (Model (Fin d)) (HeightModel d) ∞ J :=
    contMDiff_const.prodMk_space contMDiff_id
  have hT (z : Slice d) (hz : z ∈ B) : J z ∈ e.target := hz.1
  have hS (z : Slice d) (hz : z ∈ B) : e.symm (J z) ∈ e'.source := by
    have h : (c.symm z).1 ∈ e'.source := hz.2
    rwa [adaptHeightSliceChart_symm_coe A p hz.1] at h
  have hSmooth : ContMDiffOn (Model (Fin d)) 𝓘(ℝ, ℝ × Slice d) ∞ (e' ∘ e.symm ∘ J) B :=
    (A.smooth q).comp ((A.inverse_smooth p).comp hJ.contMDiffOn hT) hS
  have hSnd : ContDiffOn ℝ ∞ (fun z => (e' (e.symm (J z))).2) B :=
    contMDiffOn_iff_contDiffOn.mp (contDiff_snd.contMDiff.comp_contMDiffOn hSmooth)
  have hTrans : ContDiffOn ℝ ∞ (c.symm.trans c') B := by
    refine hSnd.congr fun z hz => ?_
    change (e' (c.symm z).1).2 = (e' (e.symm (J z))).2
    rw [adaptHeightSliceChart_symm_coe A p hz.1]
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, preimage_id,
    range_id, inter_univ] using hTrans

set_option maxHeartbeats 3200000 in
omit [DecidableEq I] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] in
/-- A height-adapted oriented ambient atlas gives an oriented
atlas on the regular slice. -/
theorem RegularLevelAtlas.positiveJacobianAtlas_of_ambient
    (A : RegularLevelAtlas (I := I) f a d)
    (hOrient : ∀ p q z, z ∈ ((A.ambient p).symm.trans (A.ambient q)).source →
      0 < (fderiv ℝ ((A.ambient q) ∘ (A.ambient p).symm) z).toLinearMap.det) :
    letI := A.chartedSpace
    PositiveJacobianAtlas (Model (Fin d)) {x : M // f x = a} := by
  let := A.chartedSpace
  apply positiveJacobianAtlas_self_iff.mpr
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ y hy
  let c := adaptHeightSliceChart A p
  let c' := adaptHeightSliceChart A q
  let e := A.ambient p
  let e' := A.ambient q
  let G := e' ∘ e.symm
  let W := (e.symm.trans e').source
  have hW : IsOpen W := (e.symm.trans e').open_source
  have hyW : (a, y) ∈ W := by
    change (a, y) ∈ e.target ∧ e.symm (a, y) ∈ e'.source
    refine ⟨hy.1, ?_⟩
    have h : (c.symm y).1 ∈ e'.source := hy.2
    rwa [adaptHeightSliceChart_symm_coe A p hy.1] at h
  have hG : DifferentiableAt ℝ G (a, y) := by
    have hSm : ContMDiffOn (HeightModel d) (HeightModel d) ∞ G W :=
      (A.smooth q).comp ((A.inverse_smooth p).mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
    exact (hSm.contDiffOn.contDiffAt (hW.mem_nhds hyW)).differentiableAt (by simp)
  have hHeight : (fun z : ℝ × Slice d => (G z).1) =ᶠ[𝓝 (a, y)] Prod.fst := by
    filter_upwards [hW.eventually_mem hyW] with z hz
    have hz' : z ∈ e.target ∧ e.symm z ∈ e'.source := hz
    calc
      (e' (e.symm z)).1 = f (e.symm z) := A.height_eq q _ hz'.2
      _ = (e (e.symm z)).1 := (A.height_eq p _ (e.map_target hz'.1)).symm
      _ = z.1 := congrArg Prod.fst (e.right_inv hz'.1)
  have hGerm : c' ∘ c.symm =ᶠ[𝓝 y] (fun z => (G (a, z)).2) := by
    filter_upwards [(c.symm.trans c').open_source.eventually_mem hy] with z hz
    change (e' (c.symm z).1).2 = (e' (e.symm (a, z))).2
    rw [adaptHeightSliceChart_symm_coe A p hz.1]
  change 0 < (fderiv ℝ (c' ∘ c.symm) y).toLinearMap.det
  rw [hGerm.fderiv_eq, ← det_fderiv_eq_det_fderiv_height_slice G a y hG hHeight]
  exact hOrient p q (a, y) hyW

set_option maxHeartbeats 2700000 in
/-- The inclusion of the sliced level manifold into its ambient
manifold is smooth. -/
theorem RegularLevelAtlas.contMDiff_subtype_val (A : RegularLevelAtlas (I := I) f a d) :
    letI := A.chartedSpace
    ContMDiff (Model (Fin d)) (Model I) ∞ (Subtype.val : {x // f x = a} → M) := by
  let := A.chartedSpace
  let := A.isManifold
  intro p
  let c := adaptHeightSliceChart A p
  let e := A.ambient p
  let J (v : Slice d) := (a, v)
  have hp : p ∈ c.source := A.mem_source p
  have hz : J (c p) ∈ e.target := c.map_source hp
  have hc : ContMDiffAt (Model (Fin d)) (Model (Fin d)) ∞ c p :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp)
  have hJ : ContMDiff (Model (Fin d)) (HeightModel d) ∞ J :=
    contMDiff_const.prodMk_space contMDiff_id
  have hInv : ContMDiffAt (HeightModel d) (Model I) ∞ e.symm (J (c p)) :=
    (A.inverse_smooth p).contMDiffAt (e.open_target.mem_nhds hz)
  apply (hInv.comp p (hJ.contMDiffAt.comp p hc)).congr_of_eventuallyEq
  filter_upwards [c.open_source.eventually_mem hp] with y hy
  change y.1 = e.symm (J (c y))
  have h := adaptHeightSliceChart_symm_coe A p (c.map_source hy)
  change (c.symm (c y)).1 = _ at h
  rw [c.left_inv hy] at h
  exact h

set_option maxHeartbeats 2900000 in
/-- A map into a regular level is smooth exactly when its composition
with the level inclusion is smooth. -/
theorem RegularLevelAtlas.contMDiff_into_iff (A : RegularLevelAtlas (I := I) f a d)
    {F H P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace P] [ChartedSpace H P] (J : ModelWithCorners ℝ F H) :
    letI := A.chartedSpace
    ∀ g : P → {x // f x = a},
      ContMDiff J (Model (Fin d)) ∞ g ↔ ContMDiff J (Model I) ∞ (Subtype.val ∘ g) := by
  let := A.chartedSpace
  let := A.isManifold
  intro g
  refine ⟨fun h => A.contMDiff_subtype_val.comp h, ?_⟩
  intro hg x
  let p := g x
  let c := adaptHeightSliceChart A p
  let e := A.ambient p
  have hp : p ∈ c.source := A.mem_source p
  have hpe : p.1 ∈ e.source := hp
  have hgc : ContinuousAt g x :=
    ((Topology.IsInducing.subtypeVal (t := {x : M | f x = a})).continuousAt_iff (f := g)).mpr (hg x).continuousAt
  have he := (A.smooth p).contMDiffAt (e.open_source.mem_nhds hpe)
  have hCg : ContMDiffAt J (Model (Fin d)) ∞ (c ∘ g) x :=
    (contDiff_snd (E := ℝ) (F := Slice d)).contMDiff.contMDiffAt.comp x (he.comp x (hg x))
  have hInv : ContMDiffAt (Model (Fin d)) (Model (Fin d)) ∞ c.symm (c p) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hp))
  exact (hInv.comp x hCg).congr_of_eventuallyEq <|
    (hgc.eventually (c.open_source.eventually_mem hp)).mono fun y hy => (c.left_inv hy).symm

set_option maxHeartbeats 2800000 in
/-- An ambient diffeomorphism carrying one regular level onto another
restricts to a diffeomorphism in their sliced smooth atlases. -/
def RegularLevelAtlas.restrictDiffeomorph {b : ℝ}
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (D : M ≃ₘ^∞⟮Model I, Model I⟯ M) (h : ∀ x, f x = a ↔ f (D x) = b) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    {x // f x = a} ≃ₘ^∞⟮Model (Fin d), Model (Fin d)⟯ {x // f x = b} := by
  letI := A.chartedSpace
  letI := B.chartedSpace
  let g (p : {x // f x = a}) : {x // f x = b} := ⟨D p.1, (h p.1).mp p.2⟩
  let k (q : {x // f x = b}) : {x // f x = a} :=
    ⟨D.symm q.1, (h _).mpr ((congrArg f (D.right_inv q.1)).trans q.2)⟩
  exact {
    toFun := g
    invFun := k
    left_inv := fun p => Subtype.ext (D.left_inv p.1)
    right_inv := fun q => Subtype.ext (D.right_inv q.1)
    contMDiff_toFun := (B.contMDiff_into_iff (Model (Fin d)) g).mpr (D.contMDiff.comp A.contMDiff_subtype_val)
    contMDiff_invFun := (A.contMDiff_into_iff (Model (Fin d)) k).mpr (D.symm.contMDiff.comp B.contMDiff_subtype_val) }

end

end Uniruledness.AbelianCover
