import Uniruledness.AbelianCover.SmoothFlowTargetLevelTime
import Uniruledness.AbelianCover.RegularLevelLocalMaps

/-! A compact regular band is a smooth product along the
orbits of the specified gradient-like flow. -/

namespace Uniruledness.AbelianCover

open Bundle Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

set_option maxHeartbeats 5600000 in
/-- The product chart of a compact regular band follows the
specified flow. Its second coordinate is the actual height,
and its first coordinate records the intersection with a
reference level. -/
theorem exists_regularBand_orbitChart
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model I) x)
    (hW : ContMDiff (Model I) ((Model I).prod (Model I)) ∞ fun x => TotalSpace.mk' (I → ℝ) x (W x))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model I).prod R) (Model I) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model I) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model I) R f x (W x))
    {l u b : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model I) R f x (W x))
    (hb : b ∈ Ioo l u) [Nonempty {x : M // f x = b}]
    {d : ℕ} (A : RegularLevelAtlas (I := I) f b d) :
    let N := {x : M // f x = b}
    letI := A.chartedSpace
    ∃ (C : OpenPartialHomeomorph (N × ℝ) M) (τ : M × ℝ → ℝ),
      C.source = (univ : Set N) ×ˢ Ioo l u ∧ C.target = f ⁻¹' Ioo l u ∧
      ContMDiffOn ((Model (Fin d)).prod R) (Model I) ∞ C C.source ∧
      ContMDiffOn (Model I) ((Model (Fin d)).prod R) ∞ C.symm C.target ∧
      ContMDiffOn ((Model I).prod R) R ∞ τ ((f ⁻¹' Ioo l u) ×ˢ Ioo l u) ∧
      (∀ z, C z = Φ (z.1.val, τ (z.1.val, z.2))) ∧
      (∀ z ∈ C.source, f (C z) = z.2) ∧
      (∀ x ∈ C.target, (C.symm x).2 = f x) ∧
      ∀ x : N, C (x, b) = x.val := by
  classical
  dsimp only
  let U := f ⁻¹' Ioo l u
  let N := {x : M // f x = b}
  let V := (univ : Set N) ×ˢ Ioo l u
  let := A.chartedSpace
  let := A.isManifold
  have hU : IsOpen U := isOpen_Ioo.preimage hf.continuous
  obtain ⟨τ, hτ, hτHit⟩ := exists_smooth_flow_targetLevel_time f hf W hW Φ hΦ hZero hFlow
    hNonneg hK hPos
  let K (x : M) (a : ℝ) := Φ (x, τ (x, a))
  have hHit (x : M) (a : ℝ) (hx : x ∈ U) (ha : a ∈ Ioo l u) : f (K x a) = a :=
    (hτHit x a hx ha).1
  have hReturn (x : M) (a : ℝ) (hx : x ∈ U) (ha : a ∈ Ioo l u) :
      K (K x a) (f x) = x := by
    have hy : K x a ∈ U := by
      change f (K x a) ∈ Ioo l u
      rw [hHit x a hx ha]
      exact ha
    have he : Φ (x, τ (x, a) + τ (K x a, f x)) = K (K x a) (f x) := hAdd x _ _
    have hTime := (hτHit x (f x) hx hx).2
    have hOwn : τ (x, a) + τ (K x a, f x) = 0 :=
      (hTime _ ((congrArg f he).trans (hHit _ _ hy hx))).trans
        (hTime 0 (congrArg f (hZero x))).symm
    rw [← he, hOwn, hZero]
  let go (z : N × ℝ) := K z.1.val z.2
  let base (y : M) : N :=
    if hy : y ∈ U then ⟨K y b, hHit y b hy hb⟩ else Classical.choice inferInstance
  let back (y : M) : N × ℝ := (base y, f y)
  have hBase (y : M) (hy : y ∈ U) : (base y).val = K y b := by
    simp only [base, hy, dite_true]
  have hRef (x : N) : x.val ∈ U := by
    change f x.val ∈ Ioo l u
    rw [x.property]
    exact hb
  have hGo (z : N × ℝ) (hz : z ∈ V) : f (go z) = z.2 :=
    hHit _ _ (hRef z.1) hz.2
  have hMap : MapsTo go V U := by
    intro z hz
    change f (go z) ∈ Ioo l u
    rw [hGo z hz]
    exact hz.2
  have hMapBack : MapsTo back U V := fun y hy => ⟨mem_univ _, hy⟩
  have hGoBack (z : N × ℝ) (hz : z ∈ V) : back (go z) = z := by
    apply Prod.ext
    · apply Subtype.ext
      change (base (go z)).val = z.1.val
      rw [hBase _ (hMap hz)]
      exact (congrArg (K (go z)) z.1.property.symm).trans
        (hReturn _ _ (hRef z.1) hz.2)
    · exact hGo z hz
  have hBackGo (y : M) (hy : y ∈ U) : go (back y) = y := by
    change K (base y).val (f y) = y
    rw [hBase y hy]
    exact hReturn y b hy hb
  have hPair : ContMDiff ((Model (Fin d)).prod R) ((Model I).prod R) ∞
      (fun z : N × ℝ => (z.1.val, z.2)) :=
    (A.contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  have hDomain (z : N × ℝ) (hz : z ∈ V) : (z.1.val, z.2) ∈ U ×ˢ Ioo l u := by
    exact ⟨hRef z.1, hz.2⟩
  have hGoTime : ContMDiffOn ((Model (Fin d)).prod R) R ∞
      (fun z : N × ℝ => τ (z.1.val, z.2)) V :=
    hτ.comp hPair.contMDiffOn hDomain
  have hGoSm : ContMDiffOn ((Model (Fin d)).prod R) (Model I) ∞ go V :=
    hΦ.comp_contMDiffOn ((A.contMDiff_subtype_val.comp contMDiff_fst).contMDiffOn.prodMk hGoTime)
  have hBackTime : ContMDiffOn (Model I) R ∞ (fun y => τ (y, b)) U :=
    hτ.comp (contMDiffOn_id.prodMk contMDiffOn_const) (fun y hy => ⟨hy, hb⟩)
  have hBackN : ContMDiffOn (Model I) (Model (Fin d)) ∞ base U := by
    apply (A.contMDiffOn_into_iff (Model I) base hU).mpr
    exact (hΦ.comp_contMDiffOn (contMDiffOn_id.prodMk hBackTime)).congr hBase
  have hBackSm : ContMDiffOn (Model I) ((Model (Fin d)).prod R) ∞ back U :=
    hBackN.prodMk hf.contMDiffOn
  let C : OpenPartialHomeomorph (N × ℝ) M :=
    { toFun := go
      invFun := back
      source := V
      target := U
      map_source' := hMap
      map_target' := hMapBack
      left_inv' := hGoBack
      right_inv' := hBackGo
      open_source := isOpen_univ.prod isOpen_Ioo
      open_target := hU
      continuousOn_toFun := hGoSm.continuousOn
      continuousOn_invFun := hBackSm.continuousOn }
  refine ⟨C, τ, rfl, rfl, hGoSm, hBackSm, hτ, fun _ => rfl, hGo, fun _ _ => rfl, ?_⟩
  intro x
  have hx : f x.val ∈ Ioo l u := x.property.symm ▸ hb
  have he := (hτHit x.val b hx hb).2 0 ((congrArg f (hZero x.val)).trans x.property)
  change Φ (x.val, τ (x.val, b)) = x.val
  rw [← he, hZero]

end

end Uniruledness.AbelianCover
