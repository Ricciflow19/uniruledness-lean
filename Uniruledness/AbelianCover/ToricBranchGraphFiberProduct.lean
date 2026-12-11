import Uniruledness.AbelianCover.ComplexPunctureMotion
import Uniruledness.AbelianCover.FiberPathTransport
import Uniruledness.AbelianCover.ToricBranchAffineGraphProjection

/-!
# Product charts on the regular part of the affine branch complement
-/

namespace Uniruledness.AbelianCover

open Set

noncomputable section

private abbrev B := Fin 2 → ℂ

/-- The affine complement in its graph coordinates. -/
abbrev ToricBranchGraphComplement :=
  {q : B × ℂ // ∀ i, q.2 ≠ toricBranchGraphHeight q.1 i}

/-- Base coordinates over which the four punctures are distinct. -/
abbrev ToricBranchGraphRegularBase :=
  {v : B // Function.Injective (toricBranchGraphHeight v)}

/-- The regular part of the graph complement. -/
abbrev ToricBranchGraphRegularComplement :=
  {q : ToricBranchGraphRegularBase × ℂ // ∀ i, q.2 ≠ toricBranchGraphHeight q.1.val i}

/-- The punctured affine line over a fixed point of the base. -/
abbrev ToricBranchGraphFiber (v : B) :=
  {w : ℂ // ∀ i, w ≠ toricBranchGraphHeight v i}

def toricBranchGraphRegularProjection : C(ToricBranchGraphRegularComplement, ToricBranchGraphRegularBase) :=
  ⟨fun q => q.val.1, continuous_fst.comp continuous_subtype_val⟩

def toricBranchGraphRegularInclusion : C(ToricBranchGraphRegularComplement, ToricBranchGraphComplement) :=
  ⟨fun q => ⟨(q.val.1.val, q.val.2), q.property⟩,
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _⟩

def toricBranchGraphRegularSection : C(ToricBranchGraphRegularBase, ToricBranchGraphRegularComplement) :=
  ⟨fun v => ⟨(v, (toricBranchGraphSection v.val).val.2), (toricBranchGraphSection v.val).property⟩,
    (continuous_id.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (toricBranchGraphSection.continuous.comp continuous_subtype_val)))).subtype_mk _⟩

theorem toricBranchGraphRegularSection_rightInverse :
    Function.RightInverse toricBranchGraphRegularSection toricBranchGraphRegularProjection := fun _ => rfl

def toricBranchGraphRegularFiberInclusion (v : ToricBranchGraphRegularBase) :
    C(ToricBranchGraphFiber v.val, ToricBranchGraphRegularComplement) :=
  ⟨fun w => ⟨(v, w.val), w.property⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

private def graphProductChartReassociate (U : Set ToricBranchGraphRegularBase) :
    {q : U × ℂ // ∀ i, q.2 ≠ toricBranchGraphHeight q.1.val.val i} ≃ₜ
      {q : ToricBranchGraphRegularComplement // toricBranchGraphRegularProjection q ∈ U} where
  toFun q := ⟨⟨(q.val.1.val, q.val.2), q.property⟩, q.val.1.property⟩
  invFun q := ⟨(⟨q.val.val.1, q.property⟩, q.val.val.2), q.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

set_option maxHeartbeats 15000000 in
/-- Moving the four distinct punctures gives product charts for the actual regular complement. -/
theorem toricBranchGraphRegularProjection_hasFiberProductCharts :
    HasFiberProductCharts toricBranchGraphRegularProjection ℂ := by
  let z (v : ToricBranchGraphRegularBase) := toricBranchGraphHeight v.val
  have hZ : Continuous z := toricBranchGraphHeight_continuous.comp continuous_subtype_val
  intro v
  obtain ⟨U, hOpen, hv, e, he⟩ := movingPunctureComplement_has_local_product z hZ v v.property
  let f := graphProductChartReassociate U
  refine ⟨U, (range (z v))ᶜ, hOpen, hv, e.trans f, fun q => ?_⟩
  exact congrArg Subtype.val (he q)

set_option maxHeartbeats 12000000 in
/-- Every regular fiber is path connected. -/
theorem toricBranchGraphRegularProjection_fiber_isPathConnected (v : ToricBranchGraphRegularBase) :
    IsPathConnected (toricBranchGraphRegularProjection ⁻¹' {v}) := by
  let K := range (toricBranchGraphHeight v.val)
  have hK : K.Finite := finite_range _
  have hDim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hConn : IsPathConnected Kᶜ := hK.countable.isPathConnected_compl_of_one_lt_rank hDim
  let f := toricBranchGraphRegularFiberInclusion v
  have hS : {w : ℂ | ∀ i, w ≠ toricBranchGraphHeight v.val i} = Kᶜ := by
    ext w
    simp [K, eq_comm]
  have hRange : toricBranchGraphRegularProjection ⁻¹' {v} = range f := by
    ext q
    constructor
    · intro hq
      have hEq : q.val.1 = v := hq
      refine ⟨⟨q.val.2, fun i => hEq ▸ q.property i⟩, ?_⟩
      exact Subtype.ext (Prod.ext hEq.symm rfl)
    · rintro ⟨w, rfl⟩
      rfl
  letI : PathConnectedSpace (ToricBranchGraphFiber v.val) :=
    isPathConnected_iff_pathConnectedSpace.mp (hS.symm ▸ hConn)
  rw [hRange]
  exact isPathConnected_range f.continuous

end

end Uniruledness.AbelianCover
