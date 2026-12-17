import Uniruledness.AbelianCover.FundamentalGroupCircleRepresentative
import Uniruledness.AbelianCover.TransportedLoopNormalClosure

/-! The class of a circle map remains unchanged up to free homotopy
when one adds a reference path to a common basepoint. -/

namespace Uniruledness.AbelianCover

open Function Set Topology Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private theorem continuous_family_trans {Y : Type*} [TopologicalSpace Y]
    {a b c : Y → X} (p : ∀ y, Path (a y) (b y)) (q : ∀ y, Path (b y) (c y))
    (hp : Continuous (fun z : Y × I => p z.1 z.2)) (hq : Continuous (fun z : Y × I => q z.1 z.2)) :
    Continuous (fun z : Y × I => (p z.1).trans (q z.1) z.2) := by
  let u (z : Y × I) := z.2.val
  let left (z : Y × I) := p z.1 (projIcc 0 1 zero_le_one (2 * u z))
  let right (z : Y × I) := q z.1 (projIcc 0 1 zero_le_one (2 * u z - 1))
  have hu : Continuous u := continuous_subtype_val.comp continuous_snd
  have hL : Continuous left := hp.comp (continuous_fst.prodMk
    ((continuous_projIcc (h := zero_le_one)).comp (continuous_const.mul hu)))
  have hR : Continuous right := hq.comp (continuous_fst.prodMk
    ((continuous_projIcc (h := zero_le_one)).comp ((continuous_const.mul hu).sub continuous_const)))
  have hJoin (z : Y × I) (hz : u z = 1 / 2) : left z = right z := by
    change p z.1 (projIcc 0 1 zero_le_one (2 * u z)) = q z.1 (projIcc 0 1 zero_le_one (2 * u z - 1))
    rw [hz, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self,
      show projIcc 0 1 zero_le_one 1 = (1 : I) from projIcc_val zero_le_one 1,
      show projIcc 0 1 zero_le_one 0 = (0 : I) from projIcc_val zero_le_one 0]
    exact (p z.1).target.trans (q z.1).source.symm
  have hCont := continuous_if_le hu continuous_const hL.continuousOn hR.continuousOn hJoin
  convert hCont using 1
  funext z
  rw [Path.trans_apply]
  split
  · rename_i hz
    exact congrArg (p z.1) (projIcc_val zero_le_one ⟨_, by constructor <;> linarith [z.2.property.1]⟩).symm
  · rename_i hz
    exact congrArg (q z.1) (projIcc_val zero_le_one ⟨_, by constructor <;> linarith [z.2.property.2]⟩).symm

private def tailClock (t s : I) : I :=
  ⟨t.val + (1 - t.val) * s.val, by
    constructor
    · exact add_nonneg t.property.1 (mul_nonneg (sub_nonneg.mpr t.property.2) s.property.1)
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) s.property.2]⟩

private theorem continuous_tailClock : Continuous (fun z : I × I => tailClock z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))

private def pathTail {a b : X} (r : Path a b) (t : I) : Path (r t) b where
  toFun s := r (tailClock t s)
  continuous_toFun := r.continuous.comp (continuous_tailClock.comp (continuous_const.prodMk continuous_id))
  source' := congrArg r (Subtype.ext (by simp [tailClock]))
  target' := (congrArg r (Subtype.ext (by simp [tailClock]))).trans r.target

private abbrev Q := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

private theorem fundamentalCircleLoop_surjective : Surjective fundamentalCircleLoop :=
  Q.surjective.comp unitIntervalCircle_surjective

/-- A reference path can be added to the trace of a circle map
without changing its free homotopy class. -/
theorem exists_circle_map_homotopic_with_transported_trace
    (f : C(Circle, X)) {a : X} (r : Path a (f 1)) :
    ∃ g : C(Circle, X), g.Homotopic f ∧
      ∀ t, g (fundamentalCircleLoop t) = ((r.trans (fundamentalCircleLoop.map f.continuous)).trans r.symm) t := by
  let p := fundamentalCircleLoop.map f.continuous
  let A (t : I) := pathTail r t
  let W (t : I) := ((A t).trans p).trans (A t).symm
  have hA : Continuous (fun z : I × I => A z.1 z.2) := r.continuous.comp continuous_tailClock
  have hAr : Continuous (fun z : I × I => (A z.1).symm z.2) :=
    hA.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  have hW : Continuous (fun z : I × I => W z.1 z.2) :=
    continuous_family_trans (fun t => (A t).trans p) (fun t => (A t).symm)
      (continuous_family_trans A (fun _ : I => p) hA (p.continuous.comp continuous_snd)) hAr
  obtain ⟨K, hK⟩ := exists_circle_family_of_periodic_interval ⟨_, hW⟩
    (fun t => (W t).source.trans (W t).target.symm)
  let F := K.comp ⟨fun z : I × Circle => (z.1, Q.symm z.2),
    continuous_fst.prodMk (Q.symm.continuous.comp continuous_snd)⟩
  let g := F.comp ⟨fun z : Circle => ((0 : I), z), continuous_const.prodMk continuous_id⟩
  let g' := F.comp ⟨fun z : Circle => ((1 : I), z), continuous_const.prodMk continuous_id⟩
  have hEval (s t : I) : F (s, fundamentalCircleLoop t) = W s t := by
    change K (s, Q.symm (Q (unitIntervalCircle t))) = _
    rw [Q.symm_apply_apply]
    exact hK s t
  have hA₀ : (A 0).cast r.source.symm rfl = r := by
    ext t
    change r (tailClock 0 t) = r t
    exact congrArg r (Subtype.ext (by simp [tailClock]))
  have hA₁ : (A 1).cast r.target.symm rfl = Path.refl (f 1) := by
    ext t
    change r (tailClock 1 t) = f 1
    exact (congrArg r (Subtype.ext (by simp [tailClock]))).trans r.target
  have hAr₀ : ((A 0).symm).cast rfl r.source.symm = r.symm := by
    ext t
    exact DFunLike.congr_fun hA₀ (unitInterval.symm t)
  have hAr₁ : ((A 1).symm).cast rfl r.target.symm = Path.refl (f 1) := by
    ext t
    exact DFunLike.congr_fun hA₁ (unitInterval.symm t)
  have hW₀ : (W 0).cast r.source.symm r.source.symm = (r.trans p).trans r.symm := by
    rw [show W 0 = ((A 0).trans p).trans (A 0).symm from rfl, Path.cast_trans _ _ _ rfl,
      Path.cast_trans _ _ _ rfl, hA₀, Path.cast_rfl_rfl, hAr₀]
  have hW₁ : (W 1).cast r.target.symm r.target.symm =
      ((Path.refl (f 1)).trans p).trans (Path.refl (f 1)) := by
    rw [show W 1 = ((A 1).trans p).trans (A 1).symm from rfl, Path.cast_trans _ _ _ rfl,
      Path.cast_trans _ _ _ rfl, hA₁, Path.cast_rfl_rfl, hAr₁]
  have hBase : g' 1 = f 1 := by
    calc
      g' 1 = F (1, fundamentalCircleLoop 0) := congrArg g' fundamentalCircleLoop.source.symm
      _ = W 1 0 := hEval 1 0
      _ = f 1 := (W 1).source.trans r.target
  have hTrace : (fundamentalCircleLoop.map g'.continuous).cast hBase.symm hBase.symm =
      (W 1).cast r.target.symm r.target.symm := by
    ext t
    exact hEval 1 t
  have hHom : g'.Homotopic f := by
    apply circle_homotopic_of_based_loop_homotopic hBase
    have h := (Path.Homotopic.trans_refl ((Path.refl (f 1)).trans p)).trans (Path.Homotopic.refl_trans p)
    rw [← hW₁, ← hTrace] at h
    have hEq : (mk (fundamentalCircleLoop.map g'.continuous)).cast hBase.symm hBase.symm = mk p := by
      rw [← mk_cast, Path.Homotopic.Quotient.eq]
      exact h
    apply Path.Homotopic.Quotient.eq.mp
    rw [mk_cast, ← hEq, Path.Homotopic.Quotient.cast_cast]
    simp
  have hGG' : g.Homotopic g' := ⟨{
    toFun := F, continuous_toFun := F.continuous, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
  refine ⟨g, hGG'.trans hHom, fun t => (hEval 0 t).trans ?_⟩
  exact DFunLike.congr_fun hW₀ t

/-- Two parametrized circles with equal transported based classes
are freely homotopic, even when their marked points differ. -/
theorem circle_homotopic_of_equal_transported_classes
    {f g : C(Circle, X)} {a : X} (p : Path a (f 1)) (q : Path a (g 1))
    (h : transportedLoop p (fundamentalCircleLoop.map f.continuous) =
      transportedLoop q (fundamentalCircleLoop.map g.continuous)) :
    f.Homotopic g := by
  obtain ⟨f', hF, hTraceF⟩ := exists_circle_map_homotopic_with_transported_trace f p
  obtain ⟨g', hG, hTraceG⟩ := exists_circle_map_homotopic_with_transported_trace g q
  have hBF : f' 1 = a := by
    rw [← fundamentalCircleLoop.source, hTraceF]
    exact Path.source _
  have hBG : g' 1 = a := by
    rw [← fundamentalCircleLoop.source, hTraceG]
    exact Path.source _
  have hPF : (fundamentalCircleLoop.map f'.continuous).cast hBF.symm hBF.symm =
      (p.trans (fundamentalCircleLoop.map f.continuous)).trans p.symm := by
    ext s
    exact hTraceF s
  have hPG : (fundamentalCircleLoop.map g'.continuous).cast hBG.symm hBG.symm =
      (q.trans (fundamentalCircleLoop.map g.continuous)).trans q.symm := by
    ext s
    exact hTraceG s
  have he := congrArg FundamentalGroup.toPath h
  change mk ((p.trans (fundamentalCircleLoop.map f.continuous)).trans p.symm) =
    mk ((q.trans (fundamentalCircleLoop.map g.continuous)).trans q.symm) at he
  have hFG : f'.Homotopic g' := by
    apply circle_homotopic_of_based_loop_homotopic (hBF.trans hBG.symm)
    rw [← hPF, ← hPG, mk_cast, mk_cast] at he
    have hCast := congrArg (fun p : Path.Homotopic.Quotient a a => p.cast hBF hBF) he
    rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast] at hCast
    apply Path.Homotopic.Quotient.eq.mp
    rw [mk_cast]
    simpa using hCast
  exact hF.symm.trans (hFG.trans hG)

end

end Uniruledness.AbelianCover
