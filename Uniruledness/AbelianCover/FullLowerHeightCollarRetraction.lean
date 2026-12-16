import Uniruledness.AbelianCover.HeightProductCollarLevelSection
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! A product collar containing the entire lower sublevel
lets one recover a compact band by retracting the tail. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold unitInterval

noncomputable section

variable {E F X Y M P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace M] [TopologicalSpace P] [ChartedSpace X M] [ChartedSpace Y P]
  {J : ModelWithCorners ℝ E X} {K : ModelWithCorners ℝ F Y} {f : M → ℝ} {a : ℝ}

/-- The lower product collar covers the whole lower
sublevel, and its time interval contains each segment
from a lower time to the central section. -/
def HeightProductCollar.CoversLowerSublevel (C : HeightProductCollar J K (P := P) f a) : Prop :=
  (∀ x, f x ≤ a → x ∈ C.region) ∧
    ∀ t ∈ C.interval, t ≤ a → Icc t a ⊆ C.interval

/-- The central slice of a height collar gives the
topology of the complete regular level. -/
def HeightProductCollar.centralLevelHomeomorph (C : HeightProductCollar J K (P := P) f a) :
    P ≃ₜ {x : M // f x = a} := by
  let p₀ (z : P) := C.identify (z, ⟨a, C.level_mem⟩)
  let q₀ (y : {x : M // f x = a}) : C.region := ⟨y.val, C.covers_level _ y.property⟩
  have hq : Continuous q₀ := continuous_subtype_val.subtype_mk _
  have hTime (y : {x : M // f x = a}) : (C.identify.symm (q₀ y)).2.val = a :=
    (C.height_eq _).symm.trans
      ((congrArg (fun v : C.region => f v.val) (C.identify.apply_symm_apply (q₀ y))).trans y.property)
  refine {
    toFun := fun z => ⟨(p₀ z).val, C.height_eq _⟩
    invFun := fun y => (C.identify.symm (q₀ y)).1
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (continuous_subtype_val.comp
      (C.identify.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _
    continuous_invFun := continuous_fst.comp (C.identify.symm.continuous.comp hq) }
  · intro z
    exact congrArg Prod.fst (C.identify.symm_apply_apply (z, ⟨a, C.level_mem⟩))
  · intro y
    apply Subtype.ext
    change (C.identify ((C.identify.symm (q₀ y)).1, ⟨a, C.level_mem⟩)).val = y.val
    have he : ((C.identify.symm (q₀ y)).1, (⟨a, C.level_mem⟩ : C.interval)) = C.identify.symm (q₀ y) :=
      Prod.ext rfl (Subtype.ext (hTime y).symm)
    rw [he, C.identify.apply_symm_apply]

set_option maxHeartbeats 8500000 in
/-- Collapse the lower cylindrical tail while fixing the
compact band. This identifies every closed upper sublevel
with the corresponding band up to homotopy. -/
theorem HeightProductCollar.exists_retract_to_band
    (C : HeightProductCollar J K (P := P) f a) (hC : C.CoversLowerSublevel)
    (hf : Continuous f) {b : ℝ} (hab : a ≤ b) :
    ∃ H : ContinuousMap.HomotopyEquiv (f ⁻¹' Iic b : Set M) (f ⁻¹' Icc a b : Set M),
      ∀ x, (H.invFun x).val = x.val := by
  classical
  let U : Set M := f ⁻¹' Iic b
  let B : Set M := f ⁻¹' Icc a b
  let F (z : I × U) := z.2.val
  have hF : Continuous F := continuous_subtype_val.comp continuous_snd
  let A := (f ∘ F) ⁻¹' Iic a
  let T := (f ∘ F) ⁻¹' Ici a
  have hA : IsClosed A := isClosed_Iic.preimage (hf.comp hF)
  have hT : IsClosed T := isClosed_Ici.preimage (hf.comp hF)
  have hCover : A ∪ T = univ := eq_univ_of_forall fun z => le_total (f (F z)) a
  let y (z : A) : C.region := ⟨F z.val, hC.1 _ z.property⟩
  let q (z : A) := C.identify.symm (y z)
  have hy : Continuous y := (hF.comp continuous_subtype_val).subtype_mk _
  have hq : Continuous q := C.identify.symm.continuous.comp hy
  have hBack (z : A) : C.identify (q z) = y z := C.identify.apply_symm_apply (y z)
  have hOld (z : A) : (q z).2.val = f (F z.val) :=
    (C.height_eq (q z)).symm.trans (congrArg (fun x : C.region => f x.val) (hBack z))
  let t (z : A) : ℝ := (1 - z.val.1.val) * (q z).2.val + z.val.1.val * a
  have htC : Continuous t :=
    ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val)).mul
      (continuous_subtype_val.comp (continuous_snd.comp hq))).add
    (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).mul continuous_const)
  have ht (z : A) : t z ∈ Icc ((q z).2.val) a := by
    have h₀ : (q z).2.val ≤ a := hOld z ▸ z.property
    have hc₁ := mul_nonneg z.val.1.property.1 (sub_nonneg.mpr h₀)
    have hc₂ := mul_nonneg (sub_nonneg.mpr z.val.1.property.2) (sub_nonneg.mpr h₀)
    dsimp [t]
    constructor <;> nlinarith
  have hInt (z : A) : t z ∈ C.interval :=
    hC.2 _ (q z).2.property (hOld z ▸ z.property) (ht z)
  let moved (z : A) := (C.identify ((q z).1, ⟨t z, hInt z⟩)).val
  have hMoved : Continuous moved := continuous_subtype_val.comp
    (C.identify.continuous.comp ((continuous_fst.comp hq).prodMk (htC.subtype_mk _)))
  have hMovedHeight (z : A) : f (moved z) = t z := C.height_eq _
  have hMovedFixed (z : A) (hz : a ≤ f (F z.val)) : moved z = F z.val := by
    have he : (q z).2.val = a := (hOld z).trans (le_antisymm z.property hz)
    have ht' : t z = a := by simp only [t, he]; ring
    have hPair : ((q z).1, (⟨t z, hInt z⟩ : C.interval)) = q z :=
      Prod.ext rfl (Subtype.ext (ht'.trans he.symm))
    exact congrArg (fun x : P × C.interval => (C.identify x).val) hPair |>.trans
      (congrArg Subtype.val (hBack z))
  let G (z : I × U) := if he : z ∈ A then moved ⟨z, he⟩ else F z
  have hOn (z : I × U) (hz : z ∈ A) : G z = moved ⟨z, hz⟩ := dite_eq_left hz
  have hOff (z : I × U) (hz : z ∉ A) : G z = F z := dite_eq_right hz
  have hFixed (z : I × U) (hz : z ∈ T) : G z = F z := by
    by_cases h : z ∈ A
    · exact (hOn z h).trans (hMovedFixed ⟨z, h⟩ hz)
    · exact hOff z h
  have hG : Continuous G := by
    have hGA : ContinuousOn G A := continuousOn_iff_continuous_domRestrict.mpr
      (hMoved.congr fun z => (hOn z.val z.property).symm)
    have hGT : ContinuousOn G T := hF.continuousOn.congr hFixed
    exact continuousOn_univ.mp (hCover ▸ hGA.union_of_isClosed hGT hA hT)
  have hGU (z : I × U) : G z ∈ U := by
    by_cases hz : z ∈ A
    · change f (G z) ≤ b
      rw [hOn z hz, hMovedHeight]
      exact (ht ⟨z, hz⟩).2.trans hab
    · rw [hOff z hz]
      exact z.2.property
  have hStart (z : U) : G (0, z) = z.val := by
    by_cases hz : (0, z) ∈ A
    · rw [hOn (0, z) hz]
      let v : A := ⟨(0, z), hz⟩
      have hTime : t v = (q v).2.val := by
        change (1 - 0) * (q v).2.val + 0 * a = _
        ring
      have hh : ((q v).1, (⟨t v, hInt v⟩ : C.interval)) = q v := Prod.ext rfl (Subtype.ext hTime)
      exact (congrArg (fun w : P × C.interval => (C.identify w).val) hh).trans
        (congrArg Subtype.val (hBack v))
    · exact hOff (0, z) hz
  have hEnd (z : U) : G (1, z) ∈ B := by
    refine ⟨?_, hGU (1, z)⟩
    by_cases hz : (1, z) ∈ A
    · rw [hOn (1, z) hz, hMovedHeight]
      change a ≤ (1 - 1) * (q ⟨(1, z), hz⟩).2.val + 1 * a
      linarith
    · rw [hOff (1, z) hz]
      exact le_of_not_ge hz
  let s : C(U, B) := ⟨fun z => ⟨G (1, z), hEnd z⟩,
    (hG.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let j : C(B, U) := ⟨fun z => ⟨z.val, z.property.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hFix : s.comp j = ContinuousMap.id B := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (hFixed (1, j z) z.property.1)
  let HH : (ContinuousMap.id U).Homotopy (j.comp s) :=
    ⟨⟨fun z => ⟨G z, hGU z⟩, hG.subtype_mk _⟩, fun z => Subtype.ext (hStart z),
      fun _ => Subtype.ext rfl⟩
  exact ⟨⟨s, j, ⟨HH.symm⟩, hFix.symm ▸ ContinuousMap.Homotopic.refl _⟩, fun _ => rfl⟩

/-- A full lower collar on a simply connected central
manifold has a simply connected entire lower sublevel. -/
theorem HeightProductCollar.simplyConnected_lower_sublevel [SimplyConnectedSpace P]
    (C : HeightProductCollar J K (P := P) f a) (hC : C.CoversLowerSublevel) (hf : Continuous f) :
    SimplyConnectedSpace (f ⁻¹' Iic a : Set M) := by
  obtain ⟨H, _⟩ := C.exists_retract_to_band hC hf (le_rfl : a ≤ a)
  have he : (f ⁻¹' Icc a a : Set M) = {x | f x = a} := by
    ext x
    change (a ≤ f x ∧ f x ≤ a) ↔ f x = a
    exact ⟨fun h => h.2.antisymm h.1, fun h => h.symm ▸ ⟨le_rfl, le_rfl⟩⟩
  let D := (Homeomorph.setCongr he).trans C.centralLevelHomeomorph.symm
  exact (H.trans D.toHomotopyEquiv).simplyConnectedSpace

end

end Uniruledness.AbelianCover
