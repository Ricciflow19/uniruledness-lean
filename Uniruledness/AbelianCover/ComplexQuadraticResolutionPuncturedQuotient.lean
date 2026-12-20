import Uniruledness.AbelianCover.ComplexQuadraticResolutionCompactDisks
import Uniruledness.AbelianCover.ComplexSquareInvolutionQuotient
import Uniruledness.AbelianCover.InvolutionOrbitCoordinateChart

/-!
# The punctured complex sign quotient is the complement of the exceptional line of the quadratic resolution
-/

namespace Uniruledness.AbelianCover

open Set Function Filter Topology TopologicalSpace
open scoped Topology

noncomputable section

private abbrev W := ℂ × ℂ
private abbrev V := Fin 3 → ℂ
private abbrev E := ↥complexQuadraticResolution

/-- Simultaneous complex sign reversal on the ordinary four-dimensional normal space. -/
def complexQuadraticNeg (u : W) : W := (-u.1, -u.2)

theorem complexQuadraticNeg_involutive : Involutive complexQuadraticNeg := by
  intro u
  exact Prod.ext (neg_neg _) (neg_neg _)

theorem complexQuadraticNeg_continuous : Continuous complexQuadraticNeg :=
  continuous_fst.neg.prodMk continuous_snd.neg

/-- The punctured ordinary complex two-space. -/
def complexQuadraticPunctured : Opens W := ⟨{0}ᶜ, isOpen_compl_singleton⟩

private abbrev X := ↥complexQuadraticPunctured

private def firstPivotOpen : Opens W := ⟨{u | u.1 ≠ 0}, isOpen_compl_singleton.preimage continuous_fst⟩
private def secondPivotOpen : Opens W := ⟨{u | u.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩
private def secondFiberOpen : Opens W := secondPivotOpen

private theorem eitherNonzero (u : X) : u.val.1 ≠ 0 ∨ u.val.2 ≠ 0 := by
  by_contra! h
  exact u.property (Prod.ext h.1 h.2)

private def firstPivotRatio (u : firstPivotOpen) : secondFiberOpen :=
  ⟨(u.val.2 / u.val.1, u.val.1), u.property⟩

private def firstPivotRatioInverse (v : secondFiberOpen) : firstPivotOpen :=
  ⟨(v.val.2, v.val.1 * v.val.2), v.property⟩

/-- The coordinate substitution (x,y) to (y/x,x) is homeomorphic
where its chosen first pivot does not vanish. -/
def complexQuadraticFirstPivotRatioHomeomorph : firstPivotOpen ≃ₜ secondFiberOpen where
  toFun := firstPivotRatio
  invFun := firstPivotRatioInverse
  left_inv := fun u => Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ u.property))
  right_inv := fun v => Subtype.ext (Prod.ext (mul_div_cancel_right₀ _ v.property) rfl)
  continuous_toFun := by
    have h1 : Continuous (fun u : firstPivotOpen => u.val.1) := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun u : firstPivotOpen => u.val.2) := continuous_snd.comp continuous_subtype_val
    exact ((h2.div h1 fun u => u.property).prodMk h1).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous (fun u : secondFiberOpen => u.val.1) := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun u : secondFiberOpen => u.val.2) := continuous_snd.comp continuous_subtype_val
    exact (h2.prodMk (h1.mul h2)).subtype_mk _

private def secondToFirst : secondPivotOpen ≃ₜ firstPivotOpen where
  toFun := fun u => ⟨(u.val.2, u.val.1), u.property⟩
  invFun := fun u => ⟨(u.val.2, u.val.1), u.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((continuous_snd.comp continuous_subtype_val).prodMk
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _

private def firstSquareCoord (u : firstPivotOpen) : W := (u.val.2 / u.val.1, u.val.1 ^ 2)
private def secondSquareCoord (u : secondPivotOpen) : W := (u.val.1 / u.val.2, u.val.2 ^ 2)

private theorem firstSquareCoord_open : IsOpenMap firstSquareCoord := by
  have h₁ : IsOpenMap (fun u : firstPivotOpen => (complexQuadraticFirstPivotRatioHomeomorph u).val) :=
    secondFiberOpen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.comp complexQuadraticFirstPivotRatioHomeomorph.isOpenMap
  have h₂ : IsOpenMap (Prod.map (id : ℂ → ℂ) (fun z : ℂ => z ^ 2)) :=
    (Homeomorph.refl ℂ).isOpenMap.prodMap complexSquare_isOpenQuotientMap.isOpenMap
  exact h₂.comp h₁

set_option maxHeartbeats 2500000 in
private theorem secondSquareCoord_open : IsOpenMap secondSquareCoord := by
  have h : secondSquareCoord = firstSquareCoord ∘ secondToFirst := rfl
  rw [h]
  exact firstSquareCoord_open.comp secondToFirst.isOpenMap

private theorem resolutionMap_open (d : Fin 2) : IsOpenMap (complexQuadraticResolutionMap d) := by
  intro S hS
  exact (complexQuadraticResolutionChart d).symm.isOpen_image_of_subset_source hS
    (by rw [OpenPartialHomeomorph.symm_source, complexQuadraticResolutionChart_target]; exact subset_univ _)

private def firstInclude (u : firstPivotOpen) : X :=
  ⟨u.val, fun h => u.property (congrArg Prod.fst h)⟩

private def secondInclude (u : secondPivotOpen) : X :=
  ⟨u.val, fun h => u.property (congrArg Prod.snd h)⟩

private theorem firstInclude_continuous : Continuous firstInclude := continuous_subtype_val.subtype_mk _
private theorem secondInclude_continuous : Continuous secondInclude := continuous_subtype_val.subtype_mk _

private theorem pivot_resolution_overlap (u : W) (h1 : u.1 ≠ 0) (h2 : u.2 ≠ 0) :
    complexQuadraticResolutionMap 0 (u.2 / u.1, u.1 ^ 2) =
      complexQuadraticResolutionMap 1 (u.1 / u.2, u.2 ^ 2) := by
  have hz : u.2 / u.1 ≠ 0 := div_ne_zero h2 h1
  have h := complexQuadraticResolutionRaw_change 0 1 (by decide) (u.2 / u.1) (u.1 ^ 2) hz
  have hE : ((u.2 / u.1)⁻¹, u.1 ^ 2 * (u.2 / u.1) ^ 2) = (u.1 / u.2, u.2 ^ 2) := by
    apply Prod.ext
    · simp [div_eq_mul_inv, mul_comm]
    · change u.1 ^ 2 * (u.2 / u.1) ^ 2 = u.2 ^ 2
      field_simp
  rw [hE] at h
  exact Subtype.ext h.symm

/-- Lift a nonzero complex pair to the actual quadratic resolution, using
its projective direction and its square in the corresponding fiber. -/
def complexQuadraticResolutionLift (u : X) : E :=
  if u.val.1 = 0 then complexQuadraticResolutionMap 1 (u.val.1 / u.val.2, u.val.2 ^ 2)
  else complexQuadraticResolutionMap 0 (u.val.2 / u.val.1, u.val.1 ^ 2)

theorem complexQuadraticResolutionLift_first (u : X) (h : u.val.1 ≠ 0) :
    complexQuadraticResolutionLift u = complexQuadraticResolutionMap 0 (u.val.2 / u.val.1, u.val.1 ^ 2) := by
  simp [complexQuadraticResolutionLift, h]

theorem complexQuadraticResolutionLift_second (u : X) (h : u.val.2 ≠ 0) :
    complexQuadraticResolutionLift u = complexQuadraticResolutionMap 1 (u.val.1 / u.val.2, u.val.2 ^ 2) := by
  by_cases h1 : u.val.1 = 0
  · simp [complexQuadraticResolutionLift, h1]
  · rw [complexQuadraticResolutionLift_first u h1, pivot_resolution_overlap u.val h1 h]

/-- The lift is continuous, including across the overlap of the two projective pivots. -/
theorem complexQuadraticResolutionLift_continuous : Continuous complexQuadraticResolutionLift := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have h1 : Continuous (fun w : X => w.val.1) := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun w : X => w.val.2) := continuous_snd.comp continuous_subtype_val
  rcases eitherNonzero u with h | h
  · have hF : ContinuousAt (fun w : X => (w.val.2 / w.val.1, w.val.1 ^ 2)) u :=
      (h2.continuousAt.div h1.continuousAt h).prodMk (h1.continuousAt.pow 2)
    have hC := (complexQuadraticResolutionMap_continuous 0).continuousAt.comp hF
    have hNear : complexQuadraticResolutionLift =ᶠ[𝓝 u]
        (fun w => complexQuadraticResolutionMap 0 (w.val.2 / w.val.1, w.val.1 ^ 2)) := by
      filter_upwards [h1.continuousAt.eventually (isOpen_compl_singleton.eventually_mem h)] with w hw
      exact complexQuadraticResolutionLift_first w hw
    exact hC.congr_of_eventuallyEq hNear
  · have hF : ContinuousAt (fun w : X => (w.val.1 / w.val.2, w.val.2 ^ 2)) u :=
      (h1.continuousAt.div h2.continuousAt h).prodMk (h2.continuousAt.pow 2)
    have hC := (complexQuadraticResolutionMap_continuous 1).continuousAt.comp hF
    have hNear : complexQuadraticResolutionLift =ᶠ[𝓝 u]
        (fun w => complexQuadraticResolutionMap 1 (w.val.1 / w.val.2, w.val.2 ^ 2)) := by
      filter_upwards [h2.continuousAt.eventually (isOpen_compl_singleton.eventually_mem h)] with w hw
      exact complexQuadraticResolutionLift_second w hw
    exact hC.congr_of_eventuallyEq hNear

/-- The lift is open into the actual resolution, since each pivot formula
is the open complex square map in its normal fiber. -/
theorem complexQuadraticResolutionLift_isOpenMap : IsOpenMap complexQuadraticResolutionLift := by
  intro S hS
  let f₁ := complexQuadraticResolutionMap 0 ∘ firstSquareCoord
  let f₂ := complexQuadraticResolutionMap 1 ∘ secondSquareCoord
  have hA : IsOpen (f₁ '' (firstInclude ⁻¹' S)) :=
    ((resolutionMap_open 0).comp firstSquareCoord_open) _ (hS.preimage firstInclude_continuous)
  have hB : IsOpen (f₂ '' (secondInclude ⁻¹' S)) :=
    ((resolutionMap_open 1).comp secondSquareCoord_open) _ (hS.preimage secondInclude_continuous)
  have he : complexQuadraticResolutionLift '' S = f₁ '' (firstInclude ⁻¹' S) ∪ f₂ '' (secondInclude ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases eitherNonzero u with h | h
      · let w : firstPivotOpen := ⟨u.val, h⟩
        have hw : firstInclude w = u := rfl
        exact Or.inl ⟨w, (show firstInclude w ∈ S from hw.symm ▸ hu), (complexQuadraticResolutionLift_first u h).symm⟩
      · let w : secondPivotOpen := ⟨u.val, h⟩
        have hw : secondInclude w = u := rfl
        exact Or.inr ⟨w, (show secondInclude w ∈ S from hw.symm ▸ hu), (complexQuadraticResolutionLift_second u h).symm⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨firstInclude w, hw, complexQuadraticResolutionLift_first (firstInclude w) w.property⟩
      · exact ⟨secondInclude w, hw, complexQuadraticResolutionLift_second (secondInclude w) w.property⟩
  rw [he]
  exact hA.union hB

/-- The standard invariant vector of the simultaneous complex sign action. -/
def complexQuadraticInvariantVector (u : W) : V := ![u.1 ^ 2, u.1 * u.2, u.2 ^ 2]

/-- The invariant vector of the resolution lift is the ordinary quadratic
invariant vector of the original complex pair. -/
theorem complexQuadraticResolutionLift_vector (u : X) :
    (complexQuadraticResolutionLift u).val.2 = complexQuadraticInvariantVector u.val := by
  rcases eitherNonzero u with h | h
  · rw [complexQuadraticResolutionLift_first u h]
    funext j
    change complexQuadraticResolutionVector 0 (u.val.2 / u.val.1) (u.val.1 ^ 2) j = _
    fin_cases j <;> simp [complexQuadraticInvariantVector, complexQuadraticResolutionVector] <;> field_simp <;> ring
  · rw [complexQuadraticResolutionLift_second u h]
    funext j
    change complexQuadraticResolutionVector 1 (u.val.1 / u.val.2) (u.val.2 ^ 2) j = _
    fin_cases j <;> simp [complexQuadraticInvariantVector, complexQuadraticResolutionVector] <;> field_simp <;> ring

/-- The ordinary quadratic invariants separate exactly the simultaneous sign orbits. -/
theorem complexQuadraticInvariantVector_eq_iff (u v : W) :
    complexQuadraticInvariantVector u = complexQuadraticInvariantVector v ↔
      v = u ∨ v = complexQuadraticNeg u := by
  constructor
  · intro h
    have h0 : u.1 ^ 2 = v.1 ^ 2 := congrFun h 0
    have h1 : u.1 * u.2 = v.1 * v.2 := congrFun h 1
    have h2 : u.2 ^ 2 = v.2 ^ 2 := congrFun h 2
    by_cases hu : u.1 = 0
    · have hV : v.1 = 0 := by
        rcases (complexSquare_eq_iff_signOrbit _ _).mp h0 with h' | h' <;> simp [hu, h']
      rcases (complexSquare_eq_iff_signOrbit _ _).mp h2 with h' | h'
      · exact Or.inl (Prod.ext (hV.trans hu.symm) h')
      · exact Or.inr (Prod.ext (by simp [complexQuadraticNeg, hV, hu]) h')
    · rcases (complexSquare_eq_iff_signOrbit _ _).mp h0 with h' | h'
      · have h'' : v.2 = u.2 := mul_left_cancel₀ hu (by rw [h'] at h1; exact h1.symm)
        exact Or.inl (Prod.ext h' h'')
      · have h'' : v.2 = -u.2 := mul_left_cancel₀ hu (by
          rw [mul_neg]
          rw [h', neg_mul] at h1
          have hNeg := congrArg (fun z : ℂ => -z) h1
          simpa only [neg_neg] using hNeg.symm)
        exact Or.inr (Prod.ext h' h'')
  · rintro (rfl | rfl)
    · rfl
    · funext j
      fin_cases j <;> simp [complexQuadraticInvariantVector, complexQuadraticNeg]

/-- The resolution lift is unchanged by simultaneous sign reversal. -/
theorem complexQuadraticResolutionLift_neg (u : X) (v : X) (h : v.val = complexQuadraticNeg u.val) :
    complexQuadraticResolutionLift v = complexQuadraticResolutionLift u := by
  rcases eitherNonzero u with h1 | h2
  · have hv : v.val.1 ≠ 0 := by rw [h]; exact neg_ne_zero.mpr h1
    rw [complexQuadraticResolutionLift_first u h1, complexQuadraticResolutionLift_first v hv, h]
    simp [complexQuadraticNeg]
  · have hv : v.val.2 ≠ 0 := by rw [h]; exact neg_ne_zero.mpr h2
    rw [complexQuadraticResolutionLift_second u h2, complexQuadraticResolutionLift_second v hv, h]
    simp [complexQuadraticNeg]

/-- The fibers of the punctured lift are exactly the simultaneous sign orbits. -/
theorem complexQuadraticResolutionLift_fibers (u v : X) :
    complexQuadraticResolutionLift u = complexQuadraticResolutionLift v ↔
      involutionOrbitMap complexQuadraticNeg complexQuadraticNeg_involutive u.val =
      involutionOrbitMap complexQuadraticNeg complexQuadraticNeg_involutive v.val := by
  rw [involutionOrbitMap_eq_iff]
  constructor
  · intro h
    apply (complexQuadraticInvariantVector_eq_iff u.val v.val).mp
    rw [← complexQuadraticResolutionLift_vector u, ← complexQuadraticResolutionLift_vector v, h]
  · rintro (h | h)
    · rw [Subtype.ext h]
    · exact (complexQuadraticResolutionLift_neg u v h).symm

/-- The punctured complex sign quotient maps openly and injectively to the resolution. -/
def complexQuadraticResolutionOrbitData :
    InvolutionOrbitCoordinateData (V := E) complexQuadraticNeg complexQuadraticNeg_involutive :=
  { domain := complexQuadraticPunctured
    coordinates := complexQuadraticResolutionLift
    continuous := complexQuadraticResolutionLift_continuous
    isOpenMap := complexQuadraticResolutionLift_isOpenMap
    fibers := complexQuadraticResolutionLift_fibers }

/-- The exceptional projective line is exactly the zero quadratic-vector section of the resolution. -/
def complexQuadraticResolutionExceptional : Set E := {p | p.val.2 = 0}

theorem complexQuadraticResolutionLift_nonexceptional (u : X) :
    complexQuadraticResolutionLift u ∉ complexQuadraticResolutionExceptional := by
  intro h
  change (complexQuadraticResolutionLift u).val.2 = 0 at h
  rw [complexQuadraticResolutionLift_vector] at h
  rcases eitherNonzero u with hn | hn
  · have h0 : u.val.1 ^ 2 = (0 : ℂ) := congrFun h 0
    exact (pow_ne_zero 2 hn) h0
  · have h2 : u.val.2 ^ 2 = (0 : ℂ) := congrFun h 2
    exact (pow_ne_zero 2 hn) h2

/-- Every point of the resolution off the exceptional line has a nonzero
complex pair as a square-root lift. -/
theorem complexQuadraticResolutionLift_range :
    range complexQuadraticResolutionLift = complexQuadraticResolutionExceptionalᶜ := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact complexQuadraticResolutionLift_nonexceptional u
  · intro hp
    obtain ⟨d, hd⟩ := complexQuadraticResolutionChart_cover p
    obtain ⟨w, rfl⟩ := (complexQuadraticResolutionMap_range_iff d p).mpr hd
    have hw : w.2 ≠ 0 := by
      intro h
      apply hp
      change complexQuadraticResolutionVector d w.1 w.2 = 0
      funext j
      fin_cases d <;> fin_cases j <;> simp [complexQuadraticResolutionVector, h]
    obtain ⟨t, ht⟩ := complexSquare_isOpenQuotientMap.surjective w.2
    change t ^ 2 = w.2 at ht
    have hNZ : t ≠ 0 := by
      intro h
      apply hw
      simpa [h] using ht.symm
    fin_cases d
    · let u : X := ⟨(t, w.1 * t), fun h => hNZ (congrArg Prod.fst h)⟩
      refine ⟨u, ?_⟩
      rw [complexQuadraticResolutionLift_first u hNZ]
      change complexQuadraticResolutionMap 0 (w.1 * t / t, t ^ 2) = _
      rw [mul_div_cancel_right₀ _ hNZ, ht]
      rfl
    · let u : X := ⟨(w.1 * t, t), fun h => hNZ (congrArg Prod.snd h)⟩
      refine ⟨u, ?_⟩
      rw [complexQuadraticResolutionLift_second u hNZ]
      change complexQuadraticResolutionMap 1 (w.1 * t / t, t ^ 2) = _
      rw [mul_div_cancel_right₀ _ hNZ, ht]
      rfl

/-- The radial norm in the resolution matches the square of the
ordinary radial squared norm on the punctured complex plane pair. -/
theorem complexQuadraticResolutionLift_norm (u : X) :
    complexQuadraticResolutionNormSquared (complexQuadraticResolutionLift u).val =
      (‖u.val.1‖ ^ 2 + ‖u.val.2‖ ^ 2) ^ 2 := by
  unfold complexQuadraticResolutionNormSquared
  rw [complexQuadraticResolutionLift_vector]
  simp [complexQuadraticInvariantVector, norm_mul, norm_pow]
  ring

private def referencePoint : X := ⟨(1, 0), by
  intro h
  have he := congrArg (fun z : W => z.1) h
  norm_num at he⟩

/-- The punctured sign quotient is an actual open partial homeomorphism
onto the complement of the exceptional projective line in the smooth resolution. -/
def complexQuadraticResolutionPuncturedChart :
    OpenPartialHomeomorph (InvolutionOrbitSpace complexQuadraticNeg complexQuadraticNeg_involutive) E :=
  complexQuadraticResolutionOrbitData.chart complexQuadraticNeg complexQuadraticNeg_involutive
    complexQuadraticNeg_continuous referencePoint

theorem complexQuadraticResolutionPuncturedChart_apply (u : X) :
    complexQuadraticResolutionPuncturedChart
      (involutionOrbitMap complexQuadraticNeg complexQuadraticNeg_involutive u.val) =
        complexQuadraticResolutionLift u :=
  complexQuadraticResolutionOrbitData.chart_apply complexQuadraticNeg complexQuadraticNeg_involutive
    complexQuadraticNeg_continuous referencePoint u

theorem complexQuadraticResolutionPuncturedChart_source :
    complexQuadraticResolutionPuncturedChart.source =
      involutionOrbitMap complexQuadraticNeg complexQuadraticNeg_involutive '' complexQuadraticPunctured :=
  complexQuadraticResolutionOrbitData.chart_source complexQuadraticNeg complexQuadraticNeg_involutive
    complexQuadraticNeg_continuous referencePoint

theorem complexQuadraticResolutionPuncturedChart_target :
    complexQuadraticResolutionPuncturedChart.target = complexQuadraticResolutionExceptionalᶜ := by
  rw [show complexQuadraticResolutionPuncturedChart.target = range complexQuadraticResolutionLift from
    complexQuadraticResolutionOrbitData.chart_target complexQuadraticNeg complexQuadraticNeg_involutive
      complexQuadraticNeg_continuous referencePoint, complexQuadraticResolutionLift_range]

end

end Uniruledness.AbelianCover
