import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates

/-!
# Holomorphic scaling factors in the diagonal cubic encoding
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The factor by which the encoder rescales the local root in an
active coordinate. -/
def mixedCubicEncodingFactor (encode : V × V → V) (j : Fin 3) (p : V) : ℂ :=
  encode (p, 1) j

/-- Diagonal equivariance makes the active coordinate linear in its
root, with the coefficient depending only on the base coordinates. -/
theorem mixedCubicEncodeEquivariant_active_eq {B : Finset (Fin 3)} {encode : V × V → V}
    (hScale : MixedCubicEncodeEquivariant B encode) {j : Fin 3} (hj : j ∈ B) (p u : V) :
    encode (p, u) j = u j * mixedCubicEncodingFactor encode j p := by
  have h := congrFun (hScale u (p, 1)) j
  simpa [mixedCubicCoordinateScale, hj, mixedCubicEncodingFactor, smul_eq_mul] using h

private theorem mixedCubicEncodingFactor_fderiv {B : Finset (Fin 3)} {encode : V × V → V}
    (hScale : MixedCubicEncodeEquivariant B encode) {j : Fin 3} (hj : j ∈ B)
    {p u : V} (hD : DifferentiableAt ℂ (fun w : V × V => encode w j) (p, u)) :
    fderiv ℂ (fun w : V × V => encode w j) (p, u) (0, Pi.single j 1) =
      mixedCubicEncodingFactor encode j p := by
  let d : V × V := (0, Pi.single j 1)
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight d
  let q (t : ℂ) := (p, u) + L t
  have hQ : HasDerivAt q d 0 := by
    have h := (hasDerivAt_const (0 : ℂ) (p, u)).add (L.hasDerivAt (x := 0))
    change HasDerivAt q (0 + L 1) 0 at h
    simpa only [zero_add, L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h
  have hq : q 0 = (p, u) := by simp [q]
  have hDeriv := hD.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hQ hq.symm
  have hEq : (fun t => encode (q t) j) =
      fun t : ℂ => (u j + t) * mixedCubicEncodingFactor encode j p := by
    funext t
    change encode (p + t • d.1, u + t • d.2) j = _
    have h0 : p + t • d.1 = p := by simp [d]
    rw [h0, mixedCubicEncodeEquivariant_active_eq hScale hj]
    simp [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hDirect : HasDerivAt (fun t : ℂ => (u j + t) * mixedCubicEncodingFactor encode j p)
      (mixedCubicEncodingFactor encode j p) 0 := by
    simpa using (((hasDerivAt_const (0 : ℂ) (u j)).add (hasDerivAt_id 0)).mul_const
      (mixedCubicEncodingFactor encode j p))
  change HasDerivAt (fun t => encode (q t) j) _ _ at hDeriv
  rw [hEq] at hDeriv
  exact hDeriv.unique hDirect

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The active root scaling coefficient is holomorphic in the base
coordinates, including at a root which vanishes. -/
theorem mixedCubicEncodingFactor_analyticAt {B : Finset (Fin 3)} {encode : V × V → V}
    (hScale : MixedCubicEncodeEquivariant B encode) {j : Fin 3} (hj : j ∈ B)
    {p u : V} (hA : AnalyticAt ℂ encode (p, u)) :
    AnalyticAt ℂ (mixedCubicEncodingFactor encode j) p := by
  let F (w : V × V) := encode w j
  let d : V × V := (0, Pi.single j 1)
  let P : V →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let L : (V × V →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ d
  have hF : AnalyticAt ℂ F (p, u) := (P.analyticAt (encode (p, u))).comp hA
  have hE : AnalyticAt ℂ (fun w => fderiv ℂ F w d) (p, u) :=
    (L.analyticAt (fderiv ℂ F (p, u))).comp hF.fderiv
  let J (y : V) := (y, u)
  have hJ : AnalyticAt ℂ J p := (analyticAt_id (𝕜 := ℂ) (z := p)).prod (analyticAt_const (v := u))
  have h : AnalyticAt ℂ ((fun w => fderiv ℂ F w d) ∘ J) p :=
    hE.comp (f := J) hJ
  apply h.congr
  filter_upwards [hJ.continuousAt.eventually hF.eventually_analyticAt] with y hy
  exact mixedCubicEncodingFactor_fderiv hScale hj hy.differentiableAt

end

end Uniruledness.AbelianCover
