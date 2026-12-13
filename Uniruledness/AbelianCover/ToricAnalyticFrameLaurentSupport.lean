import Uniruledness.AbelianCover.ToricLaurentWeightShift
import Uniruledness.AbelianCover.ToricAnalyticCechOverlapCoordinates

/-!
# Laurent support of analytic sections in toric Cartier frames
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The exponent of a section in the local Cartier frame of a vertex. -/
def toricAnalyticFrameExponent (d : InvariantDivisor) (i : MaximalChart) : Ray ≃ Ray :=
  (toricLaurentWeightTranslation (divisorLocalCharacter d i)).trans (toricLaurentChartExponentEquiv i)

private theorem chart_exponent (i : MaximalChart) (m : Ray) :
    toricLaurentExponentEquiv (toricLaurentChartExponentEquiv i m) =
      chartCoordinates i (toricLaurentExponentEquiv m) := by
  funext j
  fin_cases j <;> rfl

private theorem translated_exponent (d : Character) (m : Ray) :
    toricLaurentExponentEquiv (toricLaurentWeightTranslation d m) =
      toricLaurentExponentEquiv m + d := toricLaurentExponentEquiv.apply_symm_apply _

/-- The local Cartier frame adds its defining character to the global
Laurent weight before expressing it in vertex coordinates. -/
theorem toricAnalyticFrameExponent_apply (d : InvariantDivisor) (i : MaximalChart) (m : Ray) :
    toricLaurentExponent (toricAnalyticFrameExponent d i m) =
      chartCoordinates i (toricLaurentExponent m + divisorLocalCharacter d i) := by
  change toricLaurentExponentEquiv (toricLaurentChartExponentEquiv i
    (toricLaurentWeightTranslation (divisorLocalCharacter d i) m)) = _
  rw [chart_exponent, translated_exponent]
  rfl

/-- Express a local-frame function in the common torus frame, using
the torus coordinates of vertex zero. -/
def toricAnalyticNormalizeFrame (d : InvariantDivisor) (i : MaximalChart) (g : V → E) (z : V) : E :=
  let x := toricMonomialMap (toricVertexChangeExponents 0 i) z
  let m := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i))
  toricLaurentMonomial x m • g x

private theorem toricMonomialMap_differentiableOn_torus (i j : MaximalChart) :
    DifferentiableOn ℂ (toricMonomialMap (toricVertexChangeExponents i j)) torus := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro b
  change DifferentiableAt ℂ (fun w : V => ∏ k : Fin 3, w k ^ toricVertexChangeExponents i j b k) z
  have h (k : Fin 3) : DifferentiableAt ℂ (fun w : V => w k ^ toricVertexChangeExponents i j b k) z := by
    let P : V →L[ℂ] ℂ := ContinuousLinearMap.proj k
    exact (hasDerivAt_zpow _ (z k) (Or.inl (hz k (Finset.mem_univ _)))).differentiableAt.comp z
      P.differentiableAt
  simp only [Fin.prod_univ_three]
  exact ((h 0).mul (h 1)).mul (h 2)

omit [CompleteSpace E] in
/-- Expression in the common torus frame is holomorphic on the torus. -/
theorem toricAnalyticNormalizeFrame_differentiableOn (d : InvariantDivisor) (i : MaximalChart)
    {g : V → E} (hg : DifferentiableOn ℂ g torus) :
    DifferentiableOn ℂ (toricAnalyticNormalizeFrame d i g) torus := by
  let w := toricLaurentExponentEquiv.symm (-chartCoordinates i (divisorLocalCharacter d i))
  have hMono : DifferentiableOn ℂ (fun z : V => toricLaurentMonomial z w) torus := by
    have h := toricMonomialTerm_differentiableOn (E := ℂ) Finset.univ (fun _ => 1)
      (fun _ _ k hk => (hk (Finset.mem_univ k)).elim) w
    simpa only [smul_eq_mul, mul_one] using h
  exact (hMono.smul hg).comp (toricMonomialMap_differentiableOn_torus 0 i)
    (fun _ hz k _ => toricVertexMonomialChange_ne_zero 0 i (fun j => hz j (Finset.mem_univ _)) k)

set_option maxHeartbeats 10900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Normalizing a holomorphic local frame on the common torus reads
off the local Laurent coefficient at the shifted vertex exponent. -/
theorem toricLaurentCoefficient_normalizeFrame (d : InvariantDivisor) (i : MaximalChart)
    {g : V → E} (hg : DifferentiableOn ℂ g torus) (m : Ray) :
    toricLaurentCoefficient (toricAnalyticNormalizeFrame d i g)
      (toricLaurentChartExponentEquiv 0 m) = toricLaurentCoefficient g (toricAnalyticFrameExponent d i m) := by
  let c := -chartCoordinates i (divisorLocalCharacter d i)
  let w := toricLaurentExponentEquiv.symm c
  let F (z : V) := toricLaurentMonomial z w • g z
  have hMono : DifferentiableOn ℂ (fun z : V => toricLaurentMonomial z w) torus := by
    have h := toricMonomialTerm_differentiableOn (E := ℂ) Finset.univ (fun _ => 1)
      (fun _ _ k hk => (hk (Finset.mem_univ k)).elim) w
    simpa only [smul_eq_mul, mul_one] using h
  have hF : DifferentiableOn ℂ F torus := hMono.smul hg
  have hAgree (x y : V) (_ : x ∈ torus) (hy : y ∈ torus)
      (hxy : toricComplexVertexMap i x = toricComplexVertexMap 0 y) :
      F x = toricAnalyticNormalizeFrame d i g y := by
    have h := toricComplexVertexMap_eq_monomial 0 i y x (fun k => hy k (Finset.mem_univ k)) hxy.symm
    rw [h]
    rfl
  have hTransport := toricLaurentCoefficient_vertex_transport i 0 hF hAgree m
  have hShift : toricLaurentWeightTranslation c (toricAnalyticFrameExponent d i m) =
      toricLaurentChartExponentEquiv i m := by
    apply toricLaurentExponentEquiv.injective
    rw [translated_exponent, chart_exponent]
    change toricLaurentExponent (toricAnalyticFrameExponent d i m) + c =
      chartCoordinates i (toricLaurentExponent m)
    rw [toricAnalyticFrameExponent_apply]
    funext j
    change rayPairing (chartFacet i j) (toricLaurentExponent m + divisorLocalCharacter d i) +
      -(rayPairing (chartFacet i j) (divisorLocalCharacter d i)) =
        rayPairing (chartFacet i j) (toricLaurentExponent m)
    rw [map_add, add_neg_cancel_right]
  have hC := toricLaurentCoefficient_smul_translate hg c (toricAnalyticFrameExponent d i m)
  rw [hShift] at hC
  exact hTransport.symm.trans hC

set_option maxHeartbeats 10100000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero Laurent coefficient of an analytic Cartier-frame
section satisfies all the divisor inequalities on its common face. -/
theorem toricLaurent_normalizeFrame_support (d : InvariantDivisor) (J : Finset MaximalChart)
    {i : MaximalChart} (hi : i ∈ J) {g : V → E}
    (hg : DifferentiableOn ℂ g (puncturedCoordinates (toricCechPuncturedCoordinates i J)))
    (m : Ray) (hm : toricLaurentCoefficient (toricAnalyticNormalizeFrame d i g)
      (toricLaurentChartExponentEquiv 0 m) ≠ 0) :
    ∀ b ∈ cechCommonRays J, 0 ≤ rayPairing b (toricLaurentExponent m) + d b := by
  intro b hb
  have hFacet := mem_cechCommonRays.mp hb i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hFacet
  have hJ : j ∉ toricCechPuncturedCoordinates i J := fun h => (Finset.mem_filter.mp h).2 hb
  have hgT : DifferentiableOn ℂ g torus := hg.mono fun _ h j _ => h j (Finset.mem_univ j)
  have hCoeff := toricLaurentCoefficient_normalizeFrame d i hgT m
  rw [hCoeff] at hm
  have hNonneg : 0 ≤ toricLaurentExponent (toricAnalyticFrameExponent d i m) j := by
    by_contra hNeg
    apply hm
    exact toricLaurentCoefficientAtRadii_eq_zero_of_filled hg (fun _ => zero_lt_one)
      (toricAnalyticFrameExponent d i m) hJ (lt_of_not_ge hNeg)
  rw [toricAnalyticFrameExponent_apply] at hNonneg
  change 0 ≤ rayPairing (chartFacet i j) (toricLaurentExponent m + divisorLocalCharacter d i) at hNonneg
  rwa [map_add, divisorLocalCharacter_pairing d i (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)]
    at hNonneg

/-- The frame shift can equivalently be performed after expressing
the character in that vertex's local coordinates. -/
theorem toricAnalyticFrameExponent_eq_chartShift (d : InvariantDivisor) (i : MaximalChart) :
    toricAnalyticFrameExponent d i =
      (toricLaurentChartExponentEquiv i).trans
        (toricLaurentWeightTranslation (chartCoordinates i (divisorLocalCharacter d i))) := by
  apply Equiv.ext
  intro m
  apply toricLaurentExponentEquiv.injective
  change toricLaurentExponent (toricAnalyticFrameExponent d i m) =
    toricLaurentExponentEquiv (toricLaurentWeightTranslation
      (chartCoordinates i (divisorLocalCharacter d i)) (toricLaurentChartExponentEquiv i m))
  rw [toricAnalyticFrameExponent_apply, translated_exponent, chart_exponent]
  funext j
  exact map_add (rayPairing (chartFacet i j)) _ _

/-- Evaluate a global Laurent family in its local Cartier frame. -/
def toricAnalyticLaurentFrameSection (d : InvariantDivisor) (i : MaximalChart)
    (a : Ray → E) (z : V) : E :=
  ∑' m : Ray, toricLaurentMonomial z m • a ((toricAnalyticFrameExponent d i).symm m)

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- Local frame coefficients converge normally if the coefficients
converge normally in the common torus coordinates. -/
theorem toricAnalyticFrameCoefficients_normallySummable (d : InvariantDivisor) (i : MaximalChart)
    {a : Ray → E}
    (ha : ToricLaurentNormallySummable (a ∘ (toricLaurentChartExponentEquiv 0).symm)) :
    ToricLaurentNormallySummable (a ∘ (toricAnalyticFrameExponent d i).symm) := by
  let I := toricLaurentChartExponentEquiv i
  let O := toricLaurentChartExponentEquiv 0
  have hLocal : ToricLaurentNormallySummable (a ∘ I.symm) := by
    have h := toricLaurentNormallySummable_vertex_change 0 i ha
    change ToricLaurentNormallySummable (fun m => a (O.symm (O (I.symm m)))) at h
    simp_rw [O.symm_apply_apply] at h
    exact h
  rw [toricAnalyticFrameExponent_eq_chartShift]
  exact toricLaurentNormallySummable_translate hLocal (chartCoordinates i (divisorLocalCharacter d i))

set_option maxHeartbeats 7000000 in
/-- A normally summable set of weights satisfying the Cartier support
inequalities gives a holomorphic section in the local frame. -/
theorem toricAnalyticLaurentFrameSection_differentiableOn
    (d : InvariantDivisor) (J : Finset MaximalChart) (i : MaximalChart)
    {a : Ray → E}
    (ha : ToricLaurentNormallySummable (a ∘ (toricLaurentChartExponentEquiv 0).symm))
    (hSupport : ∀ m, a m ≠ 0 → ∀ b ∈ cechCommonRays J, 0 ≤ rayPairing b (toricLaurentExponent m) + d b) :
    DifferentiableOn ℂ (toricAnalyticLaurentFrameSection d i a)
      (puncturedCoordinates (toricCechPuncturedCoordinates i J)) := by
  let L := toricAnalyticFrameExponent d i
  apply toricLaurent_tsum_differentiableOn_of_support _ (a ∘ L.symm)
    (toricAnalyticFrameCoefficients_normallySummable d i ha)
  intro n hn k hk
  have hK : chartFacet i k ∈ cechCommonRays J := by
    by_contra h
    exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h := hSupport (L.symm n) hn _ hK
  have hE : toricLaurentExponent n k =
      rayPairing (chartFacet i k) (toricLaurentExponent (L.symm n)) + d (chartFacet i k) := by
    nth_rw 1 [← L.apply_symm_apply n]
    rw [toricAnalyticFrameExponent_apply]
    change rayPairing (chartFacet i k) (toricLaurentExponent (L.symm n) + divisorLocalCharacter d i) = _
    rw [map_add, divisorLocalCharacter_pairing d i (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)]
  exact hE.symm ▸ h

end

end Uniruledness.AbelianCover
