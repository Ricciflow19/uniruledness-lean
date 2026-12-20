import Uniruledness.AbelianCover.ComplexQuadraticResolutionPuncturedQuotient
import Uniruledness.AbelianCover.ComplexSquareLocalInverse
import Uniruledness.AbelianCover.ToricRealCylinderIsolatedChart
import Uniruledness.AbelianCover.ToricRealCylinderAffineSmoothCoordinates

/-!
# Smooth affine formulas for the isolated resolution overlap in either projective pivot
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Topology Manifold

noncomputable section

private abbrev Z := ℂ × ℂ
private abbrev U := Fin 3 → ℝ
private abbrev V := ℝ × U
private abbrev X := ToricRealCylinder

/-- The linear affine coordinate change from time and the three real toric
coordinates to the two complex normal coordinates. -/
def toricRealCylinderIsolatedAffinePair (v : V) : Z :=
  (Complex.equivRealProdCLM.symm (v.1, v.2 0), Complex.equivRealProdCLM.symm (v.2 1, v.2 2))

/-- Its ordinary real-linear inverse. -/
def toricRealCylinderIsolatedAffinePairInverse (z : Z) : V :=
  (z.1.re, ![z.1.im, z.2.re, z.2.im])

theorem toricRealCylinderIsolatedAffinePair_contDiff : ContDiff ℝ ∞ toricRealCylinderIsolatedAffinePair := by
  have h (j : Fin 3) : ContDiff ℝ ∞ (fun v : V => v.2 j) :=
    (ContinuousLinearMap.proj j : U →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_fst.prodMk (h 0))).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((h 1).prodMk (h 2)))

theorem toricRealCylinderIsolatedAffinePairInverse_contDiff : ContDiff ℝ ∞ toricRealCylinderIsolatedAffinePairInverse := by
  have hT : ContDiff ℝ ∞ (fun z : Z => z.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have hZ : ContDiff ℝ ∞ (fun z : Z => (![z.1.im, z.2.re, z.2.im] : U)) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  exact hT.prodMk hZ

@[simp] theorem toricRealCylinderIsolatedAffinePair_left_inv (v : V) :
    toricRealCylinderIsolatedAffinePairInverse (toricRealCylinderIsolatedAffinePair v) = v := by
  apply Prod.ext
  · rfl
  · funext j
    fin_cases j <;> rfl

@[simp] theorem toricRealCylinderIsolatedAffinePair_right_inv (z : Z) :
    toricRealCylinderIsolatedAffinePair (toricRealCylinderIsolatedAffinePairInverse z) = z := by
  apply Prod.ext <;> apply Complex.ext <;> rfl

/-- The actual punctured isolated normal coordinates agree with the ordinary
affine time and vertex coordinates under this real linear identification. -/
theorem toricRealCylinderIsolatedPuncturedCoordinates_affine (s : ℝ)
    (x : toricRealCylinderIsolatedPuncturedBall s) :
    (toricRealCylinderIsolatedPuncturedCoordinates s x).val =
      toricRealCylinderIsolatedAffinePair (toricRealCylinderAffineCoordinates 7 x.val) := rfl

theorem toricRealCylinderIsolatedPuncturedBall_vertex_mem (s : ℝ)
    (x : toricRealCylinderIsolatedPuncturedBall s) :
    x.val.1 ∈ (toricRealVertexChart 7).source := by
  obtain ⟨y, _, h⟩ := x.property.1
  rw [← h]
  exact y.property.1

theorem toricRealCylinderIsolatedPuncturedBall_time_mem (s : ℝ)
    (x : toricRealCylinderIsolatedPuncturedBall s) :
    x.val.2.val ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨y, _, h⟩ := x.property.1
  rw [← h]
  exact y.property.2

/-- Reconstruct the cylinder point from its ordinary isolated complex pair. -/
def toricRealCylinderIsolatedPointOfPair (z : Z) : X :=
  toricRealCylinderAffinePoint 7 (toricRealCylinderIsolatedAffinePairInverse z)

theorem toricRealCylinderIsolatedPointOfPair_contMDiffAt (z : Z) (hz : z.1.re ∈ Ioo (-1 : ℝ) 1) :
    letI := toricRealCylinderChartedSpace
    ContMDiffAt (𝓘(ℝ, Z)) (𝓡∂ 4) ∞ toricRealCylinderIsolatedPointOfPair z := by
  letI := toricRealCylinderChartedSpace
  have hT : (toricRealCylinderIsolatedAffinePairInverse z).1 ∈ Ioo (-1 : ℝ) 1 := hz
  exact (toricRealCylinderAffinePoint_contMDiffAt 7 _ hT).comp z
    (toricRealCylinderIsolatedAffinePairInverse_contDiff.contDiffAt.contMDiffAt)

theorem toricRealCylinderIsolatedPointOfPair_left_inv (s : ℝ)
    (x : toricRealCylinderIsolatedPuncturedBall s) :
    toricRealCylinderIsolatedPointOfPair (toricRealCylinderIsolatedPuncturedCoordinates s x).val = x.val := by
  rw [toricRealCylinderIsolatedPuncturedCoordinates_affine, toricRealCylinderIsolatedPointOfPair,
    toricRealCylinderIsolatedAffinePair_left_inv]
  exact toricRealCylinderAffinePoint_inverse 7 x.val (toricRealCylinderIsolatedPuncturedBall_vertex_mem s x)

theorem toricRealCylinderIsolatedPointOfPair_right_inv (s : ℝ) (z : Z) (hz : z.1.re ∈ Ioo (-1 : ℝ) 1)
    (x : toricRealCylinderIsolatedPuncturedBall s) (hx : x.val = toricRealCylinderIsolatedPointOfPair z) :
    (toricRealCylinderIsolatedPuncturedCoordinates s x).val = z := by
  rw [toricRealCylinderIsolatedPuncturedCoordinates_affine, hx, toricRealCylinderIsolatedPointOfPair,
    toricRealCylinderAffinePoint_coords 7 (toricRealCylinderIsolatedAffinePairInverse z) ⟨hz.1.le, hz.2.le⟩,
    toricRealCylinderIsolatedAffinePair_right_inv]

/-- The nonzero chosen projective pivot of an ordinary complex pair. -/
def quadraticPairPivot (d : Fin 2) (z : Z) : ℂ := if d = 0 then z.1 else z.2

/-- The ordinary chart coordinate of the quadratic resolution lift in
the chosen nonvanishing pivot of the complex pair. -/
def quadraticPairResolutionCoordinates (d : Fin 2) (z : Z) : Z :=
  if d = 0 then (z.2 / z.1, z.1 ^ 2) else (z.1 / z.2, z.2 ^ 2)

theorem quadraticPairPivot_exists (z : complexQuadraticPunctured) : ∃ d, quadraticPairPivot d z.val ≠ 0 := by
  by_cases h : z.val.1 = 0
  · have h' : z.val.2 ≠ 0 := fun he => z.property (Prod.ext h he)
    exact ⟨1, by simpa [quadraticPairPivot] using h'⟩
  · exact ⟨0, by simpa [quadraticPairPivot] using h⟩

theorem quadraticPairResolutionCoordinates_contDiffAt (d : Fin 2) (z : Z) (hz : quadraticPairPivot d z ≠ 0) :
    ContDiffAt ℝ ∞ (quadraticPairResolutionCoordinates d) z := by
  fin_cases d
  · have hNZ : z.1 ≠ 0 := hz
    change ContDiffAt ℝ ∞ (fun w : Z => (w.2 / w.1, w.1 ^ 2)) z
    have hA : ContDiffAt ℝ ∞ (Prod.fst : Z → ℂ) z := contDiff_fst.contDiffAt
    have hB : ContDiffAt ℝ ∞ (Prod.snd : Z → ℂ) z := contDiff_snd.contDiffAt
    have hInv := hA.inv hNZ
    have hP := hB.mul hInv
    simp only [div_eq_mul_inv]
    exact hP.prodMk (hA.pow 2)
  · have hNZ : z.2 ≠ 0 := hz
    change ContDiffAt ℝ ∞ (fun w : Z => (w.1 / w.2, w.2 ^ 2)) z
    have hA : ContDiffAt ℝ ∞ (Prod.fst : Z → ℂ) z := contDiff_fst.contDiffAt
    have hB : ContDiffAt ℝ ∞ (Prod.snd : Z → ℂ) z := contDiff_snd.contDiffAt
    have hInv := hB.inv hNZ
    have hP := hA.mul hInv
    simp only [div_eq_mul_inv]
    exact hP.prodMk (hB.pow 2)

theorem quadraticPairResolutionLift_eq (d : Fin 2) (z : complexQuadraticPunctured)
    (hz : quadraticPairPivot d z.val ≠ 0) :
    complexQuadraticResolutionLift z = complexQuadraticResolutionMap d (quadraticPairResolutionCoordinates d z.val) := by
  fin_cases d
  · exact complexQuadraticResolutionLift_first z hz
  · exact complexQuadraticResolutionLift_second z hz

/-- In a nonzero projective pivot, the actual quadratic resolution chart reads
the smooth affine square coordinates of the nonzero complex pair. -/
theorem quadraticPairResolutionChart_apply (d : Fin 2) (z : complexQuadraticPunctured)
    (hz : quadraticPairPivot d z.val ≠ 0) :
    complexQuadraticResolutionChart d (complexQuadraticResolutionLift z) =
      quadraticPairResolutionCoordinates d z.val := by
  rw [quadraticPairResolutionLift_eq d z hz]
  exact (complexQuadraticResolutionChart d).right_inv (by simp)

set_option maxHeartbeats 6000000 in
/-- In each nonvanishing pivot, the smooth square coordinates admit a
smooth local inverse selecting the original sign representative. -/
theorem quadraticPairResolutionCoordinates_exists_localInverse (d : Fin 2) (z : Z)
    (hz : quadraticPairPivot d z ≠ 0) :
    ∃ F : Z → Z, ContDiffAt ℝ ∞ F (quadraticPairResolutionCoordinates d z) ∧
      F (quadraticPairResolutionCoordinates d z) = z ∧
      ∀ᶠ w in 𝓝 (quadraticPairResolutionCoordinates d z),
        quadraticPairPivot d (F w) ≠ 0 ∧ quadraticPairResolutionCoordinates d (F w) = w := by
  let k := quadraticPairPivot d z
  let v := quadraticPairResolutionCoordinates d z
  obtain ⟨l, hl, hlEq, _, hlInv⟩ := complexSquare_exists_openLocalDiffeomorph k hz
  have hv : v.2 = k ^ 2 := by fin_cases d <;> rfl
  have hT : v.2 ∈ l.target := by rw [hv, ← show l k = k ^ 2 from congrFun hlEq k]; exact l.map_source hl
  have hBack : l.symm v.2 = k := by
    rw [hv, ← show l k = k ^ 2 from congrFun hlEq k, l.left_inv hl]
  let root (w : Z) := l.symm w.2
  have hRoot : ContDiffAt ℝ ∞ root v :=
    (hlInv.contDiffAt (l.open_target.mem_nhds hT)).comp v contDiff_snd.contDiffAt
  let F (w : Z) := if d = 0 then (root w, w.1 * root w) else (w.1 * root w, root w)
  have hF : ContDiffAt ℝ ∞ F v := by
    by_cases h : d = 0
    · simpa only [F, h, ite_true] using hRoot.prodMk (contDiff_fst.contDiffAt.mul hRoot)
    · simpa only [F, h, ite_false] using (contDiff_fst.contDiffAt.mul hRoot).prodMk hRoot
  have hFv : F v = z := by
    have hRootV : root v = k := hBack
    unfold F
    rw [hRootV]
    fin_cases d
    · change (z.1, (z.2 / z.1) * z.1) = z
      exact Prod.ext rfl (div_mul_cancel₀ _ hz)
    · change ((z.1 / z.2) * z.2, z.2) = z
      exact Prod.ext (div_mul_cancel₀ _ hz) rfl
  have hNear : ∀ᶠ w in 𝓝 v, w.2 ∈ l.target :=
    continuous_snd.continuousAt.eventually (l.open_target.eventually_mem hT)
  have hRootNZ : root v ≠ 0 := by
    change l.symm v.2 ≠ 0
    rw [hBack]
    exact hz
  have hNZ : ∀ᶠ w in 𝓝 v, root w ≠ 0 :=
    hRoot.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hRootNZ)
  refine ⟨F, hF, hFv, ?_⟩
  filter_upwards [hNear, hNZ] with w hw hn
  have hSq : root w ^ 2 = w.2 := by
    have he := l.right_inv hw
    change (l : ℂ → ℂ) (root w) = w.2 at he
    rw [hlEq] at he
    exact he
  fin_cases d
  · change root w ≠ 0 ∧ (w.1 * root w / root w, root w ^ 2) = w
    exact ⟨hn, Prod.ext (mul_div_cancel_right₀ _ hn) hSq⟩
  · change root w ≠ 0 ∧ (w.1 * root w / root w, root w ^ 2) = w
    exact ⟨hn, Prod.ext (mul_div_cancel_right₀ _ hn) hSq⟩

end

end Uniruledness.AbelianCover
