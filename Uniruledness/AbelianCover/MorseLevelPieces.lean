import Uniruledness.AbelianCover.SmoothLevelParametrization
import Uniruledness.AbelianCover.MorseRadiusCutoff
import Uniruledness.AbelianCover.QuadraticMorseLevelCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! Lower and upper local pieces inside actual smooth regular levels of a Morse chart. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M F H : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : M → ℝ} {a c t : ℝ} {d : ℕ}

private abbrev Sphere (V : Type*) [NormedAddCommGroup V] := sphere (0 : V) 1
private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)
private abbrev Coord (I : Type*) := I → ℝ

set_option maxHeartbeats 5600000 in
private theorem exists_radialLevelPiece
    (A : RegularLevelAtlas (I := I) f a d)
    {V J P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace J]
    [TopologicalSpace P] [ChartedSpace J P] (K : ModelWithCorners ℝ V J)
    (e : OpenPartialHomeomorph M (F × H)) (g : F × H → ℝ)
    (he : ContMDiffOn (Model (Coord I)) (Model (F × H)) ∞ e e.source)
    (hei : ContMDiffOn (Model (F × H)) (Model (Coord I)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, g (e x) = f x)
    (ρ : M → ℝ) {Rmax r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r)
    (hMax : Rmax < r₀ ^ 2) (hR : t + 2 * r ^ 2 ≤ Rmax)
    (hChart : ball (0 : F × H) r₀ ⊆ e.target)
    (hExact : ∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ Rmax →
       ρ x = quadraticMorseSquaredRadius (e x))
    (hInside : ∀ x, ρ x < Rmax → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x))
    (B : P ≃ₜ {z // g z = a}) (hB : ContMDiff K (Model (F × H)) ∞ (Subtype.val ∘ B))
    (O : Opens (F × H)) (hO : ∀ z : {z // g z = a}, z.1 ∈ O)
    (ψ : O → P) (hψ : ContMDiff (Model (F × H)) K ∞ ψ)
    (hInv : ∀ z : {z // g z = a}, ψ ⟨z.1, hO z⟩ = B.symm z)
    (D : P → ℝ) (hD : Continuous D) (hD₀ : ∀ z, 0 ≤ D z) (p₀ : P) (hp₀ : D p₀ < r)
    (hRadius : ∀ z, quadraticMorseSquaredRadius (B z).1 = t + 2 * D z ^ 2) :
    letI := A.chartedSpace
    ∃ T : OpenPartialHomeomorph P {x // f x = a},
      T.source = {z | D z < r} ∧ T.target = {x | ρ x.1 < t + 2 * r ^ 2} ∧
      ContMDiffOn K (Model (Coord (Fin d))) ∞ T T.source ∧
      ContMDiffOn (Model (Coord (Fin d))) K ∞ T.symm T.target ∧
      ∀ z ∈ T.source, (T z).1 = e.symm (B z).1 := by
  let := A.chartedSpace
  let S := {z : P | D z < r}
  let L := {x : {x // f x = a} | ρ x.1 < t + 2 * r ^ 2}
  have hS : IsOpen S := isOpen_lt hD continuous_const
  have hQ (z : P) : quadraticMorseSquaredRadius (B z).1 < t + 2 * r ^ 2 ↔ z ∈ S := by
    rw [hRadius z]
    change _ ↔ D z < r
    rw [← sq_lt_sq₀ (hD₀ z) hr.le]
    constructor <;> intro h <;> linarith
  have hSChart (z : P) (hz : z ∈ S) : (B z).1 ∈ e.target :=
    hChart (quadraticMorseClosedRadius_subset_ball hr₀ hMax (show quadraticMorseSquaredRadius (B z).1 ≤ Rmax from ((hQ z).mpr hz).le.trans hR))
  let q := B p₀
  have hq : q.1 ∈ e.target := hSChart p₀ hp₀
  have hqp : f (e.symm q.1) = a := by
    rw [← hHeight _ (e.map_target hq), e.right_inv hq]
    exact q.2
  let p : {x // f x = a} := ⟨e.symm q.1, hqp⟩
  obtain ⟨T, hTS, hTT, hSm, hTi, hEval⟩ :=
    A.exists_chartLevelParametrization K e g he hei hHeight p q B hB O hO ψ hψ hInv
  have hST : S ⊆ T.source := fun z hz => hTS.symm ▸ hSChart z hz
  have hLT : L ⊆ T.target := by
    intro x hx
    rw [hTT]
    exact (hInside x.1 ((show ρ x.1 < t + 2 * r ^ 2 from hx).trans_le hR)).1
  have hImage : T.IsImage S L := by
    intro z hz
    have hTarget : (B z).1 ∈ e.target := by
      rw [hTS] at hz
      exact hz
    have hC : (T z).1 ∈ e.source := by
      have h := T.map_source hz
      rw [hTT] at h
      exact h
    have hCoord : e (T z).1 = (B z).1 := by rw [hEval z hz, e.right_inv hTarget]
    change ρ (T z).1 < t + 2 * r ^ 2 ↔ D z < r
    constructor
    · intro h
      have hE := (hInside (T z).1 (h.trans_le hR)).2
      rw [hCoord] at hE
      exact (hQ z).mp (hE ▸ h)
    · intro h
      have hRadius' := (hQ z).mpr h
      rw [hExact _ hC (by rw [hCoord]; exact hRadius'.le.trans hR), hCoord]
      exact hRadius'
  have hSO : IsOpen (T.source ∩ S) := T.open_source.inter hS
  let Q := hImage.restr hSO
  have hQS : Q.source = S := inter_eq_right.mpr hST
  have hQT : Q.target = L := inter_eq_right.mpr hLT
  exact ⟨Q, hQS, hQT, hSm.mono inter_subset_left, hTi.mono inter_subset_left,
    fun z hz => hEval z hz.1⟩

set_option maxHeartbeats 5600000 in
/-- The actual level at (c-t) has a lower handle chart with sphere
in the negative eigenspace and open disk in the positive eigenspace. -/
theorem exists_negativeMorseLevelPiece (A : RegularLevelAtlas (I := I) f (c - t) d)
    [FiniteDimensional ℝ F] {m : ℕ} [Fact (Module.finrank ℝ F = m + 1)]
    (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model (Coord I)) (Model (F × H)) ∞ e e.source)
    (hei : ContMDiffOn (Model (F × H)) (Model (Coord I)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    (ρ : M → ℝ) {Rmax r₀ r : ℝ} (ht : 0 < t) (hr₀ : 0 < r₀) (hr : 0 < r)
    (hMax : Rmax < r₀ ^ 2) (hR : t + 2 * r ^ 2 ≤ Rmax)
    (hChart : ball (0 : F × H) r₀ ⊆ e.target)
    (hExact : ∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ Rmax →
       ρ x = quadraticMorseSquaredRadius (e x))
    (hInside : ∀ x, ρ x < Rmax → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x))
    (p₀ : Sphere F) :
    letI := A.chartedSpace
    ∃ T : OpenPartialHomeomorph (Sphere F × H) {x // f x = c - t},
      T.source = univ ×ˢ ball (0 : H) r ∧ T.target = {x | ρ x.1 < t + 2 * r ^ 2} ∧
      ContMDiffOn ((𝓡 m).prod (Model H)) (Model (Coord (Fin d))) ∞ T T.source ∧
      ContMDiffOn (Model (Coord (Fin d))) ((𝓡 m).prod (Model H)) ∞ T.symm T.target ∧
      ∀ z ∈ T.source, (T z).1 = e.symm (negativeQuadraticMorseLevel t ht z).1 := by
  let N := negativeQuadraticMorseLevel (E := F) (V := H) t ht
  let B := N.trans (quadraticMorseShiftLevel c (-t))
  let g (z : F × H) := c + quadraticMorseFunction z
  change RegularLevelAtlas f (c + -t) d at A
  let := A.chartedSpace
  let O := quadraticMorseLowerDomain (E := F) (V := H)
  have hO (z : {z // g z = c + -t}) : z.1 ∈ O :=
    negativeQuadraticMorseLevel_mem_lowerDomain ht ((quadraticMorseShiftLevel c (-t)).symm z)
  obtain ⟨T, hTS, hTT, hSm, hInv, hE⟩ := exists_radialLevelPiece A ((𝓡 m).prod (Model H))
    e g he hei (fun x hx => (hHeight x hx).symm) ρ hr₀ hr hMax hR hChart hExact hInside
    B (negativeQuadraticMorseLevel_contMDiff t ht) O hO
    quadraticMorseLowerCoordinates quadraticMorseLowerCoordinates_contMDiff
    (fun z => quadraticMorseLowerCoordinates_inverse ht ((quadraticMorseShiftLevel c (-t)).symm z))
    (fun z => ‖z.2‖) continuous_snd.norm (fun _ => norm_nonneg _) (p₀, 0) (by simpa)
    (negativeQuadraticMorseLevel_radius t ht)
  refine ⟨T, hTS.trans ?_, hTT, hSm, hInv, hE⟩
  ext z
  simp [mem_ball, dist_zero_right]

set_option maxHeartbeats 5600000 in
/-- The actual level at (c+t) has an upper handle chart with open disk
in the negative eigenspace and sphere in the positive eigenspace. -/
theorem exists_positiveMorseLevelPiece (A : RegularLevelAtlas (I := I) f (c + t) d)
    [FiniteDimensional ℝ H] {n : ℕ} [Fact (Module.finrank ℝ H = n + 1)]
    (e : OpenPartialHomeomorph M (F × H))
    (he : ContMDiffOn (Model (Coord I)) (Model (F × H)) ∞ e e.source)
    (hei : ContMDiffOn (Model (F × H)) (Model (Coord I)) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, f x = c + quadraticMorseFunction (e x))
    (ρ : M → ℝ) {Rmax r₀ r : ℝ} (ht : 0 < t) (hr₀ : 0 < r₀) (hr : 0 < r)
    (hMax : Rmax < r₀ ^ 2) (hR : t + 2 * r ^ 2 ≤ Rmax)
    (hChart : ball (0 : F × H) r₀ ⊆ e.target)
    (hExact : ∀ x ∈ e.source, quadraticMorseSquaredRadius (e x) ≤ Rmax →
       ρ x = quadraticMorseSquaredRadius (e x))
    (hInside : ∀ x, ρ x < Rmax → x ∈ e.source ∧ ρ x = quadraticMorseSquaredRadius (e x))
    (q₀ : Sphere H) :
    letI := A.chartedSpace
    ∃ T : OpenPartialHomeomorph (F × Sphere H) {x // f x = c + t},
      T.source = ball (0 : F) r ×ˢ univ ∧ T.target = {x | ρ x.1 < t + 2 * r ^ 2} ∧
      ContMDiffOn ((Model F).prod (𝓡 n)) (Model (Coord (Fin d))) ∞ T T.source ∧
      ContMDiffOn (Model (Coord (Fin d))) ((Model F).prod (𝓡 n)) ∞ T.symm T.target ∧
      ∀ z ∈ T.source, (T z).1 = e.symm (positiveQuadraticMorseLevel t ht z).1 := by
  let N := positiveQuadraticMorseLevel (E := F) (V := H) t ht
  let B := N.trans (quadraticMorseShiftLevel c t)
  let g (z : F × H) := c + quadraticMorseFunction z
  let := A.chartedSpace
  let O := quadraticMorseUpperDomain (E := F) (V := H)
  have hO (z : {z // g z = c + t}) : z.1 ∈ O :=
    positiveQuadraticMorseLevel_mem_upperDomain ht ((quadraticMorseShiftLevel c t).symm z)
  obtain ⟨T, hTS, hTT, hSm, hInv, hE⟩ := exists_radialLevelPiece A ((Model F).prod (𝓡 n))
    e g he hei (fun x hx => (hHeight x hx).symm) ρ hr₀ hr hMax hR hChart hExact hInside
    B (positiveQuadraticMorseLevel_contMDiff t ht) O hO
    quadraticMorseUpperCoordinates quadraticMorseUpperCoordinates_contMDiff
    (fun z => quadraticMorseUpperCoordinates_inverse ht ((quadraticMorseShiftLevel c t).symm z))
    (fun z => ‖z.1‖) continuous_fst.norm (fun _ => norm_nonneg _) (0, q₀) (by simpa)
    (positiveQuadraticMorseLevel_radius t ht)
  refine ⟨T, hTS.trans ?_, hTT, hSm, hInv, hE⟩
  ext z
  simp [mem_ball, dist_zero_right]

end

end Uniruledness.AbelianCover
