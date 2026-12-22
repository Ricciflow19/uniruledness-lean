import Uniruledness.AbelianCover.MorseTraceAngularCollar
import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph

/-! The product of a height interval and the original surgery cap
annulus reads in the same angular coordinates as the quadratic handle. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev I (m n : ℕ) := (J (ℝ × ℝ)).prod ((𝓡 m).prod (𝓡 n))
private abbrev K (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  (J ℝ).prod ((J E).prod (𝓡 n))

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m n : ℕ} [Fact (finrank ℝ E = m + 1)] [Fact (finrank ℝ V = n + 1)]

/-- The product of an open height interval with a radially
restricted surgery cap. -/
def morseTraceCapCollarRegion (l u a b : ℝ) : Opens (ℝ × (E × Sphere V)) :=
  ⟨{z | z.1 ∈ Ioo l u ∧ ‖z.2.1‖ ∈ Ioo a b},
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd).norm)⟩

set_option maxHeartbeats 11800000 in
/-- On the product collar of the cap, the normal disk coordinate is
the scalar radius times its unit direction. -/
def morseTraceCapCollarDiffeomorph (p₀ : Sphere E) {l u a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (morseTraceRadialStrip l u (Real.log a) (Real.log b) × (Sphere E × Sphere V))
      ≃ₘ^∞⟮I m n, K E n⟯ morseTraceCapCollarRegion (E := E) (V := V) l u a b := by
  let U := morseTraceRadialStrip l u (Real.log a) (Real.log b)
  let S := U × (Sphere E × Sphere V)
  let T := morseTraceCapCollarRegion (E := E) (V := V) l u a b
  let A := logarithmicPolarHomeomorph p₀
  have hN (z : T) : z.val.2.1 ∈ A.target :=
    by simpa [A] using (norm_pos_iff.mp (ha.trans z.property.2.1))
  let f (x : S) : ℝ × (E × Sphere V) := (x.1.val.1, A (x.1.val.2, x.2.1), x.2.2)
  let g₀ (z : T) := A.symm z.val.2.1
  have hF (x : S) : f x ∈ T := by
    refine ⟨x.1.property.1, ?_⟩
    change ‖A (x.1.val.2, x.2.1)‖ ∈ Ioo a b
    rw [norm_logarithmicPolarHomeomorph]
    exact ⟨(Real.log_lt_iff_lt_exp ha).mp x.1.property.2.1,
      (Real.lt_log_iff_exp_lt (ha.trans hab)).mp x.1.property.2.2⟩
  have hG (z : T) : (z.val.1, (g₀ z).1) ∈ U := by
    refine ⟨z.property.1, ?_⟩
    change Real.log ‖z.val.2.1‖ ∈ Ioo (Real.log a) (Real.log b)
    exact ⟨Real.log_lt_log ha z.property.2.1,
      Real.log_lt_log (ha.trans z.property.2.1) z.property.2.2⟩
  let F (x : S) : T := ⟨f x, hF x⟩
  let G (z : T) : S := (⟨(z.val.1, (g₀ z).1), hG z⟩, (g₀ z).2, z.val.2.2)
  refine
    { toFun := F
      invFun := G
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro x
    have h := A.left_inv (show (x.1.val.2, x.2.1) ∈ A.source from mem_univ _)
    have h₁ : (g₀ (F x)).1 = x.1.val.2 := congrArg Prod.fst h
    have h₂ : (g₀ (F x)).2 = x.2.1 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (Prod.ext rfl h₁)) (Prod.ext h₂ rfl)
  · intro z
    apply Subtype.ext
    change (z.val.1, A (A.symm z.val.2.1), z.val.2.2) = z.val
    exact Prod.ext rfl (Prod.ext (A.right_inv (hN z)) rfl)
  · have hR : ContMDiff (I m n) (J (ℝ × ℝ)) ∞ (fun x : S => x.1.val) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have hHeight : ContMDiff (I m n) (J ℝ) ∞ (fun x : S => x.1.val.1) :=
      contDiff_fst.contMDiff.comp hR
    have hAngle : ContMDiff (I m n) ((𝓡 m).prod (𝓡 n)) ∞ (Prod.snd : S → Sphere E × Sphere V) :=
      contMDiff_snd
    have hp : ContMDiff (I m n) ((J ℝ).prod (𝓡 m)) ∞ (fun x : S => (x.1.val.2, x.2.1)) :=
      (contDiff_snd.contMDiff.comp hR).prodMk (contMDiff_fst.comp hAngle)
    have hq : ContMDiff (I m n) (𝓡 n) ∞ (fun x : S => x.2.2) := contMDiff_snd.comp hAngle
    exact (ContMDiff.subtypeVal_comp_iff T _).mp
      (hHeight.prodMk (((logarithmicPolarHomeomorph_contMDiff p₀).comp hp).prodMk hq))
  · have hVal : ContMDiff (K E n) (K E n) ∞ (Subtype.val : T → ℝ × (E × Sphere V)) :=
      contMDiff_subtype_val
    have ht : ContMDiff (K E n) (J ℝ) ∞ (fun z : T => z.val.1) := contMDiff_fst.comp hVal
    have hPair : ContMDiff (K E n) ((J E).prod (𝓡 n)) ∞ (fun z : T => z.val.2) :=
      contMDiff_snd.comp hVal
    have hvec : ContMDiff (K E n) (J E) ∞ (fun z : T => z.val.2.1) := contMDiff_fst.comp hPair
    have hPolar : ContMDiff (K E n) ((J ℝ).prod (𝓡 m)) ∞ g₀ :=
      (logarithmicPolarHomeomorph_symm_contMDiffOn p₀).comp_contMDiff hvec hN
    have hRadius : ContMDiff (K E n) (J ℝ) ∞ (fun z : T => (g₀ z).1) := contMDiff_fst.comp hPolar
    have hp : ContMDiff (K E n) (𝓡 m) ∞ (fun z : T => (g₀ z).2) := contMDiff_snd.comp hPolar
    have hq : ContMDiff (K E n) (𝓡 n) ∞ (fun z : T => z.val.2.2) := contMDiff_snd.comp hPair
    exact ((ContMDiff.subtypeVal_comp_iff U _).mp (ht.prodMk_space hRadius)).prodMk (hp.prodMk hq)

/-- Moving along the local trace collar preserves height, the
logarithmic radius and both angular coordinates. -/
def morseTraceHandleCollarDiffeomorph (p₀ : Sphere E) {τ l u a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2) :
    morseTraceCapCollarRegion (E := E) (V := V) l u a b ≃ₘ^∞⟮K E n, J (E × V)⟯
      morseTraceAngularRegion (E := E) (V := V) l u (τ + 2 * a ^ 2) (τ + 2 * b ^ 2) :=
  let D := morseTraceCapCollarDiffeomorph (V := V) (m := m) (n := n) p₀ (l := l) (u := u) ha hab
  let L := (morseTraceRadialStripDiffeomorph τ l u ha hab).prodCongr
    (Diffeomorph.refl ((𝓡 m).prod (𝓡 n)) (Sphere E × Sphere V) ∞)
  (D.symm.trans L).trans (morseTraceAngularCollarDiffeomorph (m := m) (n := n) hl hu)

set_option maxHeartbeats 5800000 in
omit [FiniteDimensional ℝ V] in
/-- The handle collar has exactly the product height and prescribed
total squared radius. -/
theorem morseTraceHandleCollarDiffeomorph_height_radius
    (p₀ : Sphere E) {τ l u a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2)
    (z : morseTraceCapCollarRegion (E := E) (V := V) l u a b) :
    let y := (morseTraceHandleCollarDiffeomorph (m := m) (n := n) p₀ ha hab hl hu z).val
    quadraticMorseFunction y = z.val.1 ∧ quadraticMorseSquaredRadius y = τ + 2 * ‖z.val.2.1‖ ^ 2 := by
  let D := morseTraceCapCollarDiffeomorph (V := V) (m := m) (n := n) p₀ (l := l) (u := u) ha hab
  let L := (morseTraceRadialStripDiffeomorph τ l u ha hab).prodCongr
    (Diffeomorph.refl ((𝓡 m).prod (𝓡 n)) (Sphere E × Sphere V) ∞)
  let v := L (D.symm z)
  have hh₀ : v.1.val.1 = z.val.1 := rfl
  have hr₀ : v.1.val.2 = τ + 2 * Real.exp (Real.log ‖z.val.2.1‖) ^ 2 := rfl
  have hr : v.1.val.2 = τ + 2 * ‖z.val.2.1‖ ^ 2 := by
    rw [hr₀, Real.exp_log (ha.trans z.property.2.1)]
  have hI : |v.1.val.1| < v.1.val.2 :=
    (abs_lt.mpr ⟨hl.trans_lt v.1.property.1.1, v.1.property.1.2.trans_le hu⟩).trans v.1.property.2.1
  change quadraticMorseFunction (morseTraceAngularCollarDiffeomorph (m := m) (n := n) hl hu v).val = _ ∧ _
  rw [morseTraceAngularCollarDiffeomorph_apply]
  have h := quadraticMorseCollarPath_height_radius v.1.val.2 v.2.1 v.2.2 hI
  exact ⟨h.2.1.trans hh₀, h.2.2.trans hr⟩

set_option maxHeartbeats 7600000 in
omit [FiniteDimensional ℝ V] in
/-- At the two distinguished heights, the trace collar agrees with
the original upper cap and the lower framed disk coordinates. -/
theorem morseTraceHandleCollarDiffeomorph_at_levels
    (p₀ : Sphere E) {τ l u a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b)
    (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2)
    (z : morseTraceCapCollarRegion (E := E) (V := V) l u a b) :
    let y := (morseTraceHandleCollarDiffeomorph (m := m) (n := n) p₀ ha hab hl hu z).val
    (z.val.1 = τ → y = (positiveQuadraticMorseLevel τ hτ z.val.2).val) ∧
    (z.val.1 = -τ → y = (negativeQuadraticMorseLevel τ hτ
      (((logarithmicPolarHomeomorph p₀).symm z.val.2.1).2, ‖z.val.2.1‖ • z.val.2.2.val)).val) := by
  let D := morseTraceCapCollarDiffeomorph (V := V) (m := m) (n := n) p₀ (l := l) (u := u) ha hab
  let L := (morseTraceRadialStripDiffeomorph τ l u ha hab).prodCongr
    (Diffeomorph.refl ((𝓡 m).prod (𝓡 n)) (Sphere E × Sphere V) ∞)
  let v := L (D.symm z)
  have hh : v.1.val.1 = z.val.1 := rfl
  have hr : 0 < ‖z.val.2.1‖ := ha.trans z.property.2.1
  have hR₀ : v.1.val.2 = τ + 2 * Real.exp (Real.log ‖z.val.2.1‖) ^ 2 := rfl
  have hR : v.1.val.2 = τ + 2 * ‖z.val.2.1‖ ^ 2 := by rw [hR₀, Real.exp_log hr]
  have hp : v.2.1 = ((logarithmicPolarHomeomorph p₀).symm z.val.2.1).2 := rfl
  have hq : v.2.2 = z.val.2.2 := rfl
  have hP : ‖z.val.2.1‖ • v.2.1.val = z.val.2.1 := by
    have hN : z.val.2.1 ∈ (logarithmicPolarHomeomorph p₀).target := by
      simpa using norm_pos_iff.mp hr
    have h := (logarithmicPolarHomeomorph p₀).right_inv hN
    change Real.exp (Real.log ‖z.val.2.1‖) • v.2.1.val = z.val.2.1 at h
    rwa [Real.exp_log hr] at h
  have hy : (morseTraceHandleCollarDiffeomorph (m := m) (n := n) p₀ ha hab hl hu z).val =
      quadraticMorseCollarPath v.1.val.2 v.2.1 v.2.2 v.1.val.1 :=
    morseTraceAngularCollarDiffeomorph_apply hl hu v
  constructor
  · intro hz
    rw [hy, hh, hz, hR, quadraticMorseCollarPath_positive hτ hr, hP, hq]
  · intro hz
    rw [hy, hh, hz, hR, quadraticMorseCollarPath_negative hτ hr, hp, hq]

end

end Uniruledness.AbelianCover
