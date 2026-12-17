import Uniruledness.AbelianCover.FullLowerHeightCollarRetraction
import Uniruledness.AbelianCover.MorseCriticalBandPSC
import Uniruledness.AbelianCover.SmoothProductCollarRestriction

/-! Compact height changes supported away from regular levels
preserve their marked collars and their intrinsic geometry. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

section Collar

variable {E F H K W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace W] [TopologicalSpace P] [ChartedSpace H W] [ChartedSpace K P]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {f g : W → ℝ} {a : ℝ}

/-- A collar can be restricted to avoid the compact image of
the height perturbation, with its central marking unchanged. -/
theorem HeightProductCollar.exists_of_eqOn_compl_preserving_lower_coverage
    (C : HeightProductCollar I J (P := P) f a) {S : Set W}
    (hS : IsCompact S) (hf : Continuous f) (hEq : EqOn g f Sᶜ)
    (haF : a ∉ f '' S) (haG : a ∉ g '' S) :
    ∃ D : HeightProductCollar I J (P := P) g a, (∀ p : P,
      (D.identify (p, ⟨a, D.level_mem⟩)).val = (C.identify (p, ⟨a, C.level_mem⟩)).val) ∧
      (C.CoversLowerSublevel → (∀ x ∈ S, a < f x) → (∀ x ∈ S, a < g x) → D.CoversLowerSublevel) := by
  let T : Opens ℝ := ⟨(C.interval : Set ℝ) ∩ (f '' S)ᶜ,
    C.interval.isOpen.inter (hS.image hf).isClosed.isOpen_compl⟩
  have hT : T ≤ C.interval := fun _ h => h.1
  have haT : a ∈ T := ⟨C.level_mem, haF⟩
  let B := restrictSmoothProductCollar C.identify T hT
  have hHeight (p : P × T) : f (B p).val = p.2.val := C.height_eq (p.1, Opens.inclusion hT p.2)
  have hNew (p : P × T) : g (B p).val = p.2.val := by
    refine (hEq ?_).trans (hHeight p)
    intro h
    exact p.2.property.2 ⟨(B p).val, h, hHeight p⟩
  have hCover (x : W) (hx : g x = a) : x ∈ restrictedSmoothProductCollarRegion C.identify T := by
    have hxS : x ∉ S := fun h => haG ⟨x, h, hx⟩
    have hxF : f x = a := (hEq hxS).symm.trans hx
    let y : C.region := ⟨x, C.covers_level x hxF⟩
    let p := C.identify.symm y
    have hp : C.identify p = y := C.identify.apply_symm_apply y
    have hpa : p.2.val = a := (C.height_eq p).symm.trans
      ((congrArg (fun z : C.region => f z.val) hp).trans hxF)
    refine ⟨y, ⟨p, ?_, hp⟩, rfl⟩
    change p.2.val ∈ T
    rw [hpa]
    exact haT
  refine ⟨⟨_, T, haT, B, hNew, hCover⟩, fun p => rfl, fun hC hF hG => ⟨?_, ?_⟩⟩
  · intro x hx
    have hxS : x ∉ S := fun hs => (hG x hs).not_ge hx
    have hxF : f x ≤ a := (hEq hxS).symm.trans_le hx
    let y : C.region := ⟨x, hC.1 x hxF⟩
    let p := C.identify.symm y
    have hp : C.identify p = y := C.identify.apply_symm_apply y
    have htime : p.2.val = f x :=
      (C.height_eq p).symm.trans (congrArg (fun z : C.region => f z.val) hp)
    refine ⟨y, ⟨p, ⟨p.2.property, ?_⟩, hp⟩, rfl⟩
    rintro ⟨z, hz, he⟩
    exact (hF z hz).not_ge (he.trans_le (htime.trans_le hxF))
  · intro t ht hta u hu
    exact ⟨hC.2 t ht.1 hta hu, fun ⟨x, hx, he⟩ => (hF x hx).not_ge (he.trans_le hu.2)⟩

/-- A collar can be restricted to avoid the compact image of
the height perturbation, with its central marking unchanged. -/
theorem HeightProductCollar.exists_of_eqOn_compl
    (C : HeightProductCollar I J (P := P) f a) {S : Set W}
    (hS : IsCompact S) (hf : Continuous f) (hEq : EqOn g f Sᶜ)
    (haF : a ∉ f '' S) (haG : a ∉ g '' S) :
    ∃ D : HeightProductCollar I J (P := P) g a, ∀ p : P,
      (D.identify (p, ⟨a, D.level_mem⟩)).val = (C.identify (p, ⟨a, C.level_mem⟩)).val := by
  obtain ⟨D, hD, _⟩ := C.exists_of_eqOn_compl_preserving_lower_coverage hS hf hEq haF haG
  exact ⟨D, hD⟩

end Collar

section ScalarCurvature

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {f g : M → ℝ} {a b : ℝ} {d : ℕ}

private abbrev J (k : Type) [Fintype k] := 𝓘(ℝ, k → ℝ)

/-- Two regular level atlases on the same subset have
diffeomorphic intrinsic smooth structures. -/
def RegularLevelAtlas.diffeomorphOfSameLevel
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g b d)
    (h : ∀ x, f x = a ↔ g x = b) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    {x // f x = a} ≃ₘ^∞⟮J (Fin d), J (Fin d)⟯ {x // g x = b} := by
  letI := A.chartedSpace
  letI := B.chartedSpace
  let F (x : {x // f x = a}) : {x // g x = b} := ⟨x.val, (h x.val).mp x.property⟩
  let G (x : {x // g x = b}) : {x // f x = a} := ⟨x.val, (h x.val).mpr x.property⟩
  exact {
    toFun := F
    invFun := G
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    contMDiff_toFun := (B.contMDiff_into_iff (J (Fin d)) F).mpr A.contMDiff_subtype_val
    contMDiff_invFun := (A.contMDiff_into_iff (J (Fin d)) G).mpr B.contMDiff_subtype_val }

/-- Positive scalar curvature passes between two regular
level atlases carried by the same subset. -/
theorem RegularLevelAtlas.psc_of_same_level
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) g b d)
    (h : ∀ x, f x = a ↔ g x = b) (hPSC : A.HasPositiveScalarCurvature) :
    B.HasPositiveScalarCurvature := by
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  let D := A.diffeomorphOfSameLevel B h
  obtain ⟨G, hG⟩ := hPSC
  exact ⟨diffeomorphPullbackRiemannianMetric (I := Fin d) D.symm G,
    fun x => diffeomorphPullbackRiemannianMetric_positive (I := Fin d) D.symm G x (hG (D.symm x))⟩

end ScalarCurvature

end

end Uniruledness.AbelianCover
