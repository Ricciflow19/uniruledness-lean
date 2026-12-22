import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# The compact Hausdorff quotient of a topological involution
-/

namespace Uniruledness.AbelianCover

open Set Topology Function

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Two points lie in the same orbit of an involution exactly when they
coincide or one is the image of the other. -/
def involutionOrbitSetoid (σ : X → X) (hσ : Involutive σ) : Setoid X where
  r x y := y = x ∨ y = σ x
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, hσ])
    · intro x y z h₁ h₂
      rcases h₁ with rfl | rfl
      · exact h₂
      · rcases h₂ with rfl | h₂
        · exact Or.inr rfl
        · exact Or.inl (h₂.trans (hσ x))

/-- The orbit space with the ordinary quotient topology. -/
abbrev InvolutionOrbitSpace (σ : X → X) (hσ : Involutive σ) := Quotient (involutionOrbitSetoid σ hσ)

/-- The projection to the involution's orbit space. -/
def involutionOrbitMap (σ : X → X) (hσ : Involutive σ) : X → InvolutionOrbitSpace σ hσ := Quotient.mk' (s := involutionOrbitSetoid σ hσ)

theorem involutionOrbitMap_eq_iff (σ : X → X) (hσ : Involutive σ) (x y : X) :
    involutionOrbitMap σ hσ x = involutionOrbitMap σ hσ y ↔ y = x ∨ y = σ x := Quotient.eq

theorem involutionOrbitMap_isQuotientMap (σ : X → X) (hσ : Involutive σ) :
    IsQuotientMap (involutionOrbitMap σ hσ) := isQuotientMap_quotient_mk'

theorem involutionOrbitMap_continuous (σ : X → X) (hσ : Involutive σ) :
    Continuous (involutionOrbitMap σ hσ) := (involutionOrbitMap_isQuotientMap σ hσ).continuous

theorem involutionOrbitMap_surjective (σ : X → X) (hσ : Involutive σ) :
    Surjective (involutionOrbitMap σ hσ) := (involutionOrbitMap_isQuotientMap σ hσ).surjective

@[simp] theorem involutionOrbitMap_involution (σ : X → X) (hσ : Involutive σ) (x : X) :
    involutionOrbitMap σ hσ (σ x) = involutionOrbitMap σ hσ x :=
  (involutionOrbitMap_eq_iff σ hσ x (σ x)).mpr (Or.inr rfl) |>.symm

/-- Saturation of a subset consists of it and its other translate. -/
theorem involutionOrbitMap_preimage_image (σ : X → X) (hσ : Involutive σ) (U : Set X) :
    (involutionOrbitMap σ hσ) ⁻¹' ((involutionOrbitMap σ hσ) '' U) = U ∪ σ ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (involutionOrbitMap_eq_iff σ hσ y x).mp hxy with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr (show σ (σ y) ∈ U from (hσ y).symm ▸ hy)
  · intro h
    rcases h with hx | hx
    · exact ⟨x, hx, rfl⟩
    · exact ⟨σ x, hx, involutionOrbitMap_involution σ hσ x⟩

/-- Projection by a continuous involution is open, whether or not there are fixed points. -/
theorem involutionOrbitMap_isOpenMap (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ) :
    IsOpenMap (involutionOrbitMap σ hσ) := by
  intro U hU
  apply isClosed_compl_iff.mp
  apply ((isQuotientMap_iff_isClosed.mp (involutionOrbitMap_isQuotientMap σ hσ)).2 _).mpr
  rw [preimage_compl, involutionOrbitMap_preimage_image]
  exact (hU.union (hU.preimage hCont)).isClosed_compl

/-- The orbit space of a compact space is compact. -/
theorem involutionOrbitSpace_compactSpace [CompactSpace X] (σ : X → X) (hσ : Involutive σ) :
    CompactSpace (InvolutionOrbitSpace σ hσ) :=
  (involutionOrbitMap_surjective σ hσ).compactSpace (involutionOrbitMap_continuous σ hσ)

/-- The orbit space of a continuous involution of a Hausdorff space is Hausdorff. -/
theorem involutionOrbitSpace_t2Space [T2Space X] (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ) :
    T2Space (InvolutionOrbitSpace σ hσ) := by
  let q := involutionOrbitMap σ hσ
  have hO := involutionOrbitMap_isOpenMap σ hσ hCont
  have hC := involutionOrbitMap_continuous σ hσ
  have hS := involutionOrbitMap_surjective σ hσ
  have hQ : IsQuotientMap (Prod.map q q) := (hO.prodMap hO).isQuotientMap (hC.prodMap hC) (hS.prodMap hS)
  apply t2_iff_isClosed_diagonal.mpr
  apply ((isQuotientMap_iff_isClosed.mp hQ).2 _).mpr
  have h : (Prod.map q q) ⁻¹' diagonal (InvolutionOrbitSpace σ hσ) =
      diagonal X ∪ {p : X × X | p.2 = σ p.1} := by
    ext p
    change q p.1 = q p.2 ↔ p.1 = p.2 ∨ p.2 = σ p.1
    rw [involutionOrbitMap_eq_iff, eq_comm (a := p.2) (b := p.1)]
  rw [h]
  exact isClosed_diagonal.union (isClosed_eq continuous_snd (hCont.comp continuous_fst))

/-- Near a nonfixed point one can choose an open neighborhood disjoint from its other sheet. -/
theorem involution_exists_disjoint_open [T2Space X] (σ : X → X) (hCont : Continuous σ)
    (x : X) (hFree : σ x ≠ x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Disjoint U (σ ⁻¹' U) := by
  obtain ⟨A, B, hA, hB, hx, hσx, hAB⟩ := t2_separation hFree.symm
  refine ⟨A ∩ σ ⁻¹' B, hA.inter (hB.preimage hCont), ⟨hx, hσx⟩, ?_⟩
  rw [Set.disjoint_left]
  intro y hy hz
  exact Set.disjoint_left.mp hAB hz.1 hy.2

/-- Projection restricted to an open subset disjoint from its other sheet is an open embedding. -/
theorem involutionOrbitMap_openEmbedding_of_disjoint (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ)
    (U : Set X) (hU : IsOpen U) (hDisj : Disjoint U (σ ⁻¹' U)) :
    IsOpenEmbedding (U.domRestrict (involutionOrbitMap σ hσ)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (involutionOrbitMap_continuous σ hσ).comp continuous_subtype_val
  · intro x y h
    rcases (involutionOrbitMap_eq_iff σ hσ x.val y.val).mp h with h | h
    · exact Subtype.ext h.symm
    · have hY : σ x.val ∈ U := h ▸ y.property
      exact (Set.disjoint_left.mp hDisj x.property hY).elim
  · exact (involutionOrbitMap_isOpenMap σ hσ hCont).restrict hU

/-- Each nonfixed orbit has an ordinary open sheet projecting homeomorphically onto an open subset of the quotient. -/
theorem involution_exists_open_sheet [T2Space X] (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ)
    (x : X) (hFree : σ x ≠ x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Disjoint U (σ ⁻¹' U) ∧
      IsOpenEmbedding (U.domRestrict (involutionOrbitMap σ hσ)) := by
  obtain ⟨U, hU, hx, hDisj⟩ := involution_exists_disjoint_open σ hCont x hFree
  exact ⟨U, hU, hx, hDisj, involutionOrbitMap_openEmbedding_of_disjoint σ hσ hCont U hU hDisj⟩

end

end Uniruledness.AbelianCover
