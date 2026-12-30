import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.PeelSteps
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Height-Ordered Peeling Engine on Actual Circuits

`LocalCert s φ F γ` is the hypothesis of the master peeling theorem: a subset mutual-information
inequality for the effective channel of the gate `φ` with fresh coordinates `F`, of total weight at
most `1` and weighted cost at most `γ`. `peel_induction` is the well-founded induction behind all
the converses and `step_A` is the merge-or-fresh trichotomy (Rules `E₁`, `E₂`, `E₃`).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Local certificate: `I(X; T_φ^{(F)}(U)) ≤ ∑_S α_S I(X; U_S)` for all joint laws, with
`∑ α_S ≤ 1` and `∑ α_S (|S ∩ F| + η₂ |S \ F|) ≤ γ`. -/
def LocalCert {K : ℕ} (s : NoiseSplit) (φ : (Fin K → Bool) → Bool) (F : Finset (Fin K)) (γ : ℝ) :
    Prop :=
  ∃ α : Finset (Fin K) → ℝ, (∀ S, 0 ≤ α S) ∧ ∑ S, α S ≤ 1 ∧
    ∑ S, α S * (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ)) ≤ γ ∧
    FamilySdpi (effectiveGateChannel φ F s.d₁ s.d₂ s.h10 s.h11' s.h20 s.h21') α
      (fun S => restrictTuple (U := fun _ : Fin K => Bool) S)

/-- The successor state of the fresh rule on branch `S`. -/
def freshSt {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G) (v : Fin G)
    (F S : Finset (Fin K)) : FrontierState n G :=
  ⟨σ.A.erase v ∪ gateParentsOn C v (S ∩ F), σ.B ∪ gateParentsOn C v (S \ F),
    σ.I ∪ primParentsOn C v (S \ F)⟩

section Steps

variable {n K G : ℕ} {s : NoiseSplit} {C : BoolCircuit n K G} {x : Fin n → Bool} {m C₀ : ℝ}
  {E : FrontierState n G → ℝ} {b : ℕ} {σ : FrontierState n G} {v : Fin G}

lemma parent_properAnc {g : Fin G} {j : Fin K} (h : pw C v j = gw g) : ProperAnc C g v :=
  Relation.TransGen.single (isDirect_iff.mpr ⟨j, h⟩)

lemma freshSt_inv (hI : FrontierInv C σ) (hv : v ∈ σ.A) {F : Finset (Fin K)} {u : Fin K → Fin G}
    (hF : FreshSlots C σ v F u) (S : Finset (Fin K)) : FrontierInv C (freshSt C σ v F S) := by
  have hvU : v ∈ σ.A ∪ σ.B := Finset.mem_union_left _ hv
  have hu : ∀ {g S'}, S' ⊆ F → g ∈ gateParentsOn C v S' → ∃ j ∈ F, g = u j := by
    intro g S' hS' hg
    obtain ⟨j, hj, hw⟩ := mem_gateParentsOn.mp hg
    exact ⟨j, hS' hj, gw_inj (hw.symm.trans (hF.wire j (hS' hj)))⟩
  have hSF : S ∩ F ⊆ F := Finset.inter_subset_right
  constructor
  · unfold freshSt; dsimp only
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hI.1, ?_⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro a ha hg
      obtain ⟨j, -, hw⟩ := mem_gateParentsOn.mp hg
      exact hI.2 a (Finset.mem_of_mem_erase ha) v hvU (parent_properAnc hw)
    · rw [Finset.disjoint_left]; intro a ha hg
      obtain ⟨j, hj, rfl⟩ := hu hSF ha
      exact hF.notB j hj hg
    · rw [Finset.disjoint_left]; intro a ha hg
      obtain ⟨j, hj, rfl⟩ := hu hSF ha
      obtain ⟨j', hj', hw⟩ := mem_gateParentsOn.mp hg
      exact hF.noOther j hj j' (Finset.mem_sdiff.mp hj').2 (hw ▸ ancW_gate.mpr (Or.inl rfl))
  · intro a ha b' hb' hanc
    unfold freshSt at ha hb'; dsimp only at ha hb'
    rcases Finset.mem_union.mp ha with ha | ha
    · have haA := Finset.mem_of_mem_erase ha
      have key : ∀ g j, pw C v j = gw g → ¬ ProperAnc C a g := fun g j hw h =>
        hI.2 a haA v hvU (Relation.TransGen.trans h (parent_properAnc hw))
      rcases Finset.mem_union.mp hb' with h | h <;> rcases Finset.mem_union.mp h with h | h
      · exact hI.2 a haA b' (Finset.mem_union_left _ (Finset.mem_of_mem_erase h)) hanc
      · obtain ⟨j, -, hw⟩ := mem_gateParentsOn.mp h; exact key _ j hw hanc
      · exact hI.2 a haA b' (Finset.mem_union_right _ h) hanc
      · obtain ⟨j, -, hw⟩ := mem_gateParentsOn.mp h; exact key _ j hw hanc
    · obtain ⟨j, hj, rfl⟩ := hu hSF ha
      rcases Finset.mem_union.mp hb' with h | h <;> rcases Finset.mem_union.mp h with h | h
      · exact hF.noDesc j hj b' (Finset.mem_union_left _ h) hanc
      · obtain ⟨j', hj', rfl⟩ := hu hSF h; exact hF.noSib j hj j' hj' hanc
      · exact hF.noDesc j hj b' (Finset.mem_union_right _ h) hanc
      · obtain ⟨j', hj', hw⟩ := mem_gateParentsOn.mp h
        exact hF.noOther j hj j' (Finset.mem_sdiff.mp hj').2 (hw ▸ ancW_gate.mpr (Or.inr hanc))

lemma freshSt_mu (hb : 2 * K < b) (hv : v ∈ σ.A) (F S : Finset (Fin K)) :
    mu b (freshSt C σ v F S) < mu b σ := by
  refine mu_lt_of_replace hb hv (gateParentsOn C v (S ∩ F)) (gateParentsOn C v (S \ F))
    (fun g hg => by obtain ⟨j, -, hj⟩ := mem_gateParentsOn.mp hg; exact parent_lt hj)
    (fun g hg => by obtain ⟨j, -, hj⟩ := mem_gateParentsOn.mp hg; exact parent_lt hj)
    ?_ (Finset.Subset.refl _) (Finset.Subset.refl _)
  have h1 := card_gateParentsOn_add_primParentsOn_le C v (S ∩ F)
  have h2 := card_gateParentsOn_add_primParentsOn_le C v (S \ F)
  have h3 : (S ∩ F).card + (S \ F).card = S.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter S F
  have h4 : S.card ≤ K := by simpa using Finset.card_le_univ S
  omega

lemma freshSt_cone (hv : v ∈ σ.A) (F S : Finset (Fin K)) :
    ∀ g, InCone C (freshSt C σ v F S) g → InCone C σ g := by
  refine inCone_of_parents (fun w hw => ?_)
  have key : ∀ S', w ∈ gateParentsOn C v S' → InCone C σ w := fun S' h => by
    obtain ⟨j, -, hj⟩ := mem_gateParentsOn.mp h
    exact ⟨v, Finset.mem_union_left _ hv, Or.inr (parent_properAnc hj)⟩
  unfold freshSt at hw; dsimp only at hw
  rcases Finset.mem_union.mp hw with h | h <;> rcases Finset.mem_union.mp h with h | h
  · exact ⟨w, Finset.mem_union_left _ (Finset.mem_of_mem_erase h), Or.inl rfl⟩
  · exact key _ h
  · exact ⟨w, Finset.mem_union_right _ h, Or.inl rfl⟩
  · exact key _ h

lemma freshSt_pot (hm : 1 ≤ m) (hv : v ∈ σ.A) (F S : Finset (Fin K)) :
    pot s m (freshSt C σ v F S) ≤
      pot s m σ - 1 + (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ)) := by
  have h1 := card_gateParentsOn_add_primParentsOn_le C v (S ∩ F)
  have h2 := card_gateParentsOn_add_primParentsOn_le C v (S \ F)
  have a1 : (((σ.A.erase v ∪ gateParentsOn C v (S ∩ F)).card : ℕ) : ℝ) ≤
      (σ.A.card : ℝ) - 1 + ((S ∩ F).card : ℝ) := by
    rw [← card_erase_real hv]
    exact_mod_cast (Finset.card_union_le _ _).trans (by omega)
  have a2 : ((σ.B ∪ gateParentsOn C v (S \ F)).card : ℝ) ≤
      (σ.B.card : ℝ) + ((gateParentsOn C v (S \ F)).card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  have a3 : ((σ.I ∪ primParentsOn C v (S \ F)).card : ℝ) ≤
      (σ.I.card : ℝ) + ((primParentsOn C v (S \ F)).card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  have a4 : ((gateParentsOn C v (S \ F)).card : ℝ) + ((primParentsOn C v (S \ F)).card : ℝ) ≤
      ((S \ F).card : ℝ) := by exact_mod_cast h2
  have hη := s.η₂_nonneg
  have hdiv : s.η₂ / m ≤ s.η₂ := div_le_self hη hm
  have hdiv0 : 0 ≤ s.η₂ / m := div_nonneg hη (by linarith)
  have hp : (0 : ℝ) ≤ ((primParentsOn C v (S \ F)).card : ℝ) := Nat.cast_nonneg _
  unfold pot freshSt; dsimp only
  have b2 := mul_le_mul_of_nonneg_left a2 hη
  have b3 := mul_le_mul_of_nonneg_left a3 hdiv0
  have b4 := mul_le_mul_of_nonneg_left a4 hη
  have b5 := mul_le_mul_of_nonneg_right hdiv hp
  nlinarith

/-- **Rule `E₂`.** Fresh-parent step with an explicit saving `1 - γ`. -/
lemma step_fresh {γ : ℝ} (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    {F : Finset (Fin K)} {u : Fin K → Fin G} (hF : FreshSlots C σ v F u)
    (hcert : LocalCert s (C.gateFn v) F γ) :
    tM s C x σ ≤ C₀ * (pot s m σ - 1 + γ + E σ) := by
  obtain ⟨α, hα, hα1, hcost, hsdpi⟩ := hcert
  have hvB : v ∉ σ.B := Finset.disjoint_left.mp hI.1 hv
  have h := tM_fresh s C x hv hvB htop.max F ∅ u hF (fun _ _ => Finset.notMem_empty _)
    (fun j hj => absurd hj (Finset.notMem_empty j)) α hα (fun c => by simpa using hsdpi)
  have hd : tM s C x (dropSt σ v) ≤ C₀ * (pot s m σ - 1 + E σ) := by
    have h1 := IH _ (dropSt_mu hb hv) (frontierInv_peel_A_bsc C hI htop hv rfl).1
    rw [pot_drop s m hv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [hE _ _ (dropSt_cone (C := C) (σ := σ) (v := v))]) hC₀)
  have hS : ∀ S, tM s C x (freshSt C σ v F S) ≤
      C₀ * (pot s m σ - 1 + (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ)) + E σ) := fun S =>
    (IH _ (freshSt_mu hb hv F S) (freshSt_inv hI hv hF S)).trans
      (mul_le_mul_of_nonneg_left (by
        linarith [hE _ _ (freshSt_cone (C := C) hv F S), freshSt_pot (s := s) (C := C) hm hv F S]) hC₀)
  calc _ ≤ _ := h
    _ ≤ (1 - ∑ S, α S) * (C₀ * (pot s m σ - 1 + E σ)) + ∑ S, α S *
        (C₀ * (pot s m σ - 1 + (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ)) + E σ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hd (by linarith))
          (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hS S) (hα S))
    _ = C₀ * (pot s m σ - 1 + E σ) +
        C₀ * ∑ S, α S * (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ)) := by
        have : ∀ S, α S * (C₀ * (pot s m σ - 1 + (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ)) + E σ)) =
            α S * (C₀ * (pot s m σ - 1 + E σ)) +
              C₀ * (α S * (((S ∩ F).card : ℝ) + s.η₂ * ((S \ F).card : ℝ))) := fun S => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C₀ * (pot s m σ - 1 + E σ) + C₀ * γ := by
        linarith [mul_le_mul_of_nonneg_left hcost hC₀]
    _ = _ := by ring

/-- Opening a top gate, with explicit cost `c` for its new wires. -/
lemma step_open' {c : ℝ} (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b) (hI : FrontierInv C σ)
    (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hc : s.η₂ * ((gateParents C v \ σ.B).card : ℝ) +
      s.η₂ / m * ((primParents C v \ σ.I).card : ℝ) ≤ c) :
    tM s C x σ ≤ C₀ * (pot s m σ - 1 + s.η₁ * c + E σ) := by
  have hvB : v ∉ σ.B := Finset.disjoint_left.mp hI.1 hv
  obtain ⟨i1, -, i2, -⟩ := frontierInv_peel_A_bsc C hI htop hv rfl
  have h1 := IH (dropSt σ v) (dropSt_mu hb hv) i1
  have h2 := IH (openSt C σ v) (openSt_mu hb hv) i2
  have h := tM_open s C x hv hvB htop.max
  have e1 := hE _ _ (dropSt_cone (C := C) (σ := σ) (v := v))
  have e2 := hE _ _ (openSt_cone (C := C) hv)
  rw [pot_drop s m hv] at h1; rw [pot_open s m C hv] at h2
  have hη := s.η₁_nonneg; have hη' := s.η₁_le_one
  have h1' : tM s C x (dropSt σ v) ≤ C₀ * (pot s m σ - 1 + E σ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  have h2' : tM s C x (openSt C σ v) ≤ C₀ * (pot s m σ - 1 + c + E σ) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  calc _ ≤ _ := h
    _ ≤ (1 - s.η₁) * (C₀ * (pot s m σ - 1 + E σ)) + s.η₁ * (C₀ * (pot s m σ - 1 + c + E σ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1' (by linarith)) (mul_le_mul_of_nonneg_left h2' hη)
    _ = _ := by ring

/-- Rule `E₁` with its saving `1 - (K - 1) η`. -/
lemma step_E1' (hK : 1 ≤ K) (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hs : SlotSaved C σ v) :
    tM s C x σ ≤ C₀ * (pot s m σ - 1 + ((K : ℝ) - 1) * (s.η₁ * s.η₂) + E σ) := by
  have hcard := new_card_le_of_saved C σ v hs
  have hc : ((gateParents C v \ σ.B).card : ℝ) + ((primParents C v \ σ.I).card : ℝ) ≤ (K : ℝ) - 1 := by
    have : (((gateParents C v \ σ.B).card + (primParents C v \ σ.I).card : ℕ) : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Nat.cast_sub hK] at this; push_cast at this; linarith
  have hη2 := s.η₂_nonneg
  have hdiv : s.η₂ / m ≤ s.η₂ := div_le_self hη2 hm
  have hp : (0 : ℝ) ≤ ((primParents C v \ σ.I).card : ℝ) := Nat.cast_nonneg _
  have h := step_open' (c := s.η₂ * ((K : ℝ) - 1)) hC₀ hE hb hI hv htop IH (by
    have a := mul_le_mul_of_nonneg_right hdiv hp
    have b' := mul_le_mul_of_nonneg_left hc hη2
    linarith)
  refine h.trans (le_of_eq ?_); ring

lemma BelowBound.mono {τ : FrontierState n G} (IH : BelowBound s C x m C₀ E b σ)
    (h : mu b τ < mu b σ) : BelowBound s C x m C₀ E b τ := fun ρ hρ hI => IH ρ (hρ.trans h) hI

/-- **Rule `E₃`.** Two top gates `v, w ∈ A` sharing a gate parent. -/
lemma step_shared (hK : 1 ≤ K) (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v) (IH : BelowBound s C x m C₀ E b σ)
    (hE3 : (K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁ ≤ 1 + s.η₁)
    {w : Fin G} (hw : w ∈ σ.A) (hwv : w ≠ v) (hwH : gateHeight C w = gateHeight C v)
    {g : Fin G} {j j' : Fin K} (hgv : pw C v j = gw g) (hgw : pw C w j' = gw g) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  have hvB : v ∉ σ.B := Finset.disjoint_left.mp hI.1 hv
  obtain ⟨i1, -, i2, t2⟩ := frontierInv_peel_A_bsc C hI htop hv rfl
  have h1 := IH (dropSt σ v) (dropSt_mu hb hv) i1
  have hwA : w ∈ (openSt C σ v).A := Finset.mem_erase.mpr ⟨hwv, hw⟩
  have h2 := step_E1' (s := s) (x := x) (m := m) (C₀ := C₀) (E := E) (b := b) hK hm hC₀ hE hb
    (σ := openSt C σ v) i2 hwA (by unfold IsTop; rw [hwH]; exact t2)
    (IH.mono (openSt_mu hb hv))
    (Or.inr ⟨j', Or.inl ⟨g, Finset.mem_union_right _ (mem_gateParents.mpr ⟨j, hgv⟩), hgw⟩⟩)
  have h := tM_open s C x hv hvB htop.max
  have e1 := hE _ _ (dropSt_cone (C := C) (σ := σ) (v := v))
  have e2 := hE _ _ (openSt_cone (C := C) hv)
  rw [pot_drop s m hv] at h1; rw [pot_open s m C hv] at h2
  have hc := open_cost_le (s := s) (C := C) (σ := σ) (v := v) hm
  have hη := s.η₁_nonneg; have hη' := s.η₁_le_one
  have h1' : tM s C x (dropSt σ v) ≤ C₀ * (pot s m σ - 1 + E σ) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  have h2' : tM s C x (openSt C σ v) ≤
      C₀ * (pot s m σ - 1 + (K : ℝ) * s.η₂ - 1 + ((K : ℝ) - 1) * (s.η₁ * s.η₂) + E σ) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
  calc _ ≤ _ := h
    _ ≤ (1 - s.η₁) * (C₀ * (pot s m σ - 1 + E σ)) + s.η₁ *
        (C₀ * (pot s m σ - 1 + (K : ℝ) * s.η₂ - 1 + ((K : ℝ) - 1) * (s.η₁ * s.η₂) + E σ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1' (by linarith)) (mul_le_mul_of_nonneg_left h2' hη)
    _ = C₀ * (pot s m σ + E σ) - C₀ * ((1 + s.η₁) -
        ((K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁)) := by ring
    _ ≤ _ := by have := mul_nonneg hC₀ (sub_nonneg.mpr hE3); linarith

/-- Either the height-`(H-1)` slots `F` of the top gate `v` are fresh, or some other top gate in
`A` shares one of these parents. -/
lemma fresh_or_shared (hv : v ∈ σ.A) (htop : IsTop C σ v)
    (hB : ∀ w ∈ σ.B, gateHeight C w ≠ gateHeight C v) (hs : ¬ SlotSaved C σ v)
    {F : Finset (Fin K)} {u : Fin K → Fin G} (hu : ∀ j ∈ F, pw C v j = gw (u j))
    (hH : ∀ j ∈ F, gateHeight C (u j) + 1 = gateHeight C v) :
    FreshSlots C σ v F u ∨
      ∃ w ∈ σ.A, w ≠ v ∧ gateHeight C w = gateHeight C v ∧ ∃ j ∈ F, ∃ j', pw C w j' = gw (u j) := by
  unfold SlotSaved at hs; push Not at hs
  obtain ⟨hdist, hknown⟩ := hs
  by_cases hdesc : ∀ j ∈ F, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (u j) w
  · left
    refine ⟨hu, fun j hj j' hj' h => ?_, fun j hj h => hknown j (Or.inl ⟨u j, h, hu j hj⟩), hdesc,
      fun j hj j' hj' h => ?_, fun j hj j' hj' h => ?_⟩
    · by_contra hne; exact hdist j j' hne (by rw [hu j hj, hu j' hj', h])
    · rcases wire_cases (pw C v j') with ⟨k, hk⟩ | ⟨g, hg⟩
      · rw [hk] at h; exact not_ancW_prim h
      · rw [hg] at h
        rcases ancW_gate.mp h with rfl | h
        · exact hdist j j' (fun he => hj' (he ▸ hj)) (by rw [hu j hj, hg])
        · have h1 := gateHeight_lt_of_properAnc C h
          have h2 := height_parent_lt hg
          have := hH j hj; omega
    · have h1 := gateHeight_lt_of_properAnc C h
      have := hH j hj; have := hH j' hj'; omega
  · right
    push Not at hdesc
    obtain ⟨j, hj, w, hw, hanc⟩ := hdesc
    have h1 := gateHeight_lt_of_properAnc C hanc
    have hwU : w ∈ σ.A ∪ σ.B := by
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase h)
      · exact Finset.mem_union_right _ h
    have h2 := htop w hwU
    have h3 := hH j hj
    have hwH : gateHeight C w = gateHeight C v := by omega
    have hwA : w ∈ σ.A.erase v := by
      rcases Finset.mem_union.mp hw with h | h
      · exact h
      · exact absurd hwH (hB w h)
    refine ⟨w, Finset.mem_of_mem_erase hwA, (Finset.mem_erase.mp hwA).1, hwH, j, hj, ?_⟩
    rcases Relation.TransGen.tail'_iff.mp hanc with ⟨c, hc1, hc2⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hc1 with h | h
    · subst h; exact isDirect_iff.mp hc2
    · have h4 := gateHeight_lt_of_properAnc C h
      have h5 := gateHeight_lt_of_directParent C hc2
      omega

/-- **Merge-or-fresh trichotomy.** A top gate `v ∈ A` with a certified nonempty set `F` of
height-`(H-1)` slots can be peeled at no expected cost. -/
lemma step_A (hK : 1 ≤ K) (hm : 1 ≤ m) (hC₀ : 0 ≤ C₀) (hE : ConeMono C E) (hb : 2 * K < b)
    (hE1 : ((K : ℝ) - 1) * (s.η₁ * s.η₂) ≤ 1)
    (hE3 : (K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁ ≤ 1 + s.η₁)
    (hI : FrontierInv C σ) (hv : v ∈ σ.A) (htop : IsTop C σ v)
    (hB : ∀ w ∈ σ.B, gateHeight C w ≠ gateHeight C v) (IH : BelowBound s C x m C₀ E b σ)
    {F : Finset (Fin K)} {u : Fin K → Fin G} (hu : ∀ j ∈ F, pw C v j = gw (u j))
    (hH : ∀ j ∈ F, gateHeight C (u j) + 1 = gateHeight C v)
    (hcert : LocalCert s (C.gateFn v) F 1) :
    tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  by_cases hs : SlotSaved C σ v
  · exact step_E1 hK hm hC₀ hE hb hI hv htop IH hE1 hs
  · rcases fresh_or_shared hv htop hB hs hu hH with h | ⟨w, hw, hwv, hwH, j, hj, j', hj'⟩
    · exact (step_fresh hm hC₀ hE hb hI hv htop IH h hcert).trans (le_of_eq (by ring))
    · exact step_shared hK hm hC₀ hE hb hI hv htop IH hE3 hw hwv hwH (hu j hj) hj'

end Steps

/-- Every nonempty frontier has a gate of maximal height. -/
lemma exists_top {n K G : ℕ} (C : BoolCircuit n K G) (σ : FrontierState n G)
    (h : (σ.A ∪ σ.B).Nonempty) : ∃ v ∈ σ.A ∪ σ.B, IsTop C σ v :=
  Finset.exists_max_image _ (gateHeight C) h

/-- **Well-founded peeling induction.** If every top gate of `A` can be peeled whenever `B` has no
gate of that height, then `tM σ ≤ C₀ (Φ_m σ + E σ)` for every admissible state. -/
theorem peel_induction {n K G : ℕ} (s : NoiseSplit) (C : BoolCircuit n K G) (x : Fin n → Bool)
    {m C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hterm : Real.log 2 ≤ C₀ * (s.η₂ / m)) (E : FrontierState n G → ℝ)
    (hE : ConeMono C E) (hE0 : ∀ σ, 0 ≤ E σ) {b : ℕ} (hb : 2 * K < b)
    (hA : ∀ (σ : FrontierState n G) (v : Fin G), FrontierInv C σ → v ∈ σ.A → IsTop C σ v →
      (∀ w ∈ σ.B, gateHeight C w ≠ gateHeight C v) → BelowBound s C x m C₀ E b σ →
      tM s C x σ ≤ C₀ * (pot s m σ + E σ)) :
    ∀ σ, FrontierInv C σ → tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
  have main : ∀ N σ, mu b σ = N → FrontierInv C σ → tM s C x σ ≤ C₀ * (pot s m σ + E σ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro σ hN hI
      have IH : BelowBound s C x m C₀ E b σ := fun τ hτ hIτ => ih _ (hN ▸ hτ) τ rfl hIτ
      by_cases hne : (σ.A ∪ σ.B).Nonempty
      · obtain ⟨v, hv, htop⟩ := exists_top C σ hne
        by_cases hex : ∃ w ∈ σ.B, gateHeight C w = gateHeight C v
        · obtain ⟨w, hw, hwH⟩ := hex
          exact step_B hC₀ hE (by omega) hI hw (by unfold IsTop; rw [hwH]; exact htop) IH
        · push Not at hex
          have hvA : v ∈ σ.A := by
            rcases Finset.mem_union.mp hv with h | h
            · exact h
            · exact absurd rfl (hex v h)
          exact hA σ v hI hvA htop hex IH
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hne
        obtain ⟨A, B, I⟩ := σ
        obtain ⟨rfl, rfl⟩ := hne
        refine (tM_terminal s C x I).trans ?_
        have h1 := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (α := ℝ) I.card)
        have h2 := mul_nonneg hC₀ (hE0 ⟨∅, ∅, I⟩)
        unfold pot; simp only [Finset.card_empty, Nat.cast_zero]
        calc _ ≤ _ := h1
          _ = C₀ * (0 + s.η₂ * 0 + s.η₂ / m * (I.card : ℝ)) := by ring
          _ ≤ _ := by rw [mul_add]; linarith
  exact fun σ => main _ σ rfl

lemma frontierInv_single {n K G : ℕ} (C : BoolCircuit n K G) (g : Fin G) :
    FrontierInv C ⟨∅, {g}, ∅⟩ :=
  ⟨Finset.disjoint_empty_left _, fun a ha => absurd ha (Finset.notMem_empty a)⟩

/-- A gate of height at least `2` has a gate parent one level below. -/
lemma exists_high_parent {n K G : ℕ} (C : BoolCircuit n K G) (v : Fin G) (h : 2 ≤ gateHeight C v) :
    ∃ (j : Fin K) (g : Fin G), pw C v j = gw g ∧ gateHeight C g + 1 = gateHeight C v := by
  set f : Fin K → ℕ := fun j => wireHeight C (C.inputs v j).1 (by have := (C.inputs v j).2; omega) with hf
  have hgate : gateHeight C v = 1 + Finset.univ.sup f := wireHeight_gate C v
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := by
    by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [hc, Finset.sup_empty] at hgate; simp at hgate; omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne f
  rw [hj] at hgate
  rcases wire_cases (pw C v j) with ⟨k, hk⟩ | ⟨g, hg⟩
  · exfalso
    have hval : (C.inputs v j).1 = k.1 := congrArg Fin.val hk
    have : f j = 0 := by
      simp only [hf]; rw [wireHeight_primary C _ (by rw [hval]; exact k.2)]
    omega
  · refine ⟨j, g, hg, ?_⟩
    have hval : (C.inputs v j).1 = n + g.1 := congrArg Fin.val hg
    have : f j = gateHeight C g := by simp only [hf, gateHeight, hval]
    omega

/-- In a strictly layered circuit every slot of a gate of height at least `2` is a gate one level
below. -/
lemma layered_parent {n K G : ℕ} {C : BoolCircuit n K G} (hL : IsStrictlyLayered C) (v : Fin G)
    (h : 2 ≤ gateHeight C v) (j : Fin K) :
    ∃ g : Fin G, pw C v j = gw g ∧ gateHeight C g + 1 = gateHeight C v := by
  have hl := hL v j
  rcases wire_cases (pw C v j) with ⟨k, hk⟩ | ⟨g, hg⟩
  · exfalso
    have hval : (C.inputs v j).1 = k.1 := congrArg Fin.val hk
    rw [wireHeight_primary C _ (by rw [hval]; exact k.2)] at hl
    unfold gateHeight at h; omega
  · refine ⟨g, hg, ?_⟩
    have hval : (C.inputs v j).1 = n + g.1 := congrArg Fin.val hg
    simp only [hval] at hl; exact hl

/-- Core squared-sensitivity bound: every gate of height at least `2` has a certified nonempty set
of height-`(H-1)` slots. -/
theorem sqSens_core {n K G : ℕ} (s : NoiseSplit) (hK : 1 ≤ K) (hη₂ : 0 < s.η₂)
    (hE1 : ((K : ℝ) - 1) * (s.η₁ * s.η₂) ≤ 1)
    (hE3 : (K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁ ≤ 1 + s.η₁)
    (C : BoolCircuit n K G)
    (hcert : ∀ v : Fin G, 2 ≤ gateHeight C v → ∃ (F : Finset (Fin K)) (u : Fin K → Fin G),
      (∀ j ∈ F, pw C v j = gw (u j)) ∧ (∀ j ∈ F, gateHeight C (u j) + 1 = gateHeight C v) ∧
      LocalCert s (C.gateFn v) F 1)
    (x : Fin n → Bool) : squaredSensitivity C s.δ x ≤ 2 * (K : ℝ) * Real.log 2 := by
  have hK' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hη : s.η₁ * s.η₂ ≤ 1 := mul_le_one₀ s.η₁_le_one s.η₂_nonneg s.η₂_le_one
  set C₀ : ℝ := (K : ℝ) * Real.log 2 / s.η₂ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have h := sqSens_le_of_tM_all s C x (L := (K : ℝ) * Real.log 2) (by nlinarith) (fun g₀ _ => by
    have hind := peel_induction s C x (m := (K : ℝ)) hC₀0
      (le_of_eq (by rw [hC₀]; field_simp)) (fun _ => 0) (fun _ _ _ => le_rfl) (fun _ => le_rfl)
      (b := 2 * K + 1) (by omega) (fun σ v hI hv htop hB IH => by
        by_cases h1 : gateHeight C v = 1
        · refine step_height_one hK' hC₀0 (fun _ _ _ => le_rfl) (by omega) hI hv htop IH ?_ h1
          rw [mul_comm, mul_div_assoc, div_self (by linarith), mul_one]; exact hη
        · have := gateHeight_pos C v
          obtain ⟨F, u, hu, hH, hc⟩ := hcert v (by omega)
          exact step_A hK hK' hC₀0 (fun _ _ _ => le_rfl) (by omega) hE1 hE3 hI hv htop hB IH hu hH hc)
      ⟨∅, {g₀}, ∅⟩ (frontierInv_single C g₀)
    refine hind.trans (le_of_eq ?_)
    unfold pot; simp only [Finset.card_empty, Finset.card_singleton]
    rw [hC₀]; field_simp; simp)
  linarith

lemma LocalCert.mono {K : ℕ} {s : NoiseSplit} {φ : (Fin K → Bool) → Bool} {F : Finset (Fin K)}
    {γ γ' : ℝ} (h : LocalCert s φ F γ) (hγ : γ ≤ γ') : LocalCert s φ F γ' := by
  obtain ⟨α, h1, h2, h3, h4⟩ := h
  exact ⟨α, h1, h2, h3.trans hγ, h4⟩

lemma NoiseSplit.δ_nonneg (s : NoiseSplit) : 0 ≤ s.δ := by
  unfold NoiseSplit.δ; nlinarith [s.h10, s.h11, s.h20, s.h21, mul_nonneg s.h10 s.h20]

lemma NoiseSplit.δ_lt_half (s : NoiseSplit) (h1 : s.d₁ < 1 / 2) (h2 : s.d₂ < 1 / 2) :
    s.δ < 1 / 2 := by
  unfold NoiseSplit.δ; nlinarith

lemma NoiseSplit.η₂_pos (s : NoiseSplit) (h2 : s.d₂ < 1 / 2) : 0 < s.η₂ := by
  unfold NoiseSplit.η₂; have : 0 < 1 - 2 * s.d₂ := by linarith
  positivity

lemma flipGates_mem {K : ℕ} {Gset : Set ((Fin K → Bool) → Bool)} (hneg : ClosedUnderOutputNeg K Gset)
    {n G : ℕ} {C : BoolCircuit n K G} (hC : UsesGates C Gset) (e : Fin G → Bool) :
    UsesGates (flipGates C e) Gset := by
  intro g
  have h : (flipGates C e).gateFn g = fun u => xor (C.gateFn g u) (e g) := rfl
  rw [h]
  cases e g
  · simpa using hC g
  · simpa using hneg _ (hC g)

lemma invariant_circuitsOver {K : ℕ} {Gset : Set ((Fin K → Bool) → Bool)}
    (hneg : ClosedUnderOutputNeg K Gset) : InvariantUnderGateFlip (circuitsOver Gset) :=
  fun _ _ _ hC e => flipGates_mem hneg hC e

lemma invariant_layeredCircuitsOver {K : ℕ} {Gset : Set ((Fin K → Bool) → Bool)}
    (hneg : ClosedUnderOutputNeg K Gset) : InvariantUnderGateFlip (layeredCircuitsOver Gset) := by
  intro n G C hC e
  refine ⟨fun g j => ?_, flipGates_mem hneg hC.2 e⟩
  rw [wireHeight_flipGates, wireHeight_flipGates]
  exact hC.1 g j

/-- A squared-sensitivity bound at the split noise level `s.δ` extends to all larger noise levels
and bounds the threshold. -/
theorem sens_and_threshold {K : ℕ} {Cclass : CircuitClass K} (hinv : InvariantUnderGateFlip Cclass)
    (s : NoiseSplit) (hd₁ : s.d₁ < 1 / 2) (hd₂ : s.d₂ < 1 / 2) {M : ℝ}
    (h : ∀ (n G : ℕ) (C : BoolCircuit n K G), Cclass n G C → ∀ x : Fin n → Bool,
      squaredSensitivity C s.δ x ≤ M) :
    (∀ (n G : ℕ) (C : BoolCircuit n K G), Cclass n G C → ∀ δ, s.δ ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ M) ∧
    noisyCircuitThresholdIn K Cclass ≤ s.δ :=
  ⟨fun _ _ C hC _ h1 h2 x => output_flip_jensen_monotonicity hinv s.δ_nonneg
      (s.δ_lt_half hd₁ hd₂) h h1 h2 C hC x,
    threshold_le_of_squaredSensitivity_bound hinv s.δ_nonneg (s.δ_lt_half hd₁ hd₂) h⟩

lemma e3_of_div {K : ℕ} {s : NoiseSplit} {γ : ℝ} (hγ : γ ≤ 1)
    (hE3 : ((K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁) / (1 + s.η₁) ≤ γ) :
    (K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁ ≤ 1 + s.η₁ := by
  have h0 : 0 < 1 + s.η₁ := by linarith [s.η₁_nonneg]
  exact (div_le_one h0).mp (hE3.trans hγ)

/-- **Master split-noise peeling theorem, unlayered circuits** (Theorem 3(1)). -/
theorem master_peeling_unlayered {K : ℕ} (hK : 2 ≤ K) (Gset : Set ((Fin K → Bool) → Bool))
    (hneg : ClosedUnderOutputNeg K Gset) (s : NoiseSplit) (hd₁ : s.d₁ < 1 / 2) (hd₂ : s.d₂ < 1 / 2)
    {γ : ℝ} (hγ : γ ≤ 1) (hE1 : ((K : ℝ) - 1) * (s.η₁ * s.η₂) ≤ γ)
    (hE3 : ((K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁) / (1 + s.η₁) ≤ γ)
    (hcert : ∀ φ ∈ Gset, ∀ j : Fin K, LocalCert s φ {j} γ) :
    (∀ (n G : ℕ) (C : BoolCircuit n K G), circuitsOver Gset n G C → ∀ δ, s.δ ≤ δ → δ < 1 / 2 →
      ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 2 * (K : ℝ) * Real.log 2) ∧
    noisyCircuitThresholdIn K (circuitsOver Gset) ≤ s.δ := by
  refine sens_and_threshold (invariant_circuitsOver hneg) s hd₁ hd₂ (fun n G C hC x => ?_)
  refine sqSens_core s (by omega) (s.η₂_pos hd₂) (hE1.trans hγ) (e3_of_div hγ hE3) C
    (fun v hv => ?_) x
  obtain ⟨j, g, hg, hH⟩ := exists_high_parent C v hv
  refine ⟨{j}, fun _ => g, fun i hi => ?_, fun _ _ => hH, (hcert _ (hC v) j).mono hγ⟩
  rw [Finset.mem_singleton.mp hi]; exact hg

/-- **Master split-noise peeling theorem, strictly layered circuits** (Theorem 3(2)). -/
theorem master_peeling_layered {K : ℕ} (hK : 2 ≤ K) (Gset : Set ((Fin K → Bool) → Bool))
    (hneg : ClosedUnderOutputNeg K Gset) (s : NoiseSplit) (hd₁ : s.d₁ < 1 / 2) (hd₂ : s.d₂ < 1 / 2)
    {γ : ℝ} (hγ : γ ≤ 1) (hE1 : ((K : ℝ) - 1) * (s.η₁ * s.η₂) ≤ γ)
    (hE3 : ((K : ℝ) * (s.η₁ * s.η₂) + ((K : ℝ) - 1) * (s.η₁ * s.η₂) * s.η₁) / (1 + s.η₁) ≤ γ)
    (hcert : ∀ φ ∈ Gset, LocalCert s φ Finset.univ γ) :
    (∀ (n G : ℕ) (C : BoolCircuit n K G), layeredCircuitsOver Gset n G C → ∀ δ, s.δ ≤ δ →
      δ < 1 / 2 → ∀ x : Fin n → Bool, squaredSensitivity C δ x ≤ 2 * (K : ℝ) * Real.log 2) ∧
    noisyCircuitThresholdIn K (layeredCircuitsOver Gset) ≤ s.δ := by
  refine sens_and_threshold (invariant_layeredCircuitsOver hneg) s hd₁ hd₂ (fun n G C hC x => ?_)
  refine sqSens_core s (by omega) (s.η₂_pos hd₂) (hE1.trans hγ) (e3_of_div hγ hE3) C
    (fun v hv => ?_) x
  choose u hu hH using layered_parent hC.1 v hv
  exact ⟨Finset.univ, u, fun j _ => hu j, fun j _ => hH j, (hcert _ (hC.2 v)).mono hγ⟩

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
