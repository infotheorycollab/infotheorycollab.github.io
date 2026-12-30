import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.InfoChannel
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Concentration

/-! The block model with i.i.d. uniform labels, and the comparison of its mutual information with
that of a smaller exactly balanced model. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n N q d : ℕ}

/-- Mutual information (nats) between labels with law `u` and the hypergraph with edge
probabilities `x` (monochromatic) and `y`. -/
noncomputable def sbmInfo (d : ℕ) (u : (Fin n → Fin q) → ℝ) (x y : ℝ) : ℝ :=
  chanInfo (slots n d).powerset u (fun σ G => condLaw d x y σ G)

/-- Law of i.i.d. uniform labels. -/
noncomputable def iidPrior (n q : ℕ) (_ : Fin n → Fin q) : ℝ := ((q : ℝ) ^ n)⁻¹

/-- Uniform law on the balanced labelings. -/
noncomputable def balancedPrior (n q : ℕ) (σ : Fin n → Fin q) : ℝ :=
  if Balanced σ then ((balancedLabelings n q).card : ℝ)⁻¹ else 0

theorem condLaw_nonneg' {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (σ : Fin n → Fin q) {G : Hypergraph n} (hG : G ∈ (slots n d).powerset) :
    0 ≤ condLaw d x y σ G :=
  edgeWeight_nonneg (fun e _ => by unfold edgeProb; split_ifs <;> assumption)
    (fun e _ => by unfold edgeProb; split_ifs <;> assumption) (Finset.mem_powerset.mp hG)

theorem condLaw_sum (x y : ℝ) (σ : Fin n → Fin q) :
    ∑ G ∈ (slots n d).powerset, condLaw d x y σ G = 1 := by
  have h := edgeExp_const (slots n d) (edgeProb x y σ) 1
  simpa [edgeExp, condLaw] using h

theorem iidPrior_sum (hq : 0 < q) : ∑ σ : Fin n → Fin q, iidPrior n q σ = 1 := by
  have : ((q : ℝ) ^ n) ≠ 0 := by positivity
  simp [iidPrior, this]

/-- For balanced labels, `I = log |Ω| - H(σ | G)`. -/
theorem sbmInfo_balanced (hq : 0 < q) (x y : ℝ) :
    sbmInfo d (balancedPrior n q) x y =
      Real.log (balancedLabelings n q).card - labelEntropy n q d x y := by
  have hpos : (0 : ℝ) < (balancedLabelings n q).card := by
    exact_mod_cast (balancedLabelings_nonempty hq n).card_pos
  unfold sbmInfo
  rw [chanInfo_eq (condLaw_sum x y)]
  congr 1
  · have h (σ : Fin n → Fin q) : Real.negMulLog (balancedPrior n q σ) = if Balanced σ then
        ((balancedLabelings n q).card : ℝ)⁻¹ * Real.log (balancedLabelings n q).card else 0 := by
      unfold balancedPrior
      split_ifs
      · rw [Real.negMulLog, Real.log_inv]; ring
      · simp
    simp only [h]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((balancedLabelings n q).card : ℝ) * _ = _
    field_simp
  · unfold labelEntropy
    refine Finset.sum_congr rfl fun G _ => ?_
    congr 1
    funext σ
    unfold balancedPrior jointLaw
    split_ifs <;> ring

/-- **Monotonicity under independent edge noise.** -/
theorem sbmInfo_degrade {u : (Fin n → Fin q) → ℝ} (hu : ∀ σ, 0 ≤ u σ) {x y α₁ α₀ : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : 0 ≤ α₁) (h1' : α₁ ≤ 1) (h0 : 0 ≤ α₀) (h0' : α₀ ≤ 1) :
    sbmInfo d u (x * α₁ + (1 - x) * α₀) (y * α₁ + (1 - y) * α₀) ≤ sbmInfo d u x y := by
  refine chanInfo_channel_le hu (fun σ G hG => condLaw_nonneg' hx hx1 hy hy1 σ hG)
    (condLaw_sum x y)
    (K := fun G' G => edgeWeight (slots n d) (fun e => if e ∈ G' then α₁ else α₀) G) ?_ ?_ ?_
  · intro G' _ G hG
    exact edgeWeight_nonneg (fun e _ => by split_ifs <;> assumption)
      (fun e _ => by split_ifs <;> assumption) (Finset.mem_powerset.mp hG)
  · intro G' _
    simpa [edgeExp] using edgeExp_const (slots n d) (fun e => if e ∈ G' then α₁ else α₀) 1
  · intro σ G hG
    have hG' := Finset.mem_powerset.mp hG
    have h := edgeExp_channel (slots n d) (edgeProb x y σ) (fun _ => α₁) (fun _ => α₀)
      (fun H => if H = G then 1 else 0)
    simp only [edgeExp_single _ hG'] at h
    have e : (fun e => edgeProb x y σ e * α₁ + (1 - edgeProb x y σ e) * α₀) =
        edgeProb (x * α₁ + (1 - x) * α₀) (y * α₁ + (1 - y) * α₀) σ := by
      funext e; unfold edgeProb; split_ifs <;> rfl
    rw [e] at h
    change edgeWeight _ _ G = _
    rw [← h]
    unfold edgeExp condLaw
    exact Finset.sum_congr rfl fun G' _ => mul_comm _ _

/-! ### Restriction to an embedded vertex set -/

theorem edgeExp_pull {α β : Type*} [DecidableEq α] [DecidableEq β] (φ : α ↪ β) (E : Finset α)
    {E' : Finset β} (hE : E.map φ ⊆ E') (p : β → ℝ) (F : Finset α → ℝ) :
    edgeExp E' p (fun G => F (E.filter fun e => φ e ∈ G)) = edgeExp E (fun e => p (φ e)) F := by
  have h1 : edgeExp E' p (fun G => F (E.filter fun e => φ e ∈ G)) =
      edgeExp (E.map φ) p (fun G => F (E.filter fun e => φ e ∈ G)) := by
    rw [← Finset.inter_eq_right.mpr hE,
      ← edgeExp_inter p (E.map φ) (fun G => F (E.filter fun e => φ e ∈ G))]
    refine edgeExp_congr (fun _ _ => rfl) fun G _ => ?_
    congr 1
    refine Finset.filter_congr fun e he => ?_
    simp [he]
  rw [h1]
  clear h1 hE
  induction E using Finset.induction_on generalizing F with
  | empty => simp [edgeExp_empty]
  | insert e E he ih =>
    have he' : φ e ∉ E.map φ := by simpa using he
    rw [Finset.map_insert, edgeExp_insert he', edgeExp_insert he, ← ih F,
      ← ih (fun G => F (insert e G))]
    congr 2
    · refine edgeExp_congr (fun _ _ => rfl) fun G hG => ?_
      congr 1
      rw [Finset.filter_insert, if_neg fun h => he' (hG h)]
    · refine edgeExp_congr (fun _ _ => rfl) fun G hG => ?_
      congr 1
      rw [Finset.filter_insert, if_pos (mem_insert_self _ _)]
      congr 1
      refine Finset.filter_congr fun e' h' => ?_
      have : e' ≠ e := fun h => he (h ▸ h')
      simp [this]

/-- The hypergraph induced on the embedded copy of `Fin N`. -/
def pull (d : ℕ) (f : Fin N ↪ Fin n) (G : Hypergraph n) : Hypergraph N :=
  (slots N d).filter fun e => (mapEmbedding f).toEmbedding e ∈ G

theorem condLaw_pull (x y : ℝ) (f : Fin N ↪ Fin n) (σ : Fin n → Fin q) {H : Hypergraph N}
    (hH : H ⊆ slots N d) :
    condLaw d x y (σ ∘ f) H =
      ∑ G ∈ (slots n d).powerset, (if pull d f G = H then 1 else 0) * condLaw d x y σ G := by
  have hE : (slots N d).map (mapEmbedding f).toEmbedding ⊆ slots n d := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    have := (Finset.mem_powersetCard.mp he').2
    exact Finset.mem_powersetCard.mpr ⟨subset_univ _, by simpa using this⟩
  have h := edgeExp_pull (mapEmbedding f).toEmbedding (slots N d) hE (edgeProb x y σ)
    (fun G => if G = H then 1 else 0)
  rw [edgeExp_single _ hH] at h
  have e : (fun e => edgeProb x y σ ((mapEmbedding f).toEmbedding e)) = edgeProb x y (σ ∘ f) := by
    funext e
    unfold edgeProb Monochromatic
    simp
  rw [e] at h
  unfold condLaw
  rw [← h]
  unfold edgeExp pull
  exact Finset.sum_congr rfl fun G _ => mul_comm _ _

/-- Restricting to an embedded vertex set reduces the information to that of the labels there. -/
theorem sbmInfo_pull_le {u : (Fin n → Fin q) → ℝ} (hu : ∀ σ, 0 ≤ u σ) {x y : ℝ}
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (f : Fin N ↪ Fin n) :
    sbmInfo d (fun τ : Fin N → Fin q => ∑ σ with σ ∘ f = τ, u σ) x y ≤ sbmInfo d u x y := by
  unfold sbmInfo
  rw [← chanInfo_comp (slots N d).powerset u (fun σ : Fin n → Fin q => σ ∘ f)
    (fun τ G => condLaw d x y τ G)]
  refine chanInfo_channel_le hu (fun σ G hG => condLaw_nonneg' hx hx1 hy hy1 σ hG)
    (condLaw_sum x y) (K := fun G H => if pull d f G = H then 1 else 0) ?_ ?_ ?_
  · intro _ _ _ _; positivity
  · intro G _
    have h : pull d f G ∈ (slots N d).powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_ite_eq, if_pos h]
  · intro σ H hH
    exact condLaw_pull x y f σ (Finset.mem_powerset.mp hH)

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
