import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LayeredState

/-!
# Mixed Two-Layer Peeling (Phase 2 of Theorems 6 and 7)

`phase2_step` is one step of Phases 2B and 2C: a height-`H` gate with fresh parents is peeled by its
local certificate, or, if it is a majority gate, by rules (i)-(v) of the proof of Theorem 6.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Numerical hypotheses of the layered converses. `κ` is the credit, `cs` the cost of a non-majority
gate, `C₀` the constant of the potential bound, `p₁, t₁` the one-layer majority weights and `lam` the
allocation of the two-layer mixture. -/
structure LayeredParams (s : NoiseSplit) (κ cs C₀ p₁ t₁ : ℝ) (lam : Br → ℝ) : Prop where
  d1 : s.d₁ = 0
  C0 : 0 ≤ C₀
  term : 9 * Real.log 2 ≤ C₀ * s.η₂
  κ0 : 0 ≤ κ
  saved : 2 * s.η₂ + κ ≤ 1
  trip : 7 * s.η₂ + 3 * κ ≤ 3
  hp₁ : p₁ = (1 - 2 * s.d₂) * (1 - (1 - 2 * s.d₂) ^ 2) / 2
  hp0 : 0 ≤ p₁
  ht0 : 0 ≤ t₁
  ht₁ : t₁ = (1 - 2 * s.d₂) ^ 6 / (1 - 3 * p₁)
  hle : (1 - 2 * s.d₂) ^ 3 ≤ 1 - 3 * p₁
  hsum : 3 * p₁ + t₁ ≤ 1
  r1 : 3 * p₁ + 3 * t₁ - 1 - κ * (p₁ + t₁) ≤ 0
  r2 : 3 * p₁ + 3 * t₁ - 1 - 2 * κ * t₁ ≤ 0
  r4 : (3 * p₁ + 3 * t₁ - 1) + (p₁ + t₁) * (3 * p₁ + 3 * t₁ - 1 - 2 * κ * (p₁ + t₁)) ≤ 0
  r5 : (3 * p₁ + 3 * t₁ - 1) + (p₁ + t₁) * (cs - 1) ≤ 0
  cs1 : cs ≤ 1
  lam1 : ∀ i, 1 ≤ lam i
  lamsum : ∑ i, lam i * brAmp (1 - 2 * s.d₂) i = 1
  amp0 : ∀ i, 0 ≤ brAmp (1 - 2 * s.d₂) i
  lamcost : ∑ i, brAmp (1 - 2 * s.d₂) i ^ 2 / (lam i * brAmp (1 - 2 * s.d₂) i) *
    ((brSupp i).card : ℝ) ≤ 1

section Structure

variable {n G : ℕ} {C : BoolCircuit n 3 G}

lemma anc_split {g w : Fin G} (h : ProperAnc C g w) :
    ∃ (c : Fin G) (j : Fin 3), pw C w j = gw c ∧ (g = c ∨ ProperAnc C g c) := by
  rcases Relation.TransGen.tail'_iff.mp h with ⟨c, hc1, hc2⟩
  obtain ⟨j, hj⟩ := isDirect_iff.mp hc2
  refine ⟨c, j, hj, ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hc1 with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

/-- A proper ancestor one level below is a direct parent. -/
lemma anc_direct {g w : Fin G} (h : ProperAnc C g w) (hH : gateHeight C w ≤ gateHeight C g + 1) :
    ∃ j : Fin 3, pw C w j = gw g := by
  obtain ⟨c, j, hj, rfl | hc⟩ := anc_split h
  · exact ⟨j, hj⟩
  · have := gateHeight_lt_of_properAnc C hc; have := height_parent_lt hj; omega

lemma fresh_mk {ρ : FrontierState n G} {v : Fin G} {F : Finset (Fin 3)} {u : Fin 3 → Fin G}
    (hw : ∀ j ∈ F, pw C v j = gw (u j)) (hH : ∀ j ∈ F, gateHeight C (u j) + 1 = gateHeight C v)
    (hdist : ∀ j j', pw C v j = pw C v j' → j = j') (hB : ∀ j ∈ F, u j ∉ ρ.B)
    (hdesc : ∀ j ∈ F, ∀ w ∈ ρ.A.erase v ∪ ρ.B, ¬ ProperAnc C (u j) w) : FreshSlots C ρ v F u := by
  refine ⟨hw, fun j hj j' hj' h => hdist j j' (by rw [hw j hj, hw j' hj', h]), hB, hdesc,
    fun j hj j' hj' h => ?_, fun j hj j' hj' h => ?_⟩
  · rcases wire_cases (pw C v j') with ⟨k, hk⟩ | ⟨g, hg⟩
    · rw [hk] at h; exact not_ancW_prim h
    · rw [hg] at h
      rcases ancW_gate.mp h with rfl | h
      · exact hj' (hdist j j' ((hw j hj).trans hg.symm) ▸ hj)
      · have h1 := gateHeight_lt_of_properAnc C h
        have h2 := height_parent_lt hg
        have := hH j hj; omega
  · have h1 := gateHeight_lt_of_properAnc C h
    have := hH j hj; have := hH j' hj'; omega

lemma parents_of_layered (hL : IsStrictlyLayered C) (v : Fin G) (h : 2 ≤ gateHeight C v) :
    ∃ u : Fin 3 → Fin G, (∀ j, pw C v j = gw (u j)) ∧ ∀ j, gateHeight C (u j) + 1 = gateHeight C v := by
  choose u hu hH using layered_parent hL v h
  exact ⟨u, hu, hH⟩

lemma distinct_of_not_saved {σ : FrontierState n G} {v : Fin G} (h : ¬ SlotSaved C σ v) :
    (∀ j j', pw C v j = pw C v j' → j = j') ∧ ∀ j g, pw C v j = gw g → g ∉ σ.B := by
  refine ⟨fun j j' he => by_contra fun hne => h (Or.inl ⟨j, j', hne, he⟩), fun j g hg hB => ?_⟩
  exact h (Or.inr ⟨j, Or.inl ⟨g, hB, hg⟩⟩)

end Structure

/-- The credited bound for `Good2` states of measure below `N`. -/
def Below2 {n G : ℕ} (s : NoiseSplit) (C : BoolCircuit n 3 G) (x : Fin n → Bool) (κ C₀ : ℝ) (N : ℕ) :
    Prop :=
  ∀ (H : ℕ) (σ : FrontierState n G) (U : Finset (Fin G)), mu 19 σ < N → 3 ≤ H → Good2 C H σ U →
    tM s C x σ ≤ C₀ * cphi s κ σ U

section Steps

variable {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit} {x : Fin n → Bool} {κ cs C₀ p₁ t₁ : ℝ}
  {lam : Br → ℝ} {σ : FrontierState n G} {U : Finset (Fin G)} {v : Fin G} {H : ℕ}

/-- Bound for a replacement state with extra credits `T`. -/
lemma bd_br (hC₀ : 0 ≤ C₀) (h : Good2 C H σ U) (hH : 3 ≤ H) (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A)
    (hvU : v ∉ U) (hwU : ∀ u0 ∈ U, ∀ P, Wit C (brSt σ v P) u0)
    {P : Finset (Fin G)} (hP : ∀ p ∈ P, p < v) (hPH : ∀ p ∈ P, gateHeight C p < H) (hPc : P.card ≤ 9)
    (hinv : FrontierInv C (brSt σ v P)) {T : Finset (Fin G)} (hT : T ⊆ (brSt σ v P).A)
    (hTU : Disjoint U T) (hTH : ∀ t ∈ T, gateHeight C t + 1 = H) (hTw : ∀ t ∈ T, Wit C (brSt σ v P) t)
    {k : ℝ} (hk : (P.card : ℝ) ≤ k) :
    tM s C x (brSt σ v P) ≤ C₀ * (cphi s κ σ U - 1 + k - κ * (T.card : ℝ)) := by
  have hg : Good2 C H (brSt σ v P) (U ∪ T) := by
    refine good2_br h hPH hinv (Finset.union_subset (fun u hu => ?_) hT) (fun u hu => ?_) (fun u hu => ?_)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => hvU (e ▸ hu), h.sub hu⟩)
    · rcases Finset.mem_union.mp hu with hu | hu
      exacts [h.hU u hu, hTH u hu]
    · rcases Finset.mem_union.mp hu with hu | hu
      exacts [hwU u hu P, hTw u hu]
  refine (IH H _ _ (brSt_mu hv hP hPc) hH hg).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  have h1 := brSt_pot (s := s) (P := P) hv
  unfold cphi
  rw [Finset.card_union_of_disjoint hTU]
  push_cast
  rw [mul_add]; linarith

/-- Bound for a replacement by fresh parents. -/
lemma bd_fresh (hC₀ : 0 ≤ C₀) (h : Good2 C H σ U) (hH : 3 ≤ H) (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A)
    (hvU : v ∉ U) (hwU : ∀ u0 ∈ U, ∀ P, Wit C (brSt σ v P) u0) {u : Fin 3 → Fin G}
    (hF : FreshSlots C σ v Finset.univ u) (S : Finset (Fin 3)) {T : Finset (Fin G)}
    (hT : T ⊆ (brSt σ v (S.image u)).A)
    (hTU : Disjoint U T) (hTH : ∀ t ∈ T, gateHeight C t + 1 = H)
    (hTw : ∀ t ∈ T, Wit C (brSt σ v (S.image u)) t) :
    tM s C x (brSt σ v (S.image u)) ≤ C₀ * (cphi s κ σ U - 1 + (S.card : ℝ) - κ * (T.card : ℝ)) := by
  refine bd_br hC₀ h hH IH hv hvU hwU (fun p hp => ?_) (fun p hp => ?_) ?_ ?_ hT hTU hTH hTw
    (by exact_mod_cast Finset.card_image_le)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact parent_lt (hF.wire j (Finset.mem_univ _))
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    have := height_parent_lt (hF.wire j (Finset.mem_univ _))
    have := h.ht v (Finset.mem_union_left _ hv); omega
  · have a := Finset.card_image_le (s := S) (f := u)
    have b : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    omega
  · have := freshSt_inv h.inv hv hF S
    rwa [freshSt_of_subset σ (Finset.subset_univ S) hF.wire] at this

/-- Peeling a gate with three fresh parents by its local certificate. -/
lemma star_step (hC₀ : 0 ≤ C₀) (h : Good2 C H σ U) (hH : 3 ≤ H) (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A)
    (hvU : v ∉ U) (hwU : ∀ u0 ∈ U, ∀ P, Wit C (brSt σ v P) u0)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) {u : Fin 3 → Fin G}
    (hF : FreshSlots C σ v Finset.univ u) (hcert : LocalCert s (C.gateFn v) Finset.univ cs) :
    tM s C x σ ≤ C₀ * (cphi s κ σ U - 1 + cs) := by
  obtain ⟨α, hα, hα1, hcost, hsdpi⟩ := hcert
  have ht := tM_fresh s C x hv (Finset.disjoint_left.mp h.inv.1 hv) hmax Finset.univ ∅ u hF
    (fun _ _ => Finset.notMem_empty _) (fun j hj => absurd hj (Finset.notMem_empty j)) α hα
    (fun c => by simpa only [Finset.notMem_empty, if_false] using hsdpi)
  have hst : ∀ S : Finset (Fin 3), (⟨σ.A.erase v ∪ gateParentsOn C v (S ∩ Finset.univ),
      σ.B ∪ gateParentsOn C v (S \ Finset.univ), σ.I ∪ primParentsOn C v (S \ Finset.univ)⟩ :
        FrontierState n G) = brSt σ v (S.image u) :=
    fun S => freshSt_of_subset σ (Finset.subset_univ S) hF.wire
  simp_rw [hst] at ht
  have hb : ∀ S : Finset (Fin 3), tM s C x (brSt σ v (S.image u)) ≤
      C₀ * (cphi s κ σ U - 1 + (S.card : ℝ)) := fun S => by
    have := bd_fresh hC₀ h hH IH hv hvU hwU hF S (T := ∅) (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (by simp) (by simp)
    simpa using this
  have h0 := hb ∅
  have e2 : (⟨σ.A.erase v, σ.B, σ.I⟩ : FrontierState n G) = brSt σ v ((∅ : Finset (Fin 3)).image u) := by
    rw [Finset.image_empty]; exact dropSt_eq_brSt σ v
  rw [e2] at ht
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h0
  have hcost' : ∑ S, α S * (S.card : ℝ) ≤ cs := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_)) hcost
    rw [Finset.inter_univ, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ S)]; simp
  calc _ ≤ _ := ht
    _ ≤ (1 - ∑ S, α S) * (C₀ * (cphi s κ σ U - 1)) + ∑ S, α S * (C₀ * (cphi s κ σ U - 1 + (S.card : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
          (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hb S) (hα S))
    _ = C₀ * (cphi s κ σ U - 1) + C₀ * ∑ S, α S * (S.card : ℝ) := by
        have : ∀ S, α S * (C₀ * (cphi s κ σ U - 1 + (S.card : ℝ))) =
            α S * (C₀ * (cphi s κ σ U - 1)) + C₀ * (α S * (S.card : ℝ)) := fun S => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C₀ * (cphi s κ σ U - 1) + C₀ * cs := by linarith [mul_le_mul_of_nonneg_left hcost' hC₀]
    _ = _ := by ring

/-- Bookkeeping for a one-layer majority step with branch corrections `e j` and `e₃`. -/
lemma maj_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (hI : FrontierInv C σ) (hv : v ∈ σ.A)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) {u : Fin 3 → Fin G}
    (hF : FreshSlots C σ v Finset.univ u) (hM : IsMaj (C.gateFn v)) {Q : ℝ} {e : Fin 3 → ℝ} {e₃ : ℝ}
    (h0 : tM s C x (brSt σ v ((∅ : Finset (Fin 3)).image u)) ≤ C₀ * Q)
    (h1 : ∀ j, tM s C x (brSt σ v (({j} : Finset (Fin 3)).image u)) ≤ C₀ * (Q + 1 + e j))
    (h3 : tM s C x (brSt σ v (Finset.univ.image u)) ≤ C₀ * (Q + 3 + e₃)) :
    tM s C x σ ≤ C₀ * (Q + (3 * p₁ + 3 * t₁) + p₁ * ∑ j, e j + t₁ * e₃) := by
  have ht := tM_maj_fresh s hp.d1 C x hv (Finset.disjoint_left.mp hI.1 hv) hmax hF hM hp.hp₁ hp.hp0
    hp.ht0 hp.ht₁ hp.hle
  rw [Finset.image_empty] at h0
  simp only [Finset.image_singleton] at h1
  have a0 := mul_le_mul_of_nonneg_left h0 (by linarith [hp.hsum] : 0 ≤ 1 - 3 * p₁ - t₁)
  have a1 := mul_le_mul_of_nonneg_left (h1 0) hp.hp0
  have a2 := mul_le_mul_of_nonneg_left (h1 1) hp.hp0
  have a3 := mul_le_mul_of_nonneg_left (h1 2) hp.hp0
  have a4 := mul_le_mul_of_nonneg_left h3 hp.ht0
  rw [Fin.sum_univ_three]
  calc _ ≤ _ := ht
    _ ≤ (1 - 3 * p₁ - t₁) * (C₀ * Q) + (p₁ * (C₀ * (Q + 1 + e 0)) + p₁ * (C₀ * (Q + 1 + e 1)) +
        p₁ * (C₀ * (Q + 1 + e 2)) + t₁ * (C₀ * (Q + 3 + e₃))) := by linarith
    _ = _ := by ring

lemma sum_ite_single (j₀ : Fin 3) (e : ℝ) : ∑ j, (if j = j₀ then e else 0) = e := by simp

/-- A majority step in which every branch containing slot `j₀` improves by `e`. -/
lemma maj_step_slot (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A)
    (hvU : v ∉ U) (hwU : ∀ u0 ∈ U, ∀ P, Wit C (brSt σ v P) u0)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w) {u : Fin 3 → Fin G}
    (hF : FreshSlots C σ v Finset.univ u) (hM : IsMaj (C.gateFn v)) (j₀ : Fin 3) {e : ℝ}
    (hb : ∀ S : Finset (Fin 3), j₀ ∈ S → tM s C x (brSt σ v (S.image u)) ≤
      C₀ * (cphi s κ σ U - 1 + (S.card : ℝ) + e)) :
    tM s C x σ ≤ C₀ * (cphi s κ σ U - 1 + (3 * p₁ + 3 * t₁) + (p₁ + t₁) * e) := by
  have hb0 : ∀ S : Finset (Fin 3), tM s C x (brSt σ v (S.image u)) ≤
      C₀ * (cphi s κ σ U - 1 + (S.card : ℝ)) := fun S => by
    have := bd_fresh hp.C0 h hH IH hv hvU hwU hF S (T := ∅) (Finset.empty_subset _)
      (Finset.disjoint_empty_right _) (by simp) (by simp)
    simpa using this
  refine (maj_step (Q := cphi s κ σ U - 1) (e := fun j => if j = j₀ then e else 0) (e₃ := e) hp h.inv hv
    hmax hF hM (by simpa using hb0 ∅) (fun j => ?_) ?_).trans (le_of_eq ?_)
  · by_cases hj : j = j₀
    · have := hb {j} (by rw [hj]; exact Finset.mem_singleton_self _)
      simpa [hj] using this
    · have := hb0 {j}
      simpa [hj] using this
  · have := hb Finset.univ (Finset.mem_univ _)
    simpa using this
  · rw [sum_ite_single]; ring

lemma mem_br {S : Finset (Fin 3)} {u : Fin 3 → Fin G} {j : Fin 3} (hj : j ∈ S) :
    u j ∈ (brSt σ v (S.image u)).A := Finset.mem_union_right _ (Finset.mem_image_of_mem u hj)

lemma parent_not_mem {g : Fin G} {j : Fin 3} (hI : FrontierInv C σ) (hv : v ∈ σ.A)
    (hg : pw C v j = gw g) : g ∉ σ.A := fun h =>
  hI.2 g h v (Finset.mem_union_left _ hv) (parent_properAnc hg)

/-- Freshness of the parents of a height-`H` gate in a `Good2` state. -/
lemma good2_parents (hL : IsStrictlyLayered C) (h : Good2 C H σ U) (hH : 3 ≤ H) (hv : v ∈ σ.A)
    (hvH : gateHeight C v = H) : ∃ u : Fin 3 → Fin G, FreshSlots C σ v Finset.univ u ∧
      ∀ j, gateHeight C (u j) + 1 = H := by
  obtain ⟨u, hu, huH⟩ := parents_of_layered hL v (by omega)
  refine ⟨u, ?_, fun j => by rw [huH, hvH]⟩
  have hs := h.clean v hv hvH
  obtain ⟨hd, hB⟩ := distinct_of_not_saved hs
  refine fresh_mk (fun j _ => hu j) (fun j _ => huH j) hd (fun j _ => hB j _ (hu j)) (fun j _ w hw hanc => ?_)
  have h1 := gateHeight_lt_of_properAnc C hanc
  have h2 := huH j
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨hne, hwA⟩ := Finset.mem_erase.mp hw
    have h3 := h.ht w (Finset.mem_union_left _ hwA)
    obtain ⟨j', hj'⟩ := anc_direct hanc (by omega)
    exact h.nosh v hv w hwA hvH (by omega) hne.symm ⟨j, j', (hu j).trans hj'.symm⟩
  · have := h.hB w hw; omega

lemma good2_max (h : Good2 C H σ U) (hvH : gateHeight C v = H) :
    ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w := fun w hw ha => by
  have := gateHeight_lt_of_properAnc C ha; have := h.ht w hw; omega

lemma good2_notU (h : Good2 C H σ U) (hvH : gateHeight C v = H) : v ∉ U := fun hu => by
  have := h.hU v hu; omega

lemma good2_witU (h : Good2 C H σ U) (hvH : gateHeight C v = H) :
    ∀ u0 ∈ U, ∀ P, Wit C (brSt σ v P) u0 := fun u0 hu P =>
  wit_br P (h.wit u0 hu) (Or.inl (by have := h.hU u0 hu; omega))

/-- Rule (iii) with a second credit for the uncredited partner `y`. -/
lemma rule_partner (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (hL : IsStrictlyLayered C)
    (h : Good2 C H σ U) (hH : 3 ≤ H) (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A)
    (hvH : gateHeight C v = H) (hM : IsMaj (C.gateFn v)) {y g' : Fin G} (hy : y ∈ σ.A) (hyU : y ∉ U)
    (hyH : gateHeight C y + 1 = H) {k₀ : Fin 3} (hk : pw C v k₀ = gw g') (hsh : Shares C y g') :
    tM s C x σ ≤ C₀ * (cphi s κ σ U - 1 + (3 * p₁ + 3 * t₁) + (p₁ + t₁) * (-(2 * κ))) := by
  obtain ⟨u, hF, huH⟩ := good2_parents hL h hH hv hvH
  have hu : u k₀ = g' := gw_inj ((hF.wire k₀ (Finset.mem_univ _)).symm.trans hk)
  have hgA : g' ∉ σ.A := parent_not_mem h.inv hv hk
  have hne : g' ≠ y := fun e => hgA (e ▸ hy)
  have hyv : y ≠ v := fun e => by rw [e] at hyH; omega
  have hgH : gateHeight C g' + 1 = H := hu ▸ huH k₀
  refine maj_step_slot hp h hH IH hv (good2_notU h hvH) (good2_witU h hvH) (good2_max h hvH) hF hM k₀
    (fun S hS => ?_)
  have hg : g' ∈ (brSt σ v (S.image u)).A := hu ▸ mem_br hS
  have hy' : y ∈ (brSt σ v (S.image u)).A := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyv, hy⟩)
  refine (bd_fresh (T := {g', y}) hp.C0 h hH IH hv (good2_notU h hvH) (good2_witU h hvH) hF S ?_ ?_ ?_ ?_).trans
    (le_of_eq ?_)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hg
    · rw [Finset.mem_singleton.mp ht]; exact hy'
  · rw [Finset.disjoint_right]; intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact fun hh => hgA (h.sub hh)
    · rw [Finset.mem_singleton.mp ht]; exact hyU
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hgH
    · rw [Finset.mem_singleton.mp ht]; exact hyH
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact Or.inr ⟨y, hy', hne.symm, by omega, hsh.symm⟩
    · rw [Finset.mem_singleton.mp ht]; exact Or.inr ⟨g', hg, hne, by omega, hsh⟩
  · rw [Finset.card_pair hne]; push_cast; ring

end Steps

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
