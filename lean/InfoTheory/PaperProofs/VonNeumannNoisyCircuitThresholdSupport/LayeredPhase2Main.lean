import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LayeredPhase2

/-!
# Phase 2 of the Layered Converses

`phase2_step`: in a `Good2` state with a gate of height `H`, the credited potential bound follows from
the bound for smaller states, by rules (i)-(v) of Theorem 6.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

section Main

variable {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit} {x : Fin n → Bool} {κ cs C₀ p₁ t₁ : ℝ}
  {lam : Br → ℝ} {σ : FrontierState n G} {U : Finset (Fin G)} {v : Fin G} {H : ℕ}

/-- Rules (i) and (iii): a parent with a credit witness. -/
lemma rule_i (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    (hM : IsMaj (C.gateFn v)) {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u)
    (huH : ∀ j, gateHeight C (u j) + 1 = H) {j₀ : Fin 3} (hw : Wit C σ (u j₀)) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have huA : ∀ j, u j ∉ σ.A := fun j => parent_not_mem h.inv hv (hF.wire j (Finset.mem_univ _))
  refine (maj_step_slot (e := -κ) hp h hH IH hv (good2_notU h hvH) (good2_witU h hvH) (good2_max h hvH) hF
    hM j₀ (fun S hS => ?_)).trans (mul_le_mul_of_nonneg_left ?_ hp.C0)
  · refine (bd_fresh (T := {u j₀}) hp.C0 h hH IH hv (good2_notU h hvH) (good2_witU h hvH) hF S ?_ ?_ ?_
      ?_).trans (le_of_eq ?_)
    · exact Finset.singleton_subset_iff.mpr (mem_br hS)
    · exact Finset.disjoint_singleton_right.mpr (fun hh => huA j₀ (h.sub hh))
    · intro t ht; rw [Finset.mem_singleton.mp ht]; exact huH j₀
    · intro t ht; rw [Finset.mem_singleton.mp ht]
      exact wit_br _ hw (Or.inl (by have := huH j₀; omega))
    · rw [Finset.card_singleton]; push_cast; ring
  · linarith [hp.r1]

/-- Rule (ii): two parents sharing a grandparent. -/
lemma rule_ii (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    (hM : IsMaj (C.gateFn v)) {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u)
    (huH : ∀ j, gateHeight C (u j) + 1 = H) {j k : Fin 3} (hjk : j ≠ k) (hsh : Shares C (u j) (u k)) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have huA : ∀ j, u j ∉ σ.A := fun j => parent_not_mem h.inv hv (hF.wire j (Finset.mem_univ _))
  have hne : u j ≠ u k := fun e => hjk (hF.inj j (Finset.mem_univ _) k (Finset.mem_univ _) e)
  have hb0 : ∀ S : Finset (Fin 3), tM s C x (brSt σ v (S.image u)) ≤
      C₀ * (cphi s κ σ U - 1 + (S.card : ℝ)) := fun S => by
    have := bd_fresh hp.C0 h hH IH hv (good2_notU h hvH) (good2_witU h hvH) hF S (T := ∅)
      (Finset.empty_subset _) (Finset.disjoint_empty_right _) (by simp) (by simp)
    simpa using this
  refine (maj_step (Q := cphi s κ σ U - 1) (e := fun _ => 0) (e₃ := -(2 * κ)) hp h.inv hv
    (good2_max h hvH) hF hM (by simpa using hb0 ∅) (fun j => by simpa using hb0 {j}) ?_).trans
    (mul_le_mul_of_nonneg_left ?_ hp.C0)
  · refine (bd_fresh (T := {u j, u k}) hp.C0 h hH IH hv (good2_notU h hvH) (good2_witU h hvH) hF
      Finset.univ ?_ ?_ ?_ ?_).trans (le_of_eq ?_)
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact mem_br (Finset.mem_univ _)
      · rw [Finset.mem_singleton.mp ht]; exact mem_br (Finset.mem_univ _)
    · rw [Finset.disjoint_right]; intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact fun hh => huA _ (h.sub hh)
      · rw [Finset.mem_singleton.mp ht]; exact fun hh => huA _ (h.sub hh)
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact huH _
      · rw [Finset.mem_singleton.mp ht]; exact huH _
    · have h1 := huH j; have h2 := huH k
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Or.inr ⟨u k, mem_br (Finset.mem_univ _), hne.symm, by omega, hsh⟩
      · rw [Finset.mem_singleton.mp ht]
        exact Or.inr ⟨u j, mem_br (Finset.mem_univ _), hne, by omega, hsh.symm⟩
    · rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  · simp only [Finset.sum_const_zero, mul_zero]
    linarith [hp.r2]

/-- Admissible state after a branch, with unchanged credits. -/
lemma good2_fresh_state (h : Good2 C H σ U) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u) (S : Finset (Fin 3)) :
    Good2 C H (brSt σ v (S.image u)) U := by
  refine good2_br h (fun p hp => ?_) ?_ (fun u0 hu => ?_) h.hU (fun u0 hu => good2_witU h hvH u0 hu _)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    have := height_parent_lt (hF.wire j (Finset.mem_univ _)); omega
  · have := freshSt_inv h.inv hv hF S
    rwa [freshSt_of_subset σ (Finset.subset_univ S) hF.wire] at this
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => good2_notU h hvH (e ▸ hu), h.sub hu⟩)

lemma fresh_mu (hv : v ∈ σ.A) {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u)
    (S : Finset (Fin 3)) : mu 19 (brSt σ v (S.image u)) < mu 19 σ := by
  refine brSt_mu hv (fun p hp => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact parent_lt (hF.wire j (Finset.mem_univ _))
  · have a := Finset.card_image_le (s := S) (f := u)
    have b : S.card ≤ 3 := by simpa using Finset.card_le_univ S
    omega

lemma cphi_br_le (hv : v ∈ σ.A) (S : Finset (Fin 3)) (u : Fin 3 → Fin G) :
    cphi s κ (brSt σ v (S.image u)) U ≤ cphi s κ σ U - 1 + (S.card : ℝ) := by
  have h1 := brSt_pot (s := s) (P := S.image u) hv
  have h2 : (((S.image u).card : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
  unfold cphi; linarith

/-- Rule (iv): a parent sharing a grandparent with a parent of another height-`H` gate. -/
lemma rule_iv (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (hL : IsStrictlyLayered C)
    (hgates : ∀ g, IsMaj (C.gateFn g) ∨ LocalCert s (C.gateFn g) Finset.univ cs)
    (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    (hM : IsMaj (C.gateFn v)) {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u)
    (huH : ∀ j, gateHeight C (u j) + 1 = H) {j₀ : Fin 3} {w g' : Fin G} (hw : w ∈ σ.A) (hwv : w ≠ v)
    (hwH : gateHeight C w = H) {k₀ : Fin 3} (hk : pw C w k₀ = gw g') (hsh : Shares C (u j₀) g') :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have huA : ∀ j, u j ∉ σ.A := fun j => parent_not_mem h.inv hv (hF.wire j (Finset.mem_univ _))
  have hstep : ∀ e : ℝ, (∀ S : Finset (Fin 3), j₀ ∈ S → tM s C x (brSt σ v (S.image u)) ≤
      C₀ * (cphi s κ (brSt σ v (S.image u)) U + e)) →
      (3 * p₁ + 3 * t₁ - 1) + (p₁ + t₁) * e ≤ 0 → tM s C x σ ≤ C₀ * cphi s κ σ U := by
    intro e he hle
    refine (maj_step_slot (e := e) hp h hH IH hv (good2_notU h hvH) (good2_witU h hvH) (good2_max h hvH) hF
      hM j₀ (fun S hS => ?_)).trans (mul_le_mul_of_nonneg_left (by linarith) hp.C0)
    exact (he S hS).trans (mul_le_mul_of_nonneg_left (by linarith [cphi_br_le (s := s) (κ := κ) (U := U) hv S u])
      hp.C0)
  have hwS : ∀ S : Finset (Fin 3), w ∈ (brSt σ v (S.image u)).A := fun S =>
    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, hw⟩)
  rcases hgates w with hMw | hCw
  · refine hstep (3 * p₁ + 3 * t₁ - 1 - 2 * κ * (p₁ + t₁)) (fun S hS => ?_) hp.r4
    have hG := good2_fresh_state h hv hvH hF S
    have hm := fresh_mu hv hF S
    refine (rule_partner hp hL hG hH (fun H' τ U' hτ => IH H' τ U' (hτ.trans hm)) (hwS S) hwH hMw (y := u j₀)
      (mem_br hS) (fun hh => huA j₀ (h.sub hh)) (huH j₀) hk hsh).trans
      (mul_le_mul_of_nonneg_left (by linarith) hp.C0)
  · refine hstep (cs - 1) (fun S hS => ?_) hp.r5
    have hG := good2_fresh_state h hv hvH hF S
    have hm := fresh_mu hv hF S
    obtain ⟨u', hF', -⟩ := good2_parents hL hG hH (hwS S) hwH
    refine (star_step hp.C0 hG hH (fun H' τ U' hτ => IH H' τ U' (hτ.trans hm)) (hwS S)
      (good2_notU hG hwH) (good2_witU hG hwH) (good2_max hG hwH) hF' hCw).trans
      (mul_le_mul_of_nonneg_left (by linarith) hp.C0)

/-- Rule (v), two-layer case: all three parents are majority gates and the nine grandparents are
distinct and fresh. -/
lemma rule_v_maj (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    (hM : IsMaj (C.gateFn v)) {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u)
    (huH : ∀ j, gateHeight C (u j) + 1 = H) (hMu : ∀ j, IsMaj (C.gateFn (u j)))
    {g : Fin 3 × Fin 3 → Fin G} (hg : ∀ j k, pw C (u j) k = gw (g (j, k)))
    (hgH : ∀ e, gateHeight C (g e) + 2 = H) (hinj : Function.Injective g) (hgB : ∀ e, g e ∉ σ.B)
    (hgd : ∀ e, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (g e) w) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have hun := fun j => Finset.mem_univ (α := Fin 3) j
  have huA : ∀ j, u j ∉ σ.A := fun j => parent_not_mem h.inv hv (hF.wire j (hun j))
  have hF2 : Fresh2 C σ v u g := by
    refine ⟨fun j => hF.wire j (hun j), hg, fun j k e => hF.inj j (hun j) k (hun k) e, hinj,
      fun j => by rw [huH, hvH], fun e => by rw [hgH, hvH], fun j w hw e => ?_, fun j => hF.noDesc j (hun j),
      hgB, hgd⟩
    rcases Finset.mem_union.mp hw with hw | hw
    · exact huA j (e ▸ Finset.mem_of_mem_erase hw)
    · exact hF.notB j (hun j) (e ▸ hw)
  have ht := tM_two_layer s hp.d1 C x hv (Finset.disjoint_left.mp h.inv.1 hv) (good2_max h hvH) hF2 hM hMu lam
    hp.lam1 hp.lamsum hp.amp0
  have hb : ∀ T : Finset (Fin 3 × Fin 3), tM s C x (st2 σ v g T) ≤ C₀ * (cphi s κ σ U - 1 + (T.card : ℝ)) := by
    intro T
    have hT9 : T.card ≤ 9 := by
      have h1 := Finset.card_le_univ T
      rw [Fintype.card_prod, Fintype.card_fin] at h1; exact h1
    have himg : (T.image g).card ≤ T.card := Finset.card_image_le
    have hanc : ∀ e, ProperAnc C (g e) v := fun e =>
      Relation.TransGen.trans (parent_properAnc (hg e.1 e.2)) (parent_properAnc (hF.wire e.1 (hun _)))
    have := bd_br (P := T.image g) (T := ∅) (k := (T.card : ℝ)) hp.C0 h hH IH hv (good2_notU h hvH) (good2_witU h hvH)
      (fun p hp => by
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp
        exact (parent_lt (hg e.1 e.2)).trans (parent_lt (hF.wire e.1 (hun _))))
      (fun p hp => by obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp; have := hgH e; omega)
      (himg.trans hT9)
      (frontierInv_br h.inv hv
        (fun p hp => by obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp; exact hanc e)
        (fun p hp => by obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp; exact hgB e)
        (fun p hp => by obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp; exact hgd e)
        (fun p hp q hq hanc => by
          obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hq
          have := gateHeight_lt_of_properAnc C hanc
          have := hgH e; have := hgH e'; omega))
      (Finset.empty_subset _) (Finset.disjoint_empty_right _) (by simp) (by simp)
      (Nat.cast_le.mpr himg)
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero] at this
    exact this
  set amp := brAmp (1 - 2 * s.d₂) with hamp
  set wt : Br → ℝ := fun i => amp i ^ 2 / (lam i * amp i) with hwt
  have hwt0 : ∀ i, 0 ≤ wt i := fun i =>
    div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [hp.lam1 i]) (hp.amp0 i))
  have hwt1 : ∑ i, wt i ≤ 1 := by
    rw [← hp.lamsum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := hp.lam1 i; have h2 := hp.amp0 i
    by_cases hz : amp i = 0
    · simp only [hwt]; rw [hz]; simp [← hamp, hz]
    · have hpos : 0 < amp i := lt_of_le_of_ne h2 (Ne.symm hz)
      have : wt i = amp i / lam i := by simp only [hwt]; field_simp
      rw [this]
      calc amp i / lam i ≤ amp i := div_le_self h2 h1
        _ ≤ lam i * amp i := le_mul_of_one_le_left h2 h1
  have h0 := hb ∅
  have e0 : st2 σ v g ∅ = dropSt σ v := by unfold st2 dropSt; rw [Finset.image_empty, Finset.union_empty]
  rw [e0] at h0
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at h0
  calc _ ≤ _ := ht
    _ ≤ (1 - ∑ i, wt i) * (C₀ * (cphi s κ σ U - 1)) +
        ∑ i, wt i * (C₀ * (cphi s κ σ U - 1 + ((brSupp i).card : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb _) (hwt0 i))
    _ = C₀ * (cphi s κ σ U - 1) + C₀ * ∑ i, wt i * ((brSupp i).card : ℝ) := by
        have : ∀ i, wt i * (C₀ * (cphi s κ σ U - 1 + ((brSupp i).card : ℝ))) =
            wt i * (C₀ * (cphi s κ σ U - 1)) + C₀ * (wt i * ((brSupp i).card : ℝ)) := fun i => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ C₀ * (cphi s κ σ U - 1) + C₀ * 1 := by linarith [mul_le_mul_of_nonneg_left hp.lamcost hp.C0]
    _ = _ := by ring

/-- Rule (v), mixed case: a selected non-majority parent is peeled at once. -/
lemma rule_v_mixed (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    (hM : IsMaj (C.gateFn v)) {u : Fin 3 → Fin G} (hF : FreshSlots C σ v Finset.univ u)
    (huH : ∀ j, gateHeight C (u j) + 1 = H) {j₀ : Fin 3}
    (hcert : LocalCert s (C.gateFn (u j₀)) Finset.univ cs) {g : Fin 3 → Fin G}
    (hg : ∀ k, pw C (u j₀) k = gw (g k)) (hgH : ∀ k, gateHeight C (g k) + 2 = H)
    (hs : ¬ SlotSaved C σ (u j₀)) (hsh : ∀ k, k ≠ j₀ → ¬ Shares C (u j₀) (u k))
    (hgd : ∀ e, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (g e) w) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have hun := fun j => Finset.mem_univ (α := Fin 3) j
  have huA : ∀ j, u j ∉ σ.A := fun j => parent_not_mem h.inv hv (hF.wire j (hun j))
  refine (maj_step_slot (e := cs - 1) hp h hH IH hv (good2_notU h hvH) (good2_witU h hvH) (good2_max h hvH) hF
    hM j₀ (fun S hS => ?_)).trans (mul_le_mul_of_nonneg_left (by linarith [hp.r5]) hp.C0)
  have hG := good2_fresh_state h hv hvH hF S
  have hm := fresh_mu hv hF S
  obtain ⟨hd, hB⟩ := distinct_of_not_saved hs
  have hjU : u j₀ ∉ U := fun hh => huA j₀ (h.sub hh)
  have hF' : FreshSlots C (brSt σ v (S.image u)) (u j₀) Finset.univ g := by
    refine fresh_mk (fun k _ => hg k) (fun k _ => by have := hgH k; have := huH j₀; omega) hd
      (fun k _ => hB k _ (hg k)) (fun k _ w hw hanc => ?_)
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hgd k w (Finset.mem_union_left _ hw) hanc
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨j', hj'⟩ := anc_direct hanc (by have := hgH k; have := huH j; omega)
        exact hsh j (fun e => hne (e ▸ rfl)) ⟨k, j', (hg k).trans hj'.symm⟩
    · exact hgd k w (Finset.mem_union_right _ hw) hanc
  have hmax : ∀ w ∈ (brSt σ v (S.image u)).A ∪ (brSt σ v (S.image u)).B, ¬ ProperAnc C (u j₀) w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact hF.noDesc j₀ (hun _) w (Finset.mem_union_left _ hw)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; exact hF.noSib j₀ (hun _) j (hun _)
    · exact hF.noDesc j₀ (hun _) w (Finset.mem_union_right _ hw)
  have hwU : ∀ u0 ∈ U, ∀ P, Wit C (brSt (brSt σ v (S.image u)) (u j₀) P) u0 := by
    intro u0 hu0 P
    have h0H := h.hU u0 hu0
    rcases h.wit u0 hu0 with hw | ⟨y, hy, hyu, hyH, hyS⟩
    · exact Or.inl hw
    · refine Or.inr ⟨y, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => huA j₀ (e ▸ hy),
        Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => ?_, hy⟩)⟩), hyu, hyH, hyS⟩
      rw [e] at hyH; omega
  refine (star_step hp.C0 hG hH (fun H' τ U' hτ => IH H' τ U' (hτ.trans hm)) (mem_br hS) hjU hwU hmax hF'
    hcert).trans (mul_le_mul_of_nonneg_left
      (by linarith [cphi_br_le (s := s) (κ := κ) (U := U) hv S u]) hp.C0)

/-- **Phase 2 step.** -/
theorem phase2_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (hL : IsStrictlyLayered C)
    (hgates : ∀ g, IsMaj (C.gateFn g) ∨ LocalCert s (C.gateFn g) Finset.univ cs)
    (h : Good2 C H σ U) (hH : 3 ≤ H)
    (IH : Below2 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  obtain ⟨u, hF, huH⟩ := good2_parents hL h hH hv hvH
  have hun := fun j => Finset.mem_univ (α := Fin 3) j
  rcases hgates v with hM | hC
  swap
  · exact (star_step hp.C0 h hH IH hv (good2_notU h hvH) (good2_witU h hvH) (good2_max h hvH) hF hC).trans
      (mul_le_mul_of_nonneg_left (by linarith [hp.cs1]) hp.C0)
  by_cases h1 : ∃ j₀, Wit C σ (u j₀)
  · obtain ⟨j₀, hw⟩ := h1; exact rule_i hp h hH IH hv hvH hM hF huH hw
  by_cases h2 : ∃ j k, j ≠ k ∧ Shares C (u j) (u k)
  · obtain ⟨j, k, hjk, hsh⟩ := h2; exact rule_ii hp h hH IH hv hvH hM hF huH hjk hsh
  by_cases h3 : ∃ w ∈ σ.A, w ≠ v ∧ gateHeight C w = H ∧ ∃ (k₀ : Fin 3) (g' : Fin G) (j₀ : Fin 3),
      pw C w k₀ = gw g' ∧ Shares C (u j₀) g'
  · obtain ⟨w, hw, hwv, hwH, k₀, g', j₀, hk, hsh⟩ := h3
    exact rule_iv hp hL hgates h hH IH hv hvH hM hF huH hw hwv hwH hk hsh
  push Not at h1 h2 h3
  have hns : ∀ j, ¬ SlotSaved C σ (u j) := fun j hs => h1 j (Or.inl hs)
  choose gg hgg hggH using fun j => parents_of_layered hL (u j) (by have := huH j; omega)
  have hgH : ∀ j k, gateHeight C (gg j k) + 2 = H := fun j k => by
    have := hggH j k; have := huH j; omega
  have hgd : ∀ j k, ∀ w ∈ σ.A.erase v ∪ σ.B, ¬ ProperAnc C (gg j k) w := by
    intro j k w hw hanc
    have a1 := gateHeight_lt_of_properAnc C hanc
    have a2 := hgH j k
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨hwv, hwA⟩ := Finset.mem_erase.mp hw
      have a3 := h.ht w (Finset.mem_union_left _ hwA)
      by_cases hwH : gateHeight C w = H
      · obtain ⟨c, j', hc, hgc⟩ := anc_split hanc
        have a4 : gateHeight C c + 1 = H := by
          obtain ⟨g₁, h₁, h₂⟩ := layered_parent hL w (by omega) j'
          rw [gw_inj (hc.symm.trans h₁)]; omega
        rcases hgc with rfl | hgc
        · omega
        · obtain ⟨k', hk'⟩ := anc_direct hgc (by omega)
          exact h3 w hwA hwv hwH j' c j hc ⟨k, k', (hgg j k).trans hk'.symm⟩
      · obtain ⟨k', hk'⟩ := anc_direct hanc (by omega)
        have hwu : w ≠ u j := fun e =>
          parent_not_mem h.inv hv (hF.wire j (hun j)) (e ▸ hwA)
        exact h1 j (Or.inr ⟨w, hwA, hwu, by have := huH j; omega, ⟨k, k', (hgg j k).trans hk'.symm⟩⟩)
    · have := h.hB w hw; omega
  by_cases hall : ∀ j, IsMaj (C.gateFn (u j))
  · refine rule_v_maj (g := fun e => gg e.1 e.2) hp h hH IH hv hvH hM hF huH hall (fun j k => hgg j k)
      (fun e => hgH _ _) ?_ (fun e => (distinct_of_not_saved (hns e.1)).2 e.2 _ (hgg _ _))
      (fun e => hgd _ _)
    rintro ⟨j, k⟩ ⟨j', k'⟩ he
    dsimp only at he
    by_cases hj : j = j'
    · subst hj
      rw [(distinct_of_not_saved (hns j)).1 k k' (by rw [hgg, hgg, he])]
    · exact absurd ⟨k, k', by rw [hgg, hgg, he]⟩ (h2 j j' hj)
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact rule_v_mixed (g := gg j₀) hp h hH IH hv hvH hM hF huH ((hgates (u j₀)).resolve_left hj₀) (hgg j₀)
      (hgH j₀) (hns j₀) (fun k hk => h2 j₀ k hk.symm) (hgd j₀)

end Main

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
