import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.LayeredPhase2Main

/-!
# The Credit-Graph Induction for Strictly Layered Circuits

`PairRule` isolates the only step that differs between Theorems 6 and 7: an isolated pair of gates
sharing exactly one parent. `layered_potential_bound` proves the credited potential bound for all
admissible states from the numerical hypotheses, the local certificates and a pair rule.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- The state in which the wire `z` is revealed. -/
def addB {n G : ℕ} (σ : FrontierState n G) (z : Fin G) : FrontierState n G := ⟨σ.A, insert z σ.B, σ.I⟩

/-- An isolated pair: `a, b ∈ A` share exactly the parent `z`, and their other parents are fresh. -/
structure PairData {n G : ℕ} (C : BoolCircuit n 3 G) (σ : FrontierState n G) (a b z : Fin G)
    (ja jb : Fin 3) (ua ub : Fin 3 → Fin G) : Prop where
  inv : FrontierInv C σ
  ha : a ∈ σ.A
  hb : b ∈ σ.A
  hab : a ≠ b
  az : a ≠ z
  bz : b ≠ z
  wa : pw C a ja = gw z
  wb : pw C b jb = gw z
  topa : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C a w
  topa' : ∀ w ∈ (addB σ z).A ∪ (addB σ z).B, ¬ ProperAnc C a w
  topb' : ∀ Sa : Finset (Fin 3), ja ∉ Sa → ∀ w ∈ (brSt (addB σ z) a (Sa.image ua)).A ∪
    (brSt (addB σ z) a (Sa.image ua)).B, ¬ ProperAnc C b w
  fa : FreshSlots C σ a (Finset.univ.erase ja) ua
  fa' : FreshSlots C (addB σ z) a (Finset.univ.erase ja) ua
  fb' : ∀ Sa : Finset (Fin 3), ja ∉ Sa →
    FreshSlots C (brSt (addB σ z) a (Sa.image ua)) b (Finset.univ.erase jb) ub

/-- The pair rule: the bounds for all states reached from an isolated pair imply the bound for the
pair itself, with the two possible credits `2 κ` to spare. -/
def PairRule (s : NoiseSplit) (κ C₀ : ℝ) (Gs : Set ((Fin 3 → Bool) → Bool)) : Prop :=
  ∀ (n G : ℕ) (C : BoolCircuit n 3 G) (x : Fin n → Bool) (σ : FrontierState n G) (a b z : Fin G)
    (ja jb : Fin 3) (ua ub : Fin 3 → Fin G), C.gateFn a ∈ Gs → C.gateFn b ∈ Gs →
    PairData C σ a b z ja jb ua ub → PairData C σ b a z jb ja ub ua → ∀ P : ℝ,
    (∀ Sa : Finset (Fin 3), ja ∉ Sa →
      tM s C x (brSt σ a (Sa.image ua)) ≤ C₀ * (P - 1 + (Sa.card : ℝ))) →
    (∀ Sb : Finset (Fin 3), jb ∉ Sb →
      tM s C x (brSt σ b (Sb.image ub)) ≤ C₀ * (P - 1 + (Sb.card : ℝ))) →
    (∀ Sa Sb : Finset (Fin 3), ja ∉ Sa → jb ∉ Sb →
      tM s C x (brSt (brSt (addB σ z) a (Sa.image ua)) b (Sb.image ub)) ≤
        C₀ * (P - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂)) →
    (∀ Sa Sb : Finset (Fin 3), ja ∉ Sa → jb ∉ Sb →
      tM s C x (brSt (brSt (addB σ z) b (Sb.image ub)) a (Sa.image ua)) ≤
        C₀ * (P - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂)) →
    tM s C x σ ≤ C₀ * (P - 2 * κ)

/-- The credited bound for `Good1` states of measure below `N`. -/
def Below1 {n G : ℕ} (s : NoiseSplit) (C : BoolCircuit n 3 G) (x : Fin n → Bool) (κ C₀ : ℝ) (N : ℕ) :
    Prop :=
  ∀ (H : ℕ) (σ : FrontierState n G) (U : Finset (Fin G)), mu 19 σ < N → 2 ≤ H → Good1 C H σ U →
    tM s C x σ ≤ C₀ * cphi s κ σ U

section Phase1

variable {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit} {x : Fin n → Bool} {κ cs C₀ p₁ t₁ : ℝ}
  {lam : Br → ℝ} {σ : FrontierState n G} {U : Finset (Fin G)} {v : Fin G} {H : ℕ}

lemma cphi_open_three (hκ : 0 ≤ κ) (hv : v ∈ σ.A) :
    cphi s κ (openSt C σ v) (U.erase v) ≤ cphi s κ σ U - 1 + 3 * s.η₂ + κ := by
  have := cphi_open (s := s) (C := C) (U := U) hκ hv (k := 3) (new_card_le C σ v)
  push_cast at this; linarith

/-- Opening a gate with a repeated or observed parent. -/
lemma saved_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (IH : Below1 s C x κ C₀ (mu 19 σ)) (hv : v ∈ σ.A) (hvH : gateHeight C v = H)
    (hs : SlotSaved C σ v) : tM s C x σ ≤ C₀ * (cphi s κ σ U - 1 + 2 * s.η₂ + κ) := by
  refine (tM_open1 hp.d1 h.inv hv (h.isTop hvH)).trans ((IH H _ _ (openSt_mu (by norm_num) hv) hH
    (good1_open h hv hvH)).trans (mul_le_mul_of_nonneg_left ?_ hp.C0))
  have := cphi_open (s := s) (C := C) (U := U) hp.κ0 hv (k := 2) (new_card_le_of_saved C σ v hs)
  push_cast at this; linarith

/-- A gate sharing parents with two other gates: open all three. -/
lemma triple_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (IH : Below1 s C x κ C₀ (mu 19 σ)) {r y : Fin G} (hv : v ∈ σ.A) (hr : r ∈ σ.A) (hy : y ∈ σ.A)
    (hvH : gateHeight C v = H) (hrH : gateHeight C r = H) (hyH : gateHeight C y = H)
    (hrv : r ≠ v) (hyv : y ≠ v) (hry : r ≠ y) (hsr : Shares C r v) (hsy : Shares C y v) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have g1 := good1_open h hv hvH
  have m1 : mu 19 (openSt C σ v) < mu 19 σ := openSt_mu (by norm_num) hv
  have r1 : r ∈ (openSt C σ v).A := Finset.mem_erase.mpr ⟨hrv, hr⟩
  have y1 : y ∈ (openSt C σ v).A := Finset.mem_erase.mpr ⟨hyv, hy⟩
  have g2 := good1_open g1 r1 hrH
  have m2 : mu 19 (openSt C (openSt C σ v) r) < mu 19 (openSt C σ v) := openSt_mu (by norm_num) r1
  have y2 : y ∈ (openSt C (openSt C σ v) r).A := Finset.mem_erase.mpr ⟨hry.symm, y1⟩
  have s1 := tM_open1 (x := x) hp.d1 h.inv hv (h.isTop hvH)
  have s2 := tM_open1 (x := x) hp.d1 g1.inv r1 (g1.isTop hrH)
  have s3 := saved_step hp g2 hH (fun H' τ U' hτ => IH H' τ U' (hτ.trans (m2.trans m1))) y2 hyH
    (slotSaved_open (slotSaved_open_of_shares hsy))
  refine (s1.trans (s2.trans s3)).trans (mul_le_mul_of_nonneg_left ?_ hp.C0)
  have c1 := cphi_open_three (s := s) (C := C) (U := U) hp.κ0 hv
  have c2 := cphi_open (s := s) (C := C) (U := U.erase v) hp.κ0 r1 (k := 2)
    (new_card_le_of_saved C _ r (slotSaved_open_of_shares hsr))
  push_cast at c2
  linarith [hp.trip]

/-- A pair sharing at least two parents. -/
lemma pair_two_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (IH : Below1 s C x κ C₀ (mu 19 σ)) {y : Fin G} (hv : v ∈ σ.A) (hy : y ∈ σ.A)
    (hvH : gateHeight C v = H) (hyH : gateHeight C y = H) (hyv : y ≠ v)
    {j j' i i' : Fin 3} (hjj : j ≠ j') (h1 : pw C y j = pw C v i) (h2 : pw C y j' = pw C v i') :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have g1 := good1_open h hv hvH
  have m1 : mu 19 (openSt C σ v) < mu 19 σ := openSt_mu (by norm_num) hv
  have y1 : y ∈ (openSt C σ v).A := Finset.mem_erase.mpr ⟨hyv, hy⟩
  have g2 := good1_open g1 y1 hyH
  have m2 : mu 19 (openSt C (openSt C σ v) y) < mu 19 (openSt C σ v) := openSt_mu (by norm_num) y1
  have s1 := tM_open1 (x := x) hp.d1 h.inv hv (h.isTop hvH)
  have s2 := tM_open1 (x := x) hp.d1 g1.inv y1 (g1.isTop hyH)
  refine (s1.trans (s2.trans (IH H _ _ (m2.trans m1) hH g2))).trans (mul_le_mul_of_nonneg_left ?_ hp.C0)
  have c1 := cphi_open_three (s := s) (C := C) (U := U) hp.κ0 hv
  have c2 := cphi_open (s := s) (C := C) (U := U.erase v) hp.κ0 y1 (k := 1)
    (new_card_le_of_two _ y hjj (slotKnown_open_of_shares h1) (slotKnown_open_of_shares h2))
  push_cast at c2
  linarith [hp.saved]

lemma slotSaved_eraseB {A' : Finset (Fin G)} {g u : Fin G} (hg : gateHeight C u ≤ gateHeight C g)
    (h : SlotSaved C σ u) : SlotSaved C ⟨A', σ.B.erase g, σ.I⟩ u := by
  rcases h with h | ⟨j, ⟨g', hg', hj⟩ | h⟩
  · exact Or.inl h
  · refine Or.inr ⟨j, Or.inl ⟨g', Finset.mem_erase.mpr ⟨?_, hg'⟩, hj⟩⟩
    rintro rfl; have := height_parent_lt hj; omega
  · exact Or.inr ⟨j, Or.inr h⟩

/-- Moving a gate of `B` of height at least that of the credited gates. -/
lemma good1_halfB (h : Good1 C H σ U) {g : Fin G} (hg : g ∈ σ.B) (hgU : U.Nonempty → H ≤ gateHeight C g)
    (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C g w) :
    Good1 C H ⟨σ.A, σ.B.erase g, σ.I⟩ U ∧ Good1 C H ⟨insert g σ.A, σ.B.erase g, σ.I⟩ U := by
  have hs : ∀ u ∈ U, ∀ A', SlotSaved C σ u → SlotSaved C ⟨A', σ.B.erase g, σ.I⟩ u := fun u hu A' hh =>
    slotSaved_eraseB (by rw [h.hU u hu]; exact hgU ⟨u, hu⟩) hh
  refine ⟨⟨frontierInv_dropB h.inv g, fun w hw => h.ht w ?_, h.sub, h.hU, fun u hu => ?_⟩,
    ⟨frontierInv_half h.inv hg hmax, fun w hw => h.ht w ?_, fun u hu => Finset.mem_insert_of_mem (h.sub hu),
      h.hU, fun u hu => ?_⟩⟩
  · rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_union_left _ hw
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hw)
  · rcases h.wit u hu with hh | hh
    · exact Or.inl (hs u hu _ hh)
    · exact Or.inr hh
  · rcases Finset.mem_union.mp hw with hw | hw
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_union_right _ hg
      · exact Finset.mem_union_left _ hw
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hw)
  · rcases h.wit u hu with hh | ⟨y, hy, hh⟩
    · exact Or.inl (hs u hu _ hh)
    · exact Or.inr ⟨y, Finset.mem_insert_of_mem hy, hh⟩

lemma halfB_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (IH : Below1 s C x κ C₀ (mu 19 σ)) {g : Fin G} (hg : g ∈ σ.B)
    (hgU : U.Nonempty → H ≤ gateHeight C g) (hmax : ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C g w) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have hgA : g ∉ σ.A := Finset.disjoint_right.mp h.inv.1 hg
  obtain ⟨g1, g2⟩ := good1_halfB h hg hgU hmax
  exact step_halfB hp.C0 hg hgA hmax (IH H _ _ (mu_lt_dropB (by norm_num) hg) hH g1)
    (IH H _ _ (mu_lt_halfB (by norm_num) hg hgA) hH g2)

/-- Structural data of an isolated pair sharing exactly one parent. -/
lemma pairData_of (hL : IsStrictlyLayered C) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (hB : ∀ g ∈ σ.B, gateHeight C g ≠ H) (hns : ∀ w ∈ σ.A, gateHeight C w = H → ¬ SlotSaved C σ w)
    {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G} (ha : a ∈ σ.A) (hb : b ∈ σ.A) (hab : a ≠ b)
    (haH : gateHeight C a = H) (hbH : gateHeight C b = H)
    (hua : ∀ j, pw C a j = gw (ua j)) (hub : ∀ j, pw C b j = gw (ub j)) (hza : ua ja = z) (hzb : ub jb = z)
    (hiso : ∀ w ∈ σ.A, gateHeight C w = H → w ≠ a → w ≠ b → ¬ Shares C a w ∧ ¬ Shares C b w)
    (hone : ∀ j j', ua j = ub j' → j = ja ∧ j' = jb) : PairData C σ a b z ja jb ua ub := by
  have lvl : ∀ {v g : Fin G} {j : Fin 3}, gateHeight C v = H → pw C v j = gw g → gateHeight C g + 1 = H := by
    intro v g j hvH hg
    obtain ⟨g', hg', hH'⟩ := layered_parent hL v (by omega) j
    rw [gw_inj (hg.symm.trans hg'), hH', hvH]
  have hzH : gateHeight C z + 1 = H := lvl haH (hza ▸ hua ja)
  have uaH := fun j => lvl haH (hua j)
  have ubH := fun j => lvl hbH (hub j)
  obtain ⟨da, dBa⟩ := distinct_of_not_saved (hns a ha haH)
  obtain ⟨db, dBb⟩ := distinct_of_not_saved (hns b hb hbH)
  have hle : ∀ w ∈ σ.A ∪ σ.B, gateHeight C w ≤ H := h.ht
  have topg : ∀ v : Fin G, gateHeight C v = H → ∀ w, gateHeight C w ≤ H → ¬ ProperAnc C v w :=
    fun v hv w hw hanc => by have := gateHeight_lt_of_properAnc C hanc; omega
  have hle' : ∀ w ∈ (addB σ z).A ∪ (addB σ z).B, gateHeight C w ≤ H := fun w hw => by
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hle w (Finset.mem_union_left _ hw)
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · omega
      · exact hle w (Finset.mem_union_right _ hw)
  have hle2 : ∀ Sa : Finset (Fin 3), ∀ w ∈ (brSt (addB σ z) a (Sa.image ua)).A ∪
      (brSt (addB σ z) a (Sa.image ua)).B, gateHeight C w ≤ H := fun Sa w hw => by
    rcases Finset.mem_union.mp hw with hw | hw
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact hle w (Finset.mem_union_left _ (Finset.mem_of_mem_erase hw))
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw; have := uaH j; omega
    · exact hle' w (Finset.mem_union_right _ hw)
  -- descendants of fresh parents of `a`
  have desca : ∀ j, j ≠ ja → ∀ w ∈ σ.A.erase a ∪ σ.B, ¬ ProperAnc C (ua j) w := by
    intro j hj w hw hanc
    have h1 := gateHeight_lt_of_properAnc C hanc
    have h2 := uaH j
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨hwa, hwA⟩ := Finset.mem_erase.mp hw
      have h3 := hle w (Finset.mem_union_left _ hwA)
      obtain ⟨j', hj'⟩ := anc_direct hanc (by omega)
      by_cases hwb : w = b
      · subst hwb
        exact hj (hone j j' (gw_inj (hj'.symm.trans (hub j')))).1
      · exact (hiso w hwA (by omega) hwa hwb).1 ⟨j, j', (hua j).trans hj'.symm⟩
    · have h3 := hle w (Finset.mem_union_right _ hw)
      exact hB w hw (by omega)
  have descb : ∀ j, j ≠ jb → ∀ w ∈ (σ.A.erase a).erase b ∪ σ.B, ¬ ProperAnc C (ub j) w := by
    intro j hj w hw hanc
    have h1 := gateHeight_lt_of_properAnc C hanc
    have h2 := ubH j
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨hwb, hw⟩ := Finset.mem_erase.mp hw
      obtain ⟨hwa, hwA⟩ := Finset.mem_erase.mp hw
      have h3 := hle w (Finset.mem_union_left _ hwA)
      obtain ⟨j', hj'⟩ := anc_direct hanc (by omega)
      exact (hiso w hwA (by omega) hwa hwb).2 ⟨j, j', (hub j).trans hj'.symm⟩
    · have h3 := hle w (Finset.mem_union_right _ hw)
      exact hB w hw (by omega)
  have lowz : ∀ g : Fin G, gateHeight C g + 1 = H → ¬ ProperAnc C g z := fun g hg hanc => by
    have := gateHeight_lt_of_properAnc C hanc; omega
  refine ⟨h.inv, ha, hb, hab, fun e => ?_, fun e => ?_, hza ▸ hua ja, hzb ▸ hub jb,
    fun w hw => topg a haH w (hle w hw), fun w hw => topg a haH w (hle' w hw),
    fun Sa _ w hw => topg b hbH w (hle2 Sa w hw), ?_, ?_, fun Sa hSa => ?_⟩
  · rw [e] at haH; omega
  · rw [e] at hbH; omega
  · exact fresh_mk (fun j _ => hua j) (fun j _ => by rw [uaH, haH]) da (fun j _ => dBa j _ (hua j))
      (fun j hj => desca j (Finset.ne_of_mem_erase hj))
  · refine fresh_mk (fun j _ => hua j) (fun j _ => by rw [uaH, haH]) da (fun j hj hh => ?_)
      (fun j hj w hw => ?_)
    · rcases Finset.mem_insert.mp hh with e | hh
      · exact (Finset.ne_of_mem_erase hj) (da j ja (by rw [hua, hua, e, hza]))
      · exact dBa j _ (hua j) hh
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact desca j (Finset.ne_of_mem_erase hj) w (Finset.mem_union_left _ hw)
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact lowz _ (uaH j)
        · exact desca j (Finset.ne_of_mem_erase hj) w (Finset.mem_union_right _ hw)
  · refine fresh_mk (fun j _ => hub j) (fun j _ => by rw [ubH, hbH]) db (fun j hj hh => ?_)
      (fun j hj w hw => ?_)
    · rcases Finset.mem_insert.mp hh with e | hh
      · exact (Finset.ne_of_mem_erase hj) (db j jb (by rw [hub, hub, e, hzb]))
      · exact dBb j _ (hub j) hh
    · rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨hwb, hw⟩ := Finset.mem_erase.mp hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact descb j (Finset.ne_of_mem_erase hj) w
            (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwb, hw⟩))
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
          intro hanc
          have := gateHeight_lt_of_properAnc C hanc; have := uaH i; have := ubH j; omega
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact lowz _ (ubH j)
        · exact descb j (Finset.ne_of_mem_erase hj) w (Finset.mem_union_right _ hw)

/-- Replacing one gate of an isolated pair; credits on the pair are cleared. -/
lemma pair_state_one (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (IH : Below1 s C x κ C₀ (mu 19 σ)) {a b : Fin G} {ja : Fin 3} {ua : Fin 3 → Fin G}
    (ha : a ∈ σ.A) (haH : gateHeight C a = H) (hua : ∀ j, pw C a j = gw (ua j))
    (hiso : ∀ w ∈ σ.A, gateHeight C w = H → w ≠ a → w ≠ b → ¬ Shares C a w)
    (hF : FreshSlots C σ a (Finset.univ.erase ja) ua) (Sa : Finset (Fin 3)) (hSa : ja ∉ Sa) :
    tM s C x (brSt σ a (Sa.image ua)) ≤
      C₀ * (cphi s κ σ ((U.erase a).erase b) - 1 + (Sa.card : ℝ)) := by
  have hSF : Sa ⊆ Finset.univ.erase ja := fun j hj =>
    Finset.mem_erase.mpr ⟨fun e => hSa (e ▸ hj), Finset.mem_univ _⟩
  have hinv : FrontierInv C (brSt σ a (Sa.image ua)) := by
    have := freshSt_inv h.inv ha hF Sa
    rwa [freshSt_of_subset σ hSF hF.wire] at this
  have himg : (Sa.image ua).card ≤ Sa.card := Finset.card_image_le
  have hS3 : Sa.card ≤ 3 := by simpa using Finset.card_le_univ Sa
  have hmem : ∀ u0 ∈ (U.erase a).erase b, u0 ≠ b ∧ u0 ≠ a ∧ u0 ∈ U := fun u0 hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hu
    obtain ⟨h2, h3⟩ := Finset.mem_erase.mp h2; exact ⟨h1, h2, h3⟩
  have hg : Good1 C H (brSt σ a (Sa.image ua)) ((U.erase a).erase b) := by
    refine ⟨hinv, fun w hw => ?_, fun u0 hu => ?_, fun u0 hu => h.hU u0 (hmem u0 hu).2.2, fun u0 hu => ?_⟩
    · rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_union.mp hw with hw | hw
        · exact h.ht w (Finset.mem_union_left _ (Finset.mem_of_mem_erase hw))
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
          have := height_parent_lt (hua j); omega
      · exact h.ht w (Finset.mem_union_right _ hw)
    · obtain ⟨-, h2, h3⟩ := hmem u0 hu
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2, h.sub h3⟩)
    · obtain ⟨h1, h2, h3⟩ := hmem u0 hu
      exact wit_br _ (h.wit u0 h3) (Or.inr fun hh => hiso u0 (h.sub h3) (h.hU u0 h3) h2 h1 hh.symm)
  refine (IH H _ _ (brSt_mu ha (fun p hp => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact parent_lt (hua j)) (by omega)) hH hg).trans
    (mul_le_mul_of_nonneg_left ?_ hp.C0)
  have h1 := brSt_pot (s := s) (P := Sa.image ua) ha
  have h2 : (((Sa.image ua).card : ℕ) : ℝ) ≤ (Sa.card : ℝ) := by exact_mod_cast himg
  unfold cphi; linarith

/-- Replacing both gates of an isolated pair after revealing the shared parent. -/
lemma pair_state_two (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) (h : Good1 C H σ U) (hH : 2 ≤ H)
    (IH : Below1 s C x κ C₀ (mu 19 σ)) {a b z : Fin G} {ja jb : Fin 3} {ua ub : Fin 3 → Fin G}
    (D : PairData C σ a b z ja jb ua ub) (haH : gateHeight C a = H) (hbH : gateHeight C b = H)
    (hua : ∀ j, pw C a j = gw (ua j)) (hub : ∀ j, pw C b j = gw (ub j))
    (hiso : ∀ w ∈ σ.A, gateHeight C w = H → w ≠ a → w ≠ b → ¬ Shares C a w ∧ ¬ Shares C b w)
    (Sa Sb : Finset (Fin 3)) (hSa : ja ∉ Sa) (hSb : jb ∉ Sb) :
    tM s C x (brSt (brSt (addB σ z) a (Sa.image ua)) b (Sb.image ub)) ≤
      C₀ * (cphi s κ σ ((U.erase a).erase b) - 2 + (Sa.card : ℝ) + (Sb.card : ℝ) + s.η₂) := by
  have hSFa : Sa ⊆ Finset.univ.erase ja := fun j hj =>
    Finset.mem_erase.mpr ⟨fun e => hSa (e ▸ hj), Finset.mem_univ _⟩
  have hSFb : Sb ⊆ Finset.univ.erase jb := fun j hj =>
    Finset.mem_erase.mpr ⟨fun e => hSb (e ▸ hj), Finset.mem_univ _⟩
  have hza : ProperAnc C z a := parent_properAnc D.wa
  have hzlt : z < a := parent_lt D.wa
  have hzH : gateHeight C z < gateHeight C a := height_parent_lt D.wa
  have i0 : FrontierInv C (addB σ z) := by
    refine ⟨?_, fun a' ha' b' hb' => ?_⟩
    · unfold addB; dsimp only
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hz => D.inv.2 z hz a (Finset.mem_union_left _ D.ha) hza, D.inv.1⟩
    · rcases Finset.mem_union.mp hb' with hb' | hb'
      · exact D.inv.2 a' ha' b' (Finset.mem_union_left _ hb')
      · rcases Finset.mem_insert.mp hb' with rfl | hb'
        · exact fun hh => D.inv.2 a' ha' a (Finset.mem_union_left _ D.ha) (Relation.TransGen.trans hh hza)
        · exact D.inv.2 a' ha' b' (Finset.mem_union_right _ hb')
  have ha0 : a ∈ (addB σ z).A := D.ha
  set τ := brSt (addB σ z) a (Sa.image ua) with hτ
  have i1 : FrontierInv C τ := by
    have := freshSt_inv i0 ha0 D.fa' Sa
    rwa [freshSt_of_subset _ hSFa D.fa'.wire] at this
  have hb1 : b ∈ τ.A := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨D.hab.symm, D.hb⟩)
  have i2 : FrontierInv C (brSt τ b (Sb.image ub)) := by
    have := freshSt_inv i1 hb1 (D.fb' Sa hSa) Sb
    rwa [freshSt_of_subset _ hSFb (D.fb' Sa hSa).wire] at this
  have himga : (Sa.image ua).card ≤ Sa.card := Finset.card_image_le
  have himgb : (Sb.image ub).card ≤ Sb.card := Finset.card_image_le
  have hS3a : Sa.card ≤ 3 := by simpa using Finset.card_le_univ Sa
  have hS3b : Sb.card ≤ 3 := by simpa using Finset.card_le_univ Sb
  have m1 : mu 19 τ < mu 19 σ := by
    refine mu_lt_of_replace (N := 9) (by norm_num) D.ha (Sa.image ua) {z} (fun p hp => ?_)
      (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hzlt)
      (by rw [Finset.card_singleton]; omega) (Finset.Subset.refl _) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact parent_lt (hua j)
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · exact Finset.mem_union_left _ hw
  have m2 : mu 19 (brSt τ b (Sb.image ub)) < mu 19 τ := brSt_mu hb1 (fun p hp => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp; exact parent_lt (hub j)) (by omega)
  have hmem : ∀ u0 ∈ (U.erase a).erase b, u0 ≠ b ∧ u0 ≠ a ∧ u0 ∈ U := fun u0 hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hu
    obtain ⟨h2, h3⟩ := Finset.mem_erase.mp h2; exact ⟨h1, h2, h3⟩
  have hg : Good1 C H (brSt τ b (Sb.image ub)) ((U.erase a).erase b) := by
    refine ⟨i2, fun w hw => ?_, fun u0 hu => ?_, fun u0 hu => h.hU u0 (hmem u0 hu).2.2, fun u0 hu => ?_⟩
    · rcases Finset.mem_union.mp hw with hw | hw
      · rcases Finset.mem_union.mp hw with hw | hw
        · rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hw) with hw | hw
          · exact h.ht w (Finset.mem_union_left _ (Finset.mem_of_mem_erase hw))
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
            have := height_parent_lt (hua j); omega
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
          have := height_parent_lt (hub j); omega
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · omega
        · exact h.ht w (Finset.mem_union_right _ hw)
    · obtain ⟨h1, h2, h3⟩ := hmem u0 hu
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h1, Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨h2, h.sub h3⟩)⟩)
    · obtain ⟨h1, h2, h3⟩ := hmem u0 hu
      have hi := hiso u0 (h.sub h3) (h.hU u0 h3) h2 h1
      have w0 : Wit C (addB σ z) u0 := by
        rcases h.wit u0 h3 with hh | hh
        · exact Or.inl (slotSaved_mono (σ := σ) (τ := addB σ z) (Finset.subset_insert _ _)
              (Finset.Subset.refl _) hh)
        · exact Or.inr hh
      exact wit_br _ (wit_br _ w0 (Or.inr fun hh => hi.1 hh.symm)) (Or.inr fun hh => hi.2 hh.symm)
  refine (IH H _ _ (m2.trans m1) hH hg).trans (mul_le_mul_of_nonneg_left ?_ hp.C0)
  have h1 := brSt_pot (s := s) (P := Sa.image ua) ha0
  have h2 := brSt_pot (s := s) (P := Sb.image ub) hb1
  have h3 : (((Sa.image ua).card : ℕ) : ℝ) ≤ (Sa.card : ℝ) := by exact_mod_cast himga
  have h4 : (((Sb.image ub).card : ℕ) : ℝ) ≤ (Sb.card : ℝ) := by exact_mod_cast himgb
  have h5 : pot s 1 (addB σ z) ≤ pot s 1 σ + s.η₂ := by
    have : ((insert z σ.B).card : ℝ) ≤ (σ.B.card : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le _ _
    have := mul_le_mul_of_nonneg_left this s.η₂_nonneg
    unfold pot addB; dsimp only; linarith
  unfold cphi; linarith

/-- **Phase 1 step.** -/
theorem phase1_step (hp : LayeredParams s κ cs C₀ p₁ t₁ lam) {Gs : Set ((Fin 3 → Bool) → Bool)}
    (hpair : PairRule s κ C₀ Gs) (hL : IsStrictlyLayered C) (hGs : ∀ g, C.gateFn g ∈ Gs)
    (h : Good1 C H σ U) (hH : 2 ≤ H) (IH : Below1 s C x κ C₀ (mu 19 σ))
    (h2 : 3 ≤ H → Good2 C H σ U → tM s C x σ ≤ C₀ * cphi s κ σ U) :
    tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have topg : ∀ v : Fin G, gateHeight C v = H → ∀ w ∈ σ.A ∪ σ.B, ¬ ProperAnc C v w :=
    fun v hv w hw hanc => by
      have := gateHeight_lt_of_properAnc C hanc; have := h.ht w hw; omega
  by_cases hB : ∃ g ∈ σ.B, gateHeight C g = H
  · obtain ⟨g, hg, hgH⟩ := hB
    exact halfB_step hp h hH IH hg (fun _ => hgH.ge) (topg g hgH)
  push Not at hB
  by_cases hs : ∃ v ∈ σ.A, gateHeight C v = H ∧ SlotSaved C σ v
  · obtain ⟨v, hv, hvH, hs⟩ := hs
    exact (saved_step hp h hH IH hv hvH hs).trans
      (mul_le_mul_of_nonneg_left (by linarith [hp.saved]) hp.C0)
  push Not at hs
  by_cases hsh : ∃ a ∈ σ.A, ∃ b ∈ σ.A, gateHeight C a = H ∧ gateHeight C b = H ∧ a ≠ b ∧ Shares C a b
  · obtain ⟨a, ha, b, hb, haH, hbH, hab, hsab⟩ := hsh
    by_cases h3 : ∃ w ∈ σ.A, gateHeight C w = H ∧ w ≠ a ∧ w ≠ b ∧ (Shares C a w ∨ Shares C b w)
    · obtain ⟨w, hw, hwH, hwa, hwb, hh | hh⟩ := h3
      · exact triple_step hp h hH IH ha hb hw haH hbH hwH hab.symm hwa hwb.symm hsab.symm hh.symm
      · exact triple_step hp h hH IH hb ha hw hbH haH hwH hab hwb hwa.symm hsab hh.symm
    push Not at h3
    obtain ⟨ua, hua, huaH⟩ := parents_of_layered hL a (by omega)
    obtain ⟨ub, hub, hubH⟩ := parents_of_layered hL b (by omega)
    obtain ⟨ja, jb, hj⟩ := hsab
    have hzz : ua ja = ub jb := gw_inj ((hua ja).symm.trans (hj.trans (hub jb)))
    obtain ⟨da, -⟩ := distinct_of_not_saved (hs a ha haH)
    obtain ⟨db, -⟩ := distinct_of_not_saved (hs b hb hbH)
    by_cases hone : ∀ j j', ua j = ub j' → j = ja ∧ j' = jb
    · have D := pairData_of hL h hH hB hs ha hb hab haH hbH hua hub rfl hzz.symm h3 hone
      have D' := pairData_of hL h hH hB hs hb ha hab.symm hbH haH hub hua hzz.symm rfl
        (fun w hw hwH hwb hwa => (h3 w hw hwH hwa hwb).symm) (fun j j' e => (hone j' j e.symm).symm)
      have hr := hpair n G C x σ a b (ua ja) ja jb ua ub (hGs a) (hGs b) D D'
        (cphi s κ σ ((U.erase a).erase b))
        (pair_state_one hp h hH IH ha haH hua (fun w hw hwH hwa hwb => (h3 w hw hwH hwa hwb).1) D.fa)
        (fun Sb hSb => by
          have := pair_state_one (b := a) hp h hH IH hb hbH hub
            (fun w hw hwH hwb hwa => (h3 w hw hwH hwa hwb).2) D'.fa Sb hSb
          rwa [Finset.erase_right_comm] at this)
        (pair_state_two hp h hH IH D haH hbH hua hub h3)
        (fun Sa Sb hSa hSb => by
          have := pair_state_two hp h hH IH D' hbH haH hub hua
            (fun w hw hwH hwb hwa => (h3 w hw hwH hwa hwb).symm) Sb Sa hSb hSa
          rw [Finset.erase_right_comm] at this
          refine this.trans (mul_le_mul_of_nonneg_left (by linarith) hp.C0))
      refine hr.trans (mul_le_mul_of_nonneg_left ?_ hp.C0)
      have c1 := card_erase_ge U a
      have c2 := card_erase_ge (U.erase a) b
      have := mul_le_mul_of_nonneg_left (by linarith : (U.card : ℝ) - 2 ≤ (((U.erase a).erase b).card : ℝ)) hp.κ0
      unfold cphi; linarith
    · push Not at hone
      obtain ⟨j, j', he, hne⟩ := hone
      have hw : pw C b j' = pw C a j := by rw [hub, hua, he]
      have hjj : jb ≠ j' := by
        rintro rfl
        have : j = ja := da j ja (by rw [hua, hua, he, hzz])
        exact hne this rfl
      exact pair_two_step hp h hH IH ha hb haH hbH hab.symm hjj hj.symm hw
  push Not at hsh
  have hU : U = ∅ := by
    apply Finset.eq_empty_of_forall_notMem; intro u hu
    have huA := h.sub hu; have huH := h.hU u hu
    rcases h.wit u hu with hh | ⟨y, hy, hyu, hyH, hh⟩
    · exact hs u huA huH hh
    · exact hsh u huA y hy huH (hyH.trans huH) hyu.symm hh
  by_cases hH3 : 3 ≤ H
  · by_cases hB' : ∃ g ∈ σ.B, gateHeight C g + 1 = H
    · obtain ⟨g, hg, hgH⟩ := hB'
      refine halfB_step hp h hH IH hg (fun hne => ?_) (fun w hw hanc => ?_)
      · rw [hU] at hne; exact absurd hne Finset.not_nonempty_empty
      · have h1 := gateHeight_lt_of_properAnc C hanc
        have h4 := h.ht w hw
        obtain ⟨j, hj⟩ := anc_direct hanc (by omega)
        rcases Finset.mem_union.mp hw with hw | hw
        · exact hs w hw (by omega) (Or.inr ⟨j, Or.inl ⟨g, hg, hj⟩⟩)
        · exact hB w hw (by omega)
    · push Not at hB'
      refine h2 hH3 ⟨h.inv, h.ht, fun g hg => ?_, fun v hv hvH => hs v hv hvH,
        fun v hv w hw hvH hwH hne => hsh v hv w hw hvH hwH hne, h.sub, ?_, h.wit⟩
      · have a := h.ht g (Finset.mem_union_right _ hg); have b := hB g hg; have c := hB' g hg; omega
      · rw [hU]; intro u hu; exact absurd hu (Finset.notMem_empty u)
  · have hH2 : H = 2 := by omega
    have := tM_terminal_two (s := s) (x := x) hp.d1 hp.C0 hp.term h.inv (hH2 ▸ h.ht)
    refine this.trans (le_of_eq ?_)
    unfold cphi; rw [hU]; simp

end Phase1

/-- **Credited potential bound** for strictly layered circuits. -/
theorem layered_potential_bound {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit} (x : Fin n → Bool)
    {κ cs C₀ p₁ t₁ : ℝ} {lam : Br → ℝ} (hp : LayeredParams s κ cs C₀ p₁ t₁ lam)
    {Gs : Set ((Fin 3 → Bool) → Bool)} (hpair : PairRule s κ C₀ Gs) (hL : IsStrictlyLayered C)
    (hGs : ∀ g, C.gateFn g ∈ Gs) (hcert : ∀ φ ∈ Gs, IsMaj φ ∨ LocalCert s φ Finset.univ cs) :
    ∀ (H : ℕ) (σ : FrontierState n G) (U : Finset (Fin G)), 2 ≤ H → Good1 C H σ U →
      tM s C x σ ≤ C₀ * cphi s κ σ U := by
  have main : ∀ N : ℕ, Below1 s C x κ C₀ N ∧ Below2 s C x κ C₀ N := by
    intro N
    induction N with
    | zero => exact ⟨fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have key : ∀ H, ∀ (σ : FrontierState n G) (U : Finset (Fin G)), mu 19 σ < N + 1 →
          (3 ≤ H → Good2 C H σ U → tM s C x σ ≤ C₀ * cphi s κ σ U) ∧
          (2 ≤ H → Good1 C H σ U → tM s C x σ ≤ C₀ * cphi s κ σ U) := by
        intro H
        induction H with
        | zero => exact fun σ U _ => ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
        | succ H ihH =>
          intro σ U hσ
          have IH1 : Below1 s C x κ C₀ (mu 19 σ) := fun H' τ U' hτ => ih1 H' τ U' (by omega)
          have IH2 : Below2 s C x κ C₀ (mu 19 σ) := fun H' τ U' hτ => ih2 H' τ U' (by omega)
          have hT2 : 3 ≤ H + 1 → Good2 C (H + 1) σ U → tM s C x σ ≤ C₀ * cphi s κ σ U := by
            intro hH h
            by_cases hV : ∃ v ∈ σ.A, gateHeight C v = H + 1
            · obtain ⟨v, hv, hvH⟩ := hV
              exact phase2_step hp hL (fun g => hcert _ (hGs g)) h hH IH2 hv hvH
            · push Not at hV
              refine (ihH σ U hσ).2 (by omega) ⟨h.inv, fun w hw => ?_, h.sub,
                fun u hu => by have := h.hU u hu; omega, h.wit⟩
              have h1 := h.ht w hw
              rcases Finset.mem_union.mp hw with hw | hw
              · have := hV w hw; omega
              · have := h.hB w hw; omega
          exact ⟨hT2, fun hH h => phase1_step hp hpair hL hGs h hH IH1 hT2⟩
      exact ⟨fun H σ U hσ hH h => (key H σ U hσ).2 hH h, fun H σ U hσ hH h => (key H σ U hσ).1 hH h⟩
  exact fun H σ U hH h => (main (mu 19 σ + 1)).1 H σ U (Nat.lt_succ_self _) hH h

/-- **Squared-sensitivity bound** `18 ln 2` for strictly layered circuits. -/
theorem layered_sqSens {n G : ℕ} {C : BoolCircuit n 3 G} {s : NoiseSplit}
    {κ cs C₀ p₁ t₁ : ℝ} {lam : Br → ℝ} (hp : LayeredParams s κ cs C₀ p₁ t₁ lam)
    (hC₀ : C₀ * s.η₂ = 9 * Real.log 2)
    {Gs : Set ((Fin 3 → Bool) → Bool)} (hpair : PairRule s κ C₀ Gs) (hL : IsStrictlyLayered C)
    (hGs : ∀ g, C.gateFn g ∈ Gs) (hcert : ∀ φ ∈ Gs, IsMaj φ ∨ LocalCert s φ Finset.univ cs)
    (x : Fin n → Bool) : squaredSensitivity C s.δ x ≤ 18 * Real.log 2 := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := sqSens_le_of_tM_all s C x (L := 9 * Real.log 2) (by nlinarith) (fun g₀ _ => by
    have hG : Good1 C (gateHeight C g₀ + 2) ⟨∅, {g₀}, ∅⟩ ∅ := by
      refine ⟨frontierInv_single C g₀, fun w hw => ?_, Finset.empty_subset _, by simp, by simp⟩
      rcases Finset.mem_union.mp hw with hw | hw
      · exact absurd hw (Finset.notMem_empty w)
      · rw [Finset.mem_singleton.mp hw]; omega
    refine (layered_potential_bound x hp hpair hL hGs hcert _ _ _ (by omega) hG).trans (le_of_eq ?_)
    rw [← hC₀]
    unfold cphi pot; simp)
  linarith

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
