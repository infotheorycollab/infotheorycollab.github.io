import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Triples

/-!
# Proposition 2: strong normality at `R = 4`, `d ≥ 6`, no weight 7, `n ≤ 19`

Analytic proof (no enumeration).  An unacceptable coordinate gives `m ∈ {4, 5, 6}` triples.
Rounding to unions of triples shows every codeword through `i` has `≥ 5` nonconstant triples,
every other codeword has `0` or `≥ 5`, and `C` is even.  The class set `V ⊆ (𝔽₂²)^m` then has
at most `4` (`m = 5`) or `8` (`m = 6`) elements, and a ball count produces a word of odd weight
at distance `≥ 5` from `C`, contradicting `R = 4`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

namespace TripleData

variable {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n} (T : TripleData C i)

theorem maj_cost (a b c : ZMod 2) :
    nz (a + (a * b + a * c + b * c)) + nz (b + (a * b + a * c + b * c)) +
      nz (c + (a * b + a * c + b * c)) = if ((a + b, a + c) : Cls) = 0 then 0 else 1 := by
  revert a b c; decide

theorem maj_flip (a b c : ZMod 2) :
    nz (a + (a * b + a * c + b * c + 1)) + nz (b + (a * b + a * c + b * c + 1)) +
      nz (c + (a * b + a * c + b * c + 1)) + (nz (a + (a * b + a * c + b * c)) +
      nz (b + (a * b + a * c + b * c)) + nz (c + (a * b + a * c + b * c))) = 3 := by
  revert a b c; decide

theorem zmod2_ite (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by
  revert a; decide

/-- **Rounding to unions of triples**, with prescribed parity. -/
theorem rounding (x : Fin n → ZMod 2) (par : Prop) [Decidable par] (hm : 1 ≤ T.m) :
    ∃ F : Finset (Fin T.m), (Even F.card ↔ par) ∧
      weight (x + T.S F) ≤ nz (x i) + max (T.h x + 1) 3 := by
  classical
  let t : Fin T.m → ZMod 2 → ℕ := fun r b => ∑ j, nz (x (T.q r j) + b)
  have hw : ∀ F : Finset (Fin T.m), weight (x + T.S F) =
      nz (x i) + ∑ r, t r (if r ∈ F then 1 else 0) := by
    intro F
    rw [T.weight_split]
    simp only [Pi.add_apply, T.S_i, T.S_q, add_zero, t]
  let maj : Fin T.m → ZMod 2 := fun r =>
    x (T.q r 0) * x (T.q r 1) + x (T.q r 0) * x (T.q r 2) + x (T.q r 1) * x (T.q r 2)
  have hcost : ∀ r, t r (maj r) = if T.cls x r = 0 then 0 else 1 := by
    intro r; simp only [t, Fin.sum_univ_three, cls, maj]; exact maj_cost _ _ _
  have hflip : ∀ r, t r (maj r + 1) + t r (maj r) = 3 := by
    intro r; simp only [t, Fin.sum_univ_three, maj]; exact maj_flip _ _ _
  have hcost1 : ∀ r, t r (maj r) ≤ 1 := by intro r; rw [hcost]; split_ifs <;> omega
  set F₀ := Finset.univ.filter fun r => maj r = 1 with hF₀
  have hι₀ : ∀ r, (if r ∈ F₀ then (1 : ZMod 2) else 0) = maj r := by
    intro r; simp only [hF₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact zmod2_ite _
  have hh : ∑ r, t r (maj r) = T.h x := by
    rw [h, hammingDistVec, Finset.card_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hcost]; simp only [Pi.zero_apply, ne_eq, ite_not]
  have hw₀ : weight (x + T.S F₀) = nz (x i) + T.h x := by
    rw [hw, ← hh]; simp only [hι₀]
  by_cases hpar : (Even F₀.card ↔ par)
  · exact ⟨F₀, hpar, by rw [hw₀]; omega⟩
  -- toggle one triple
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin T.m, (∃ r, T.cls x r ≠ 0) → T.cls x r₀ ≠ 0 := by
    by_cases hex : ∃ r, T.cls x r ≠ 0
    · obtain ⟨r, hr⟩ := hex; exact ⟨r, fun _ => hr⟩
    · exact ⟨⟨0, hm⟩, fun h => absurd h hex⟩
  let F₁ := if r₀ ∈ F₀ then F₀.erase r₀ else insert r₀ F₀
  have hι₁ : ∀ r, (if r ∈ F₁ then (1 : ZMod 2) else 0) = if r = r₀ then maj r₀ + 1 else maj r := by
    intro r
    by_cases hr : r = r₀
    · subst hr
      rw [if_pos rfl]
      have h0 := hι₀ r
      by_cases h₀ : r ∈ F₀
      · rw [if_pos h₀] at h0
        rw [if_neg (by simp [F₁, h₀]), ← h0]; decide
      · rw [if_neg h₀] at h0
        rw [if_pos (by simp [F₁, h₀]), ← h0]; decide
    · rw [if_neg hr, ← hι₀ r]
      have : r ∈ F₁ ↔ r ∈ F₀ := by
        by_cases h₀ : r₀ ∈ F₀ <;> simp [F₁, h₀, hr]
      by_cases hr' : r ∈ F₀
      · rw [if_pos hr', if_pos (this.2 hr')]
      · rw [if_neg hr', if_neg (fun h => hr' (this.1 h))]
  have hcard₁ : (Even F₁.card ↔ par) := by
    have : Even F₁.card ↔ ¬ Even F₀.card := by
      by_cases h₀ : r₀ ∈ F₀
      · simp only [F₁, if_pos h₀]
        have hpos : 1 ≤ F₀.card := Finset.card_pos.2 ⟨r₀, h₀⟩
        rw [Finset.card_erase_of_mem h₀]
        constructor
        · rintro ⟨a, ha⟩ ⟨b, hb⟩; omega
        · intro hne
          rcases Nat.even_or_odd (F₀.card - 1) with he | ⟨a, ha⟩
          · exact he
          · exact absurd ⟨a + 1, by omega⟩ hne
      · simp only [F₁, if_neg h₀]
        rw [Finset.card_insert_of_notMem h₀, Nat.even_add_one]
    rw [this]; tauto
  refine ⟨F₁, hcard₁, ?_⟩
  rw [hw]
  simp only [hι₁]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), if_pos rfl,
    Finset.sum_congr rfl (fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)])]
  have hsplit := Finset.add_sum_erase Finset.univ (fun r => t r (maj r)) (Finset.mem_univ r₀)
  rw [hh] at hsplit
  have hf := hflip r₀
  have h1 := hcost1 r₀
  by_cases hex : ∃ r, T.cls x r ≠ 0
  · have := hcost r₀
    rw [if_neg (hr₀ hex)] at this
    omega
  · push Not at hex
    have : t r₀ (maj r₀) = 0 := by rw [hcost, if_pos (hex r₀)]
    have hh0 : T.h x = 0 := by
      rw [h, hammingDistVec, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _; simp [hex r]
    omega

theorem Qe_symm_i : T.Qe.symm i = none := by
  rw [Equiv.symm_apply_eq]; rfl

theorem Qe_symm_q (r : Fin T.m) (j : Fin 3) : T.Qe.symm (T.q r j) = some (r, j) := by
  rw [Equiv.symm_apply_eq]; rfl

theorem S_erase_add (F : Finset (Fin T.m)) {r₀ : Fin T.m} (h : r₀ ∈ F) :
    T.S F = T.ldr r₀ + T.S (F.erase r₀) := by
  unfold S; rw [Finset.add_sum_erase _ _ h]

theorem weight_ldr (r : Fin T.m) : weight (T.ldr r) = 3 := by
  have : T.ldr r = T.S {r} := by simp [S]
  rw [this, weight_S, Finset.card_singleton]

theorem hamming_zero_imp {m : ℕ} (u : Fin m → Cls) (h : hammingDistVec u 0 = 0) : u = 0 := by
  unfold hammingDistVec at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  funext r
  by_contra hr
  exact h (Finset.mem_univ r) hr

theorem cls_zero : T.cls 0 = 0 := by funext r; simp [cls]

/-- Codewords through `i` have at least five nonconstant triples. -/
theorem five_le_h_one (c : Fin n → ZMod 2) (hc : c ∈ C) (hci : c i = 1) : 5 ≤ T.h c := by
  classical
  obtain ⟨F, hF, hw⟩ := T.rounding (c + ind {i}) False (by have := T.four_le; omega)
  have hxi : (c + ind {i}) i = 0 := by simp [ind, hci]; decide
  have hhx : T.h (c + ind {i}) = T.h c := by rw [h, h, T.cls_add, T.cls_ind_i, add_zero]
  rw [hxi, hhx] at hw
  have hne : F.Nonempty := by
    rw [← Finset.card_pos]; by_contra h0
    have : F.card = 0 := by omega
    exact hF.1 (this ▸ ⟨0, rfl⟩)
  obtain ⟨r₀, hr₀⟩ := hne
  have heven : Even (F.erase r₀).card := by
    rw [Finset.card_erase_of_mem hr₀]
    have hodd : ¬ Even F.card := fun h => hF.1 h
    have hpos : 1 ≤ F.card := Finset.card_pos.2 ⟨r₀, hr₀⟩
    rcases Nat.even_or_odd (F.card - 1) with he | ⟨a, ha⟩
    · exact he
    · exact absurd ⟨a + 1, by omega⟩ hodd
  have hc' : c + T.S (F.erase r₀) ∈ C := C.add_mem hc (T.even_mem _ heven)
  have hc'i : (c + T.S (F.erase r₀)) i = 1 := by rw [Pi.add_apply, T.S_i, add_zero, hci]
  have hfar := T.far r₀ _ hc' hc'i
  rw [dist_eq_weight] at hfar
  have e : ind {i} + T.ldr r₀ + (c + T.S (F.erase r₀)) = c + ind {i} + T.S F := by
    rw [T.S_erase_add F hr₀]; abel
  rw [e] at hfar
  have : nz (0 : ZMod 2) = 0 := by simp [nz]
  rw [this] at hw
  omega

/-- Codewords off `i` have `0` or at least five nonconstant triples. -/
theorem five_le_h_zero (hd6 : ∀ c ∈ C, c ≠ 0 → 6 ≤ weight c) (c : Fin n → ZMod 2) (hc : c ∈ C)
    (hci : c i = 0) (hh : T.h c ≠ 0) : 5 ≤ T.h c := by
  classical
  obtain ⟨F, hF, hw⟩ := T.rounding c True (by have := T.four_le; omega)
  have hmem : c + T.S F ∈ C := C.add_mem hc (T.even_mem _ (hF.2 trivial))
  have hne : c + T.S F ≠ 0 := by
    intro h0
    apply hh
    have := congrArg T.cls h0
    rw [T.cls_add, T.cls_S, add_zero, cls_zero] at this
    rw [TripleData.h, this]
    unfold hammingDistVec; simp
  have := hd6 _ hmem hne
  have h0 : nz (c i) = 0 := by rw [hci]; simp [nz]
  omega

/-- `C` is even. -/
theorem even_of (hd6 : ∀ c ∈ C, c ≠ 0 → 6 ≤ weight c) (hno7 : ∀ c ∈ C, weight c ≠ 7)
    (hm : T.m ≤ 6) (c : Fin n → ZMod 2) (hc : c ∈ C) : Even (weight c) := by
  classical
  rcases Nat.even_or_odd (weight c) with he | ⟨k, hk⟩
  · exact he
  exfalso
  obtain ⟨F, hF, hw⟩ := T.rounding c True (by have := T.four_le; omega)
  obtain ⟨j, hj⟩ := hF.2 trivial
  have hmem : c + T.S F ∈ C := C.add_mem hc (T.even_mem _ (hF.2 trivial))
  have hid := weight_add_add_ov c (T.S F)
  rw [T.weight_S] at hid
  have hne : c + T.S F ≠ 0 := by
    intro h0; rw [h0, weight_eq_zero_iff.2 rfl] at hid; omega
  have h6 := hd6 _ hmem hne
  have h7 := hno7 _ hmem
  have hhm : T.h c ≤ T.m := hamming_le_length _ _
  have hnz : nz (c i) ≤ 1 := by unfold nz; split_ifs <;> omega
  omega

end TripleData

/-- **Proposition 2.**  A full-support binary linear code with `R = 4`, `d ≥ 6`, no codeword of
weight `7`, and length `n ≤ 19` is strongly normal. -/
theorem acceptable_R4 (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : coveringRadius C = 4) (hd6 : ∀ c ∈ C, c ≠ 0 → 6 ≤ weight c)
    (hno7 : ∀ c ∈ C, weight c ≠ 7) (hn : n ≤ 19) (i : Fin n) : Acceptable C i := by
  classical
  by_contra hi
  obtain ⟨T⟩ := exists_tripleData C hC hR (fun c hc hc0 => by have := hd6 c hc hc0; omega)
    (fun c hc h => hno7 c hc (by omega)) i hi
  have hm6 : T.m ≤ 6 := by have := T.card_eq; omega
  have hm4 := T.four_le
  obtain ⟨c₁, hc₁, hc₁i⟩ := exists_one hC i
  have H1 := T.five_le_h_one
  have H0 := T.five_le_h_zero hd6
  have Hev := T.even_of hd6 hno7 hm6
  -- `m = 4` is impossible
  have hm5 : 5 ≤ T.m := by
    have := H1 c₁ hc₁ hc₁i
    have : T.h c₁ ≤ T.m := TripleData.hamming_le_length _ _
    omega
  -- class sets
  set V := (Finset.univ.filter (· ∈ C)).image T.cls with hV
  set V₀ := (Finset.univ.filter (fun c => c ∈ C ∧ c i = 0)).image T.cls with hV₀
  set V₁ := (Finset.univ.filter (fun c => c ∈ C ∧ c i = 1)).image T.cls with hV₁
  have memV : ∀ v, v ∈ V ↔ ∃ c ∈ C, T.cls c = v := by
    intro v; simp [hV]
  have memV₀ : ∀ v, v ∈ V₀ ↔ ∃ c ∈ C, c i = 0 ∧ T.cls c = v := by
    intro v; simp [hV₀, and_assoc]
  have memV₁ : ∀ v, v ∈ V₁ ↔ ∃ c ∈ C, c i = 1 ∧ T.cls c = v := by
    intro v; simp [hV₁, and_assoc]
  have hVwt : ∀ v ∈ V, v ≠ 0 → 5 ≤ hammingDistVec v 0 := by
    intro v hv hv0
    obtain ⟨c, hc, rfl⟩ := (memV v).1 hv
    rcases zmod2_cases (c i) with h0 | h1
    · refine H0 c hc h0 fun hh => hv0 (TripleData.hamming_zero_imp _ hh)
    · exact H1 c hc h1
  have hVadd : ∀ v ∈ V, ∀ w ∈ V, v + w ∈ V := by
    intro v hv w hw
    obtain ⟨c, hc, rfl⟩ := (memV v).1 hv
    obtain ⟨c', hc', rfl⟩ := (memV w).1 hw
    exact (memV _).2 ⟨c + c', C.add_mem hc hc', T.cls_add c c'⟩
  have hsub₀ : V₀ ⊆ V := fun v hv => by
    obtain ⟨c, hc, -, rfl⟩ := (memV₀ v).1 hv; exact (memV _).2 ⟨c, hc, rfl⟩
  have hsub₁ : V₁ ⊆ V := fun v hv => by
    obtain ⟨c, hc, -, rfl⟩ := (memV₁ v).1 hv; exact (memV _).2 ⟨c, hc, rfl⟩
  have hdisj : Disjoint V₀ V₁ := by
    rw [Finset.disjoint_left]
    intro v hv₀ hv₁
    obtain ⟨a, ha, hai, rfl⟩ := (memV₀ v).1 hv₀
    obtain ⟨b, hb, hbi, hab⟩ := (memV₁ _).1 hv₁
    have := H1 (a + b) (C.add_mem ha hb) (by rw [Pi.add_apply, hai, hbi, zero_add])
    rw [TripleData.h, T.cls_add, hab, show T.cls a + T.cls a = 0 by
      funext r; exact (TripleData.cls_add_eq_zero _ _).2 rfl] at this
    unfold hammingDistVec at this; simp at this
  have hcard₀₁ : V₀.card ≤ V₁.card := by
    refine Finset.card_le_card_of_injOn (fun v => v + T.cls c₁) (fun v hv => ?_) ?_
    · obtain ⟨a, ha, hai, rfl⟩ := (memV₀ v).1 hv
      exact (memV₁ _).2 ⟨a + c₁, C.add_mem ha hc₁, by rw [Pi.add_apply, hai, hc₁i, zero_add],
        T.cls_add a c₁⟩
    · intro v _ w _ h; exact add_right_cancel h
  have hcard₁₀ : V₁.card ≤ V₀.card := by
    refine Finset.card_le_card_of_injOn (fun v => v + T.cls c₁) (fun v hv => ?_) ?_
    · obtain ⟨a, ha, hai, rfl⟩ := (memV₁ v).1 hv
      exact (memV₀ _).2 ⟨a + c₁, C.add_mem ha hc₁, by
        rw [Pi.add_apply, hai, hc₁i]; decide, T.cls_add a c₁⟩
    · intro v _ w _ h; exact add_right_cancel h
  have h2V : V₀.card + V₁.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hsub₀ hsub₁)
  have hzero : (0 : Fin T.m → Cls) ∈ V := (memV 0).2 ⟨0, C.zero_mem, T.cls_zero⟩
  have hsum0 : ∀ v w : Fin T.m → Cls, v + w = 0 ↔ v = w := by
    intro v w
    constructor
    · intro h; funext r; exact (TripleData.cls_add_eq_zero _ _).1 (congrFun h r)
    · rintro rfl; funext r; exact (TripleData.cls_add_eq_zero _ _).2 rfl
  -- a class vector with a zero coordinate and in `V` is zero
  have hzc : ∀ u ∈ V, ∀ r, u r = 0 → T.m = 5 → u = 0 := by
    intro u hu r hr hm
    by_contra hu0
    have := hVwt u hu hu0
    have := TripleData.hamming_le_pred u r hr
    omega
  -- the counting step
  obtain ⟨κ, hκ₀, hκ₁⟩ : ∃ κ : Fin T.m → Cls, (∀ v ∈ V₀, 3 ≤ hammingDistVec κ v) ∧
      (∀ v ∈ V₁, 4 ≤ hammingDistVec κ v) := by
    rcases (show T.m = 5 ∨ T.m = 6 by omega) with hm | hm
    · -- `|V| ≤ 4`
      have hV4 : V.card ≤ 4 := by
        have := Finset.card_le_card_of_injOn (s := V) (t := (Finset.univ : Finset Cls))
          (fun v => v ⟨0, by omega⟩) (fun v _ => Finset.mem_univ _) (by
            intro v hv w hw hvw
            have hu := hVadd v hv w hw
            have := hzc (v + w) hu ⟨0, by omega⟩ (by
              simp only [Pi.add_apply]; exact (TripleData.cls_add_eq_zero _ _).2 hvw) hm
            exact (hsum0 v w).1 this)
        rwa [Finset.card_univ, card_cls] at this
      have hb : 2 * ballVol T.m 2 + 2 * ballVol T.m 3 < 4 ^ T.m := by rw [hm]; exact ballVol_five
      exact exists_far_class V₀ V₁ (by omega) (by omega) hb
    · -- `|V| ≤ 8`
      have hK : ∀ r : Fin T.m, V.card ≤ 4 * (V.filter fun v => v r = 0).card := by
        intro r
        rw [Finset.card_eq_sum_card_fiberwise (f := fun v => v r) (s := V) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        have : ∀ a : Cls, (V.filter fun v => v r = a).card ≤
            (V.filter fun v => v r = 0).card := by
          intro a
          by_cases hne : (V.filter fun v => v r = a).Nonempty
          · obtain ⟨w, hw⟩ := hne
            rw [Finset.mem_filter] at hw
            refine Finset.card_le_card_of_injOn (fun v => v + w) (fun v hv => ?_) ?_
            · have hv' := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
              refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hVadd v hv'.1 w hw.1, ?_⟩)
              simp only [Pi.add_apply, hv'.2, hw.2]
              exact (TripleData.cls_add_eq_zero _ _).2 rfl
            · intro v _ v' _ h; exact add_right_cancel h
          · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
        refine (Finset.sum_le_sum fun a _ => this a).trans ?_
        rw [Finset.sum_const, Finset.card_univ, card_cls, smul_eq_mul]
      have hsumK : ∑ r : Fin T.m, ((V.filter fun v => v r = 0).erase 0).card ≤ V.card - 1 := by
        rw [← Finset.card_biUnion]
        · rw [← Finset.card_erase_of_mem hzero]
          refine Finset.card_le_card fun v hv => ?_
          obtain ⟨r, -, hv⟩ := Finset.mem_biUnion.1 hv
          rw [Finset.mem_erase, Finset.mem_filter] at hv
          exact Finset.mem_erase.2 ⟨hv.1, hv.2.1⟩
        · intro r _ s _ hrs
          rw [Function.onFun, Finset.disjoint_left]
          intro v hv hv'
          rw [Finset.mem_erase, Finset.mem_filter] at hv hv'
          have := hVwt v hv.2.1 hv.1
          have hle : hammingDistVec v 0 ≤ T.m - 2 := by
            unfold hammingDistVec
            have : (Finset.univ.filter fun s' => v s' ≠ (0 : Fin T.m → Cls) s') ⊆
                (Finset.univ.erase r).erase s := by
              intro s' hs'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply] at hs'
              refine Finset.mem_erase.2 ⟨fun h => hs' (h ▸ hv'.2.2), Finset.mem_erase.2
                ⟨fun h => hs' (h ▸ hv.2.2), Finset.mem_univ _⟩⟩
            refine (Finset.card_le_card this).trans ?_
            rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hrs, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          omega
      have hK1 : ∀ r : Fin T.m, (V.filter fun v => v r = 0).card =
          ((V.filter fun v => v r = 0).erase 0).card + 1 := by
        intro r
        have h0 : (0 : Fin T.m → Cls) ∈ V.filter fun v => v r = 0 := by simp [hzero]
        exact (Finset.card_erase_add_one h0).symm
      have hlow : T.m * ((V.card + 3) / 4) ≤ ∑ r : Fin T.m, (V.filter fun v => v r = 0).card := by
        have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin T.m))
          (fun r => (V.filter fun v => v r = 0).card) ((V.card + 3) / 4)
          (fun r _ => by have := hK r; omega)
        rwa [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      have hsum' : ∑ r : Fin T.m, (V.filter fun v => v r = 0).card ≤ V.card - 1 + T.m := by
        rw [Finset.sum_congr rfl fun r _ => hK1 r, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      have hV8 : V.card ≤ 8 := by
        have e : T.m * ((V.card + 3) / 4) = 6 * ((V.card + 3) / 4) :=
          congrArg (fun k => k * ((V.card + 3) / 4)) hm
        rw [e] at hlow
        have : 1 ≤ V.card := Finset.card_pos.2 ⟨0, hzero⟩
        omega
      have hb : 4 * ballVol T.m 2 + 4 * ballVol T.m 3 < 4 ^ T.m := by rw [hm]; exact ballVol_six
      exact exists_far_class V₀ V₁ (by omega) (by omega) hb
  -- the far word
  let g : Option (Fin T.m × Fin 3) → ZMod 2 := fun o => match o with
    | none => 1
    | some (r, j) => ![0, (κ r).1, (κ r).2] j
  let y : Fin n → ZMod 2 := fun k => g (T.Qe.symm k)
  have hyi : y i = 1 := by simp only [y, T.Qe_symm_i, g]
  have hycls : T.cls y = κ := by
    funext r
    simp only [TripleData.cls, y, T.Qe_symm_q, g]
    simp
  let r₀ : Fin T.m := ⟨0, by omega⟩
  let y' := if Even (weight y) then y + T.ldr r₀ else y
  have hy'i : y' i = 1 := by
    simp only [y']; split_ifs
    · rw [Pi.add_apply, hyi, T.ldr_i, add_zero]
    · exact hyi
  have hy'cls : T.cls y' = κ := by
    simp only [y']; split_ifs
    · rw [T.cls_add, T.cls_ldr, add_zero, hycls]
    · exact hycls
  have hy'odd : ¬ Even (weight y') := by
    simp only [y']; split_ifs with he
    · have hid := weight_add_add_ov y (T.ldr r₀)
      rw [T.weight_ldr] at hid
      obtain ⟨a, ha⟩ := he
      rintro ⟨b, hb⟩; omega
    · exact he
  obtain ⟨c, hc, hcd⟩ := coveringRadius_mem C y'
  rw [hR] at hcd
  have hge := T.dist_ge y' c
  rw [hy'cls, hy'i] at hge
  have hge4 : 4 ≤ hammingDistVec y' c := by
    rcases zmod2_cases (c i) with h0 | h1
    · have := hκ₀ _ ((memV₀ _).2 ⟨c, hc, h0, rfl⟩)
      rw [h0, if_neg (by decide)] at hge; omega
    · have := hκ₁ _ ((memV₁ _).2 ⟨c, hc, h1, rfl⟩)
      rw [h1, if_pos rfl] at hge; omega
  have hpar := weight_add_add_ov y' c
  rw [← dist_eq_weight] at hpar
  obtain ⟨k, hk⟩ := Hev c hc
  rcases Nat.even_or_odd (weight y') with he | ⟨a, ha⟩
  · exact hy'odd he
  · omega

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
