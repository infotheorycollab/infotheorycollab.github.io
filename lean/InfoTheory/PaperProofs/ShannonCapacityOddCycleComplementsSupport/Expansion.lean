import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.ExpansionCore

/-!
# Theorem 1: binary-expansion optimality

* `expansion_bounds` — a relaxed `(m; b, c)`-expansion with `b, c > m ≥ 1` has
  `min(b, c) ≤ m + 1` and `max(b, c) ≤ 2m`;
* `zhu_exp`, `zhu_injective` — Zhu's map `p_i = (i, 2i)`, `q_i = (i+2, 2i-1)` is an injective
  `(m; m+1, 2m)`-expansion, so both bounds are attained simultaneously;
* `alt_exp`, `alt_parity_type` — for `m = 1` the pair `{(1,2),(4,3)}, {(2,4),(3,1)}` is a second
  `(1; 2, 2)`-expansion whose level-1 points differ in both parities, whereas Zhu's share their
  `x`-parity (an invariant of the eight symmetries of the rectangle).
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Expansion

theorem zsep_parity {p q : ℤ × ℤ} (h : ZSep p q) : (p.1 - q.1) % 2 = 1 ∨ (p.2 - q.2) % 2 = 1 := by
  unfold ZSep at h; omega

theorem ZSep.swap {p q : ℤ × ℤ} (h : ZSep p q) : ZSep (p.2, p.1) (q.2, q.1) := by
  unfold ZSep at *; simp only; omega

variable {m b c : ℕ} {u v : ℕ → ℤ × ℤ}

/-- Parity propagation between consecutive levels. -/
theorem level_parity (h : RelaxedExp m b c u v) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * m) :
    ((((u i).1 - (v i).1) % 2 = 0 ↔ ((u (i + 1)).1 - (v (i + 1)).1) % 2 = 0) ∧
      (((u i).2 - (v i).2) % 2 = 0 ↔ ((u (i + 1)).2 - (v (i + 1)).2) % 2 = 0)) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sep i h1 h2
  have := zsep_parity s1; have := zsep_parity s2; have := zsep_parity s3
  have := zsep_parity s4; have := zsep_parity s5; have := zsep_parity s6
  omega

theorem parity_const (h : RelaxedExp m b c u v) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * m) :
    ((((u i).1 - (v i).1) % 2 = 0 ↔ ((u 1).1 - (v 1).1) % 2 = 0) ∧
      (((u i).2 - (v i).2) % 2 = 0 ↔ ((u 1).2 - (v 1).2) % 2 = 0)) := by
  induction i, h1 using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have := level_parity h hn (by omega)
    have := ih (by omega)
    tauto

theorem sep_level (h : RelaxedExp m b c u v) (hm : 1 ≤ m) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ 2 * m) :
    ZSep (u i) (v i) := by
  rcases lt_or_eq_of_le h2 with h2 | rfl
  · exact (h.sep i h1 h2).1
  · have := (h.sep (2 * m - 1) (by omega) (by omega)).2.1
    rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this

/-- The point of level `i` whose `y`-parity is `e`. -/
def selP (u v : ℕ → ℤ × ℤ) (e : ℤ) (i : ℕ) : ℤ × ℤ := if (u i).2 % 2 = e then u i else v i

/-- The other point of level `i`. -/
def selQ (u v : ℕ → ℤ × ℤ) (e : ℤ) (i : ℕ) : ℤ × ℤ := if (u i).2 % 2 = e then v i else u i

theorem sel_cases (u v : ℕ → ℤ × ℤ) (e : ℤ) (i : ℕ) :
    (selP u v e i = u i ∧ selQ u v e i = v i) ∨ (selP u v e i = v i ∧ selQ u v e i = u i) := by
  unfold selP selQ; split_ifs <;> simp

/-- The paths `P`, `Q` sorted by `y`-parity, when the two `y`-parities differ at every level. -/
theorem pq_facts (h : RelaxedExp m b c u v) (hm : 1 ≤ m)
    (hy : ∀ i, 1 ≤ i → i ≤ 2 * m → ((u i).2 - (v i).2) % 2 = 1) :
    let e := (u 1).2 % 2
    let P := selP u v e
    let Q := selQ u v e
    (∀ i, 1 ≤ i → i ≤ 2 * m → InBox b c (P i) ∧ InBox b c (Q i)) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * m → (P i).2 % 2 = e ∧ (Q i).2 % 2 = 1 - e) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * m → ZSep (P i) (Q i)) ∧
    (∀ i, 1 ≤ i → i < 2 * m → ZSep (P i) (P (i + 1)) ∧ ZSep (Q i) (Q (i + 1)) ∧
      ZSep (P i) (Q (i + 1)) ∧ ZSep (Q i) (P (i + 1))) ∧
    (OnBd b c (P 1) ∧ OnBd b c (Q 1) ∧ OnBd b c (P (2 * m)) ∧ OnBd b c (Q (2 * m))) ∧
    (∀ i, 1 ≤ i → i ≤ 2 * m →
      ((P i).1 % 2 = (Q i).1 % 2 ↔ ((u i).1 - (v i).1) % 2 = 0)) := by
  intro e P Q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have := h.box i h1 h2
    rcases sel_cases u v e i with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> simp only [P, Q, hp, hq] <;> tauto
  · intro i h1 h2
    have := hy i h1 h2
    simp only [P, Q, e, selP, selQ]
    split_ifs <;> omega
  · intro i h1 h2
    have := sep_level h hm h1 h2
    rcases sel_cases u v e i with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> simp only [P, Q, hp, hq]
    · exact this
    · exact this.symm
  · intro i h1 h2
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sep i h1 h2
    rcases sel_cases u v e i with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    rcases sel_cases u v e (i + 1) with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ <;>
    simp only [P, Q, hp, hq, hp', hq'] <;>
    exact ⟨by first | assumption | exact ZSep.symm (by assumption),
      by first | assumption | exact ZSep.symm (by assumption),
      by first | assumption | exact ZSep.symm (by assumption),
      by first | assumption | exact ZSep.symm (by assumption)⟩
  · obtain ⟨b1, b2, b3, b4⟩ := h.bd
    rcases sel_cases u v e 1 with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    rcases sel_cases u v e (2 * m) with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ <;>
    simp only [P, Q, hp, hq, hp', hq'] <;> tauto
  · intro i _ _
    rcases sel_cases u v e i with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> simp only [P, Q, hp, hq] <;> omega

/-- Case 2: the two points of level 1 share their `x`-parity. -/
theorem caseA (h : RelaxedExp m b c u v) (hm : 1 ≤ m) (hb : m < b) (hc : m < c)
    (hx : ((u 1).1 - (v 1).1) % 2 = 0) : b ≤ m + 1 ∧ c ≤ 2 * m := by
  have hxi : ∀ i, 1 ≤ i → i ≤ 2 * m → ((u i).1 - (v i).1) % 2 = 0 :=
    fun i h1 h2 => ((parity_const h h1 h2).1).mpr hx
  have hy : ∀ i, 1 ≤ i → i ≤ 2 * m → ((u i).2 - (v i).2) % 2 = 1 := by
    intro i h1 h2
    have := zsep_parity (sep_level h hm h1 h2)
    have := hxi i h1 h2
    omega
  obtain ⟨hbox, hpy, hs0, hs, hbd, hpx⟩ := pq_facts h hm hy
  set e := (u 1).2 % 2 with he
  set P := selP u v e
  set Q := selQ u v e
  have he01 : e = 0 ∨ e = 1 := by omega
  have xP : ∀ i, 1 ≤ i → i < 2 * m →
      (P (i + 1)).1 = (P i).1 + 1 ∨ (P i).1 = (P (i + 1)).1 + 1 := by
    intro i h1 h2
    have s := (hs i h1 h2).1
    have p1 := (hpy i h1 h2.le).1
    have p2 := (hpy (i + 1) (by omega) h2).1
    unfold ZSep at s; omega
  have xQ : ∀ i, 1 ≤ i → i < 2 * m →
      (Q (i + 1)).1 = (Q i).1 + 1 ∨ (Q i).1 = (Q (i + 1)).1 + 1 := by
    intro i h1 h2
    have s := (hs i h1 h2).2.1
    have p1 := (hpy i h1 h2.le).2
    have p2 := (hpy (i + 1) (by omega) h2).2
    unfold ZSep at s; omega
  have hyy : ∀ i, 1 ≤ i → i ≤ 2 * m → (P i).2 = (Q i).2 + 1 ∨ (Q i).2 = (P i).2 + 1 := by
    intro i h1 h2
    have s := hs0 i h1 h2
    have := (hpx i h1 h2).mpr (hxi i h1 h2)
    unfold ZSep at s; omega
  have hcross : ∀ i, 1 ≤ i → i < 2 * m → ZSep (P i) (Q (i + 1)) ∧ ZSep (Q i) (P (i + 1)) :=
    fun i h1 h2 => ⟨(hs i h1 h2).2.2.1, (hs i h1 h2).2.2.2⟩
  have Pxbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ (P i).1 ∧ (P i).1 ≤ 2 * (b : ℤ) := by
    intro i h1 h2; have := (hbox i h1 h2).1; unfold InBox at this; omega
  have Qxbox : ∀ i, 1 ≤ i → i ≤ 2 * m → 1 ≤ (Q i).1 ∧ (Q i).1 ≤ 2 * (b : ℤ) := by
    intro i h1 h2; have := (hbox i h1 h2).2; unfold InBox at this; omega
  have bP : ((P 1).1 = 1 ∨ (P 1).1 = 2 * (b : ℤ)) →
      ¬ ((P (2 * m)).1 = 1 ∨ (P (2 * m)).1 = 2 * (b : ℤ)) := walk_bd hm hb xP Pxbox
  have bQ : ((Q 1).1 = 1 ∨ (Q 1).1 = 2 * (b : ℤ)) →
      ¬ ((Q (2 * m)).1 = 1 ∨ (Q (2 * m)).1 = 2 * (b : ℤ)) := walk_bd hm hb xQ Qxbox
  obtain ⟨bd1, bd2, bd3, bd4⟩ := hbd
  have B1 := hbox 1 le_rfl (by omega)
  have BN := hbox (2 * m) (by omega) le_rfl
  have y1 := hyy 1 le_rfl (by omega)
  have yN := hyy (2 * m) (by omega) le_rfl
  have hpx1 : (P 1).1 % 2 = (Q 1).1 % 2 := (hpx 1 le_rfl (by omega)).mpr hx
  have hpyQ : ∀ i, 1 ≤ i → i ≤ 2 * m → (Q i).2 % 2 = 1 - e ∧ (P i).2 % 2 = e :=
    fun i h1 h2 => ⟨(hpy i h1 h2).2, (hpy i h1 h2).1⟩
  unfold InBox at B1 BN
  unfold OnBd at bd1 bd2 bd3 bd4
  by_cases hP1 : (P 1).1 = 1 ∨ (P 1).1 = 2 * (b : ℤ)
  · have hPN := bP hP1
    exact case2_core hm hb hc (e := e) (e' := 1 - e) (by omega) hbox hpy hpx1 xP xQ hyy hcross
      hP1 (by omega) bd2 bd3
  · have hQ1 : (Q 1).1 = 1 ∨ (Q 1).1 = 2 * (b : ℤ) := by omega
    have hQN := bQ hQ1
    exact case2_core hm hb hc (e := 1 - e) (e' := e) (by omega)
      (fun i h1 h2 => ⟨(hbox i h1 h2).2, (hbox i h1 h2).1⟩) hpyQ hpx1.symm xQ xP
      (fun i h1 h2 => by have := hyy i h1 h2; omega)
      (fun i h1 h2 => ⟨(hcross i h1 h2).2, (hcross i h1 h2).1⟩) hQ1 (by omega) bd1 bd4

/-- Case 1: the two points of level 1 differ in both parities. -/
theorem caseC (h : RelaxedExp m b c u v) (hm : 1 ≤ m) (hb : m < b) (hc : m < c)
    (hx : ((u 1).1 - (v 1).1) % 2 = 1) (hy1 : ((u 1).2 - (v 1).2) % 2 = 1) :
    b + c ≤ 2 * m + 2 := by
  have hxi : ∀ i, 1 ≤ i → i ≤ 2 * m → ((u i).1 - (v i).1) % 2 = 1 := by
    intro i h1 h2
    have := (parity_const h h1 h2).1
    omega
  have hy : ∀ i, 1 ≤ i → i ≤ 2 * m → ((u i).2 - (v i).2) % 2 = 1 := by
    intro i h1 h2
    have := (parity_const h h1 h2).2
    omega
  obtain ⟨hbox, hpy, hs0, hs, hbd, hpx⟩ := pq_facts h hm hy
  refine case1_core (e := (u 1).2 % 2) hm hb hc hbox
    (fun i h1 h2 => ⟨(hpy i h1 h2).1, by have := (hpy i h1 h2); omega⟩)
    (fun i h1 h2 h' => by have := (hpx i h1 h2).mp h'; have := hxi i h1 h2; omega) hs0 hs hbd

theorem onBd_swap {b c : ℕ} {p : ℤ × ℤ} (h : OnBd b c p) : OnBd c b (p.2, p.1) := by
  unfold OnBd at *
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem inBox_swap {b c : ℕ} {p : ℤ × ℤ} (h : InBox b c p) : InBox c b (p.2, p.1) := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨a3, a4, a1, a2⟩

theorem swap_exp (h : RelaxedExp m b c u v) :
    RelaxedExp m c b (fun i => ((u i).2, (u i).1)) (fun i => ((v i).2, (v i).1)) where
  box i h1 h2 := ⟨inBox_swap (h.box i h1 h2).1, inBox_swap (h.box i h1 h2).2⟩
  sep i h1 h2 := by
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sep i h1 h2
    exact ⟨s1.swap, s2.swap, s3.swap, s4.swap, s5.swap, s6.swap⟩
  bd := by
    obtain ⟨b1, b2, b3, b4⟩ := h.bd
    exact ⟨onBd_swap b1, onBd_swap b2, onBd_swap b3, onBd_swap b4⟩

/-- **Theorem 1 (bounds).** A relaxed `(m; b, c)`-expansion with `b, c > m ≥ 1` has
`min(b, c) ≤ m + 1` and `max(b, c) ≤ 2m`. -/
theorem expansion_bounds (h : RelaxedExp m b c u v) (hm : 1 ≤ m) (hb : m < b) (hc : m < c) :
    min b c ≤ m + 1 ∧ max b c ≤ 2 * m := by
  by_cases hx : ((u 1).1 - (v 1).1) % 2 = 0
  · have := caseA h hm hb hc hx; omega
  by_cases hy : ((u 1).2 - (v 1).2) % 2 = 0
  · have := caseA (swap_exp h) hm hc hb (by simpa using hy); omega
  · have := caseC h hm hb hc (by omega) (by omega); omega

/-! ## Sharpness and the case `m = 1` -/

/-- Zhu's expansion `p_i = (i, 2i)`. -/
def zhuU (i : ℕ) : ℤ × ℤ := ((i : ℤ), 2 * (i : ℤ))

/-- Zhu's expansion `q_i = (i + 2, 2i - 1)`. -/
def zhuV (i : ℕ) : ℤ × ℤ := ((i : ℤ) + 2, 2 * (i : ℤ) - 1)

/-- **Theorem 1 (sharpness).** Zhu's map is a `(m; m+1, 2m)`-expansion. -/
theorem zhu_exp (hm : 1 ≤ m) : RelaxedExp m (m + 1) (2 * m) zhuU zhuV where
  box i h1 h2 := by unfold InBox zhuU zhuV; push_cast; omega
  sep i h1 h2 := by unfold ZSep zhuU zhuV; push_cast; omega
  bd := by
    unfold OnBd
    refine ⟨Or.inl ?_, Or.inr (Or.inr (Or.inl ?_)), Or.inr (Or.inr (Or.inr ?_)), Or.inr (Or.inl ?_)⟩ <;>
      simp only [zhuU, zhuV] <;> push_cast <;> ring

/-- Zhu's expansion is injective. -/
theorem zhu_injective {i j : ℕ} :
    zhuU i ≠ zhuV j ∧ (zhuU i = zhuU j → i = j) ∧ (zhuV i = zhuV j → i = j) := by
  unfold zhuU zhuV
  refine ⟨?_, ?_, ?_⟩ <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- The second `(1; 2, 2)`-expansion `{(1,2),(4,3)}, {(2,4),(3,1)}`. -/
def altU (i : ℕ) : ℤ × ℤ := if i = 1 then (1, 2) else (2, 4)

/-- The second `(1; 2, 2)`-expansion, other points. -/
def altV (i : ℕ) : ℤ × ℤ := if i = 1 then (4, 3) else (3, 1)

theorem alt_exp : RelaxedExp 1 2 2 altU altV where
  box i h1 h2 := by
    interval_cases i <;> simp [InBox, altU, altV]
  sep i h1 h2 := by
    interval_cases i
    simp [ZSep, altU, altV]
  bd := by simp [OnBd, altU, altV]

/-- The two `m = 1` expansions have different parity types: Zhu's level-1 points share their
`x`-parity, while the second expansion's level-1 points differ in both parities. -/
theorem alt_parity_type :
    ((zhuU 1).1 - (zhuV 1).1) % 2 = 0 ∧ ((altU 1).1 - (altV 1).1) % 2 = 1 ∧
      ((altU 1).2 - (altV 1).2) % 2 = 1 := by
  simp [zhuU, zhuV, altU, altV]

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Expansion
