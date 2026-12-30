import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Duality

/-!
# The finite-graph duality gap of `W_exog` is `2^{-Θ(√M)}`
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

/-! ### Separation of the values `A(w) - B(w)` -/

theorem two_pow_mul_inj {b d b' d' : ℕ}
    (h : (2 : ℤ) ^ b * (2 ^ (d + 1) - 1) = 2 ^ b' * (2 ^ (d' + 1) - 1)) : b = b' ∧ d = d' := by
  have key : ∀ {b d b' d' : ℕ}, b < b' →
      (2 : ℤ) ^ b * (2 ^ (d + 1) - 1) = 2 ^ b' * (2 ^ (d' + 1) - 1) → False := by
    intro b d b' d' hlt h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hb : (2 : ℤ) ^ b ≠ 0 := by positivity
    have h1 : (2 : ℤ) ^ (d + 1) - 1 = 2 * (2 ^ k * (2 ^ (d' + 1) - 1)) := by
      apply mul_left_cancel₀ hb
      rw [h]; ring
    rw [pow_succ] at h1
    omega
  rcases lt_trichotomy b b' with hb | hb | hb
  · exact (key hb h).elim
  · subst hb
    refine ⟨rfl, ?_⟩
    have h1 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ b ≠ 0) h
    have h2 : (2 : ℤ) ^ (d + 1) = 2 ^ (d' + 1) := by linarith
    have h3 : (2 : ℕ) ^ (d + 1) = 2 ^ (d' + 1) := by exact_mod_cast h2
    have := Nat.pow_right_injective (le_refl 2) h3
    omega
  · exact (key hb h.symm).elim

/-- Index set of the separated words: `j` minuses and `j + u + 1` pluses, length at most `L`. -/
abbrev Fam (L : ℕ) := Σ j : Fin ((L + 1) / 2), Fin (L - 2 * (j : ℕ))

theorem card_Fam (L : ℕ) : Fintype.card (Fam L) = (L + 1) / 2 * (L + 1 - (L + 1) / 2) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => L - 2 * j)]
  have h : ∀ m, 2 * m ≤ L + 1 → ∑ j ∈ range m, (L - 2 * j) + m * m = m * (L + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 : L - 2 * m + 2 * m = L := by omega
      nlinarith
  have h1 := h ((L + 1) / 2) (by omega)
  rw [Nat.mul_sub]; omega

/-- The word of an index. -/
def famW {L : ℕ} (e : Fam L) : List Bool :=
  List.replicate (e.1 : ℕ) false ++ List.replicate ((e.1 : ℕ) + e.2 + 1) true

theorem famW_facts {L : ℕ} (e : Fam L) : (famW e).length ≤ L ∧
    (famW e).count true = (e.1 : ℕ) + e.2 + 1 ∧ (famW e).count false = (e.1 : ℕ) := by
  have h1 := e.2.isLt
  refine ⟨by simp only [famW, List.length_append, List.length_replicate]; omega, ?_, ?_⟩ <;>
    simp [famW, List.count_append, List.count_replicate]

/-- The scaled difference is an integer that determines the index. -/
theorem famW_val {L : ℕ} (e : Fam L) : Aw (famW e) - Bw (famW e) =
    (((2 : ℤ) ^ (3 * L - 5 * (e.1 : ℕ) - 3 * e.2 - 3) * (2 ^ ((e.2 : ℕ) + 1) - 1) : ℤ) : ℝ) *
      (1 / 2) ^ (3 * L) := by
  obtain ⟨-, h1, h2⟩ := famW_facts e
  have h3 := e.2.isLt
  rw [Aw_eq, Bw_eq, h1, h2]
  set j := (e.1 : ℕ)
  set u := (e.2 : ℕ)
  obtain ⟨b, hb⟩ : ∃ b, 3 * L = 5 * j + 3 * u + 3 + b := ⟨3 * L - 5 * j - 3 * u - 3, by omega⟩
  have hb' : 3 * L - 5 * j - 3 * u - 3 = b := by omega
  rw [hb', hb]
  push_cast
  have e4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  have e8 : (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
  have ho : ∀ k : ℕ, (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := fun k => by rw [← mul_pow]; norm_num
  rw [e4, e8, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have p1 : (1 / 2 : ℝ) ^ (5 * j + 3 * u + 3 + b) =
      (1 / 2) ^ (2 * (j + u + 1) + 3 * j) * ((1 / 2) ^ (u + 1) * (1 / 2) ^ b) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have p2 : (1 / 2 : ℝ) ^ (3 * (j + u + 1) + 2 * j) =
      (1 / 2) ^ (2 * (j + u + 1) + 3 * j) * (1 / 2) ^ (u + 1) := by
    rw [← pow_add]; congr 1; ring
  rw [p1, p2]
  have o1 := ho b
  have o2 := ho (u + 1)
  linear_combination (-((1 / 2 : ℝ) ^ (2 * (j + u + 1) + 3 * j)) * (2 ^ b * (1 / 2) ^ b)) * o2 +
    ((1 / 2 : ℝ) ^ (2 * (j + u + 1) + 3 * j)) * ((1 / 2) ^ (u + 1) - 1) * o1

theorem famW_sep {L : ℕ} {e e' : Fam L} (h : e ≠ e') :
    (1 / 2 : ℝ) ^ (3 * L) ≤ |(Aw (famW e) - Bw (famW e)) - (Aw (famW e') - Bw (famW e'))| := by
  have h3 := e.2.isLt
  have h3' := e'.2.isLt
  rw [famW_val, famW_val, ← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ (3 * L)),
    ← Int.cast_sub, ← Int.cast_abs]
  refine le_mul_of_one_le_left (by positivity) ?_
  have : (1 : ℤ) ≤ |(2 : ℤ) ^ (3 * L - 5 * (e.1 : ℕ) - 3 * e.2 - 3) * (2 ^ ((e.2 : ℕ) + 1) - 1) -
      2 ^ (3 * L - 5 * (e'.1 : ℕ) - 3 * e'.2 - 3) * (2 ^ ((e'.2 : ℕ) + 1) - 1)| := by
    apply Int.one_le_abs
    intro h0
    obtain ⟨h1, h2⟩ := two_pow_mul_inj (sub_eq_zero.1 h0)
    apply h
    obtain ⟨⟨j, hj⟩, ⟨u, hu⟩⟩ := e
    obtain ⟨⟨j', hj'⟩, ⟨u', hu'⟩⟩ := e'
    simp only at h1 h2 h3 h3'
    have : j = j' := by omega
    subst this; subst h2; rfl
  exact_mod_cast this

/-! ### Lower bound on the gap -/

theorem kap_pos (s : Fin 3) (μ : Bool) : 0 < kap s μ := by
  cases μ <;> fin_cases s <;> norm_num [kap]

theorem atWord_nonneg (w : List Bool) (ys : List (YA Bool Bool)) : 0 ≤ atWord w ys := by
  unfold atWord; split_ifs <;> norm_num

/-- Output event "test with mark one". -/
def Emk : Finset (YA Bool Bool) := univ.image fun d : ZMod 4 => .inr (true, d)

theorem sum_Emk (F : YA Bool Bool → ℝ) : ∑ y ∈ Emk, F y = ∑ d : ZMod 4, F (.inr (true, d)) := by
  unfold Emk
  rw [Finset.sum_image]
  intro d _ d' _ h
  simpa using h

/-- **Duality gap, lower bound.** If the graph has fewer nodes than there are pairs `(i, j)` with
`i > j` and `i + j ≤ L`, its duality bound exceeds the feedback capacity by `2^{-8L}/(9216 ln 2)`. -/
theorem qgraph_gap_lower {Q : Type} [Fintype Q] (G : QGraph (YA Bool Bool) Q)
    (T : TestKernel (YA Bool Bool) Q) (L : ℕ)
    (hL : Fintype.card Q < (L + 1) / 2 * (L + 1 - (L + 1) / 2)) :
    ((Wex.capFb + (1 / 2) ^ (8 * L) / (9216 * Real.log 2) : ℝ) : EReal) ≤ Wex.dualBound G T := by
  set R := exData 1 one_mem with hR
  have hW : Wex = R.chan := rfl
  have hκ : ∀ s μ, 0 < R.κ s μ := kap_pos
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let r : Q → ℝ := fun q => ∑ y ∈ Emk, T.T q y
  let pm : List Bool → ℝ := fun w => 1 / 4 + (Aw w - Bw w) / 48
  -- a word missed by all nodes
  obtain ⟨e₀, he₀⟩ : ∃ e : Fam L, ∀ q, (1 / 2 : ℝ) ^ (3 * L) / 96 ≤ |pm (famW e) - r q| := by
    by_contra hcon
    push Not at hcon
    choose f hf using hcon
    have hinj : Function.Injective f := by
      intro e e' hee
      by_contra hne
      have h1 := hf e
      have h3 := hf e'
      rw [← hee] at h3
      have h4 := famW_sep hne
      have h5 : (Aw (famW e) - Bw (famW e)) - (Aw (famW e') - Bw (famW e')) =
          48 * ((pm (famW e) - r (f e)) - (pm (famW e') - r (f e))) := by simp only [pm]; ring
      rw [h5, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 48)] at h4
      have h6 := abs_sub (pm (famW e) - r (f e)) (pm (famW e') - r (f e))
      linarith
    have := Fintype.card_le_of_injective f hinj
    rw [card_Fam] at this
    omega
  set w := famW e₀ with hw
  have hwl : w.length ≤ L := (famW_facts e₀).1
  set α : List (YA Bool Bool) → Bool := fun ys =>
    (RData.wd ys).elim false fun w => decide (R.gw false w ≤ R.gw true w) with hα
  have hαg : ∀ ys w, RData.wd ys = some w → R.gmax w ≤ R.gw (α ys) w := by
    intro ys w hys
    simp only [hα, hys, Option.elim_some]
    unfold RData.gmax
    by_cases h : R.gw false w ≤ R.gw true w
    · simp [h]
    · simp [h, (not_le.1 h).le]
  set c : ℝ := (1 / 2) ^ (8 * L) / (9216 * Real.log 2) with hc
  have hc0 : 0 < c := by positivity
  rw [hW, R.capFb_eq]
  refine le_dualBound _ G T _ (1 + c * (L + 1)) fun n => ⟨0, RData.unif α, ?_⟩
  refine R.dualVal_unif_ge 0 hκ G T α n _ fun hT => ?_
  have h1 := R.gain_unif_ge 0 α R.gmax (fun w => (R.gmax_bounds w).1) (fun w => (R.gmax_bounds w).2) hαg n
  have hstep : ∀ t ∈ range n, (if L < t then c else 0) ≤
      R.Ex (RData.unif α) 0 t (fun l => R.stepKL 0 G T (l.map Prod.snd)) := by
    intro t ht
    have hle : R.Ex (RData.unif α) 0 t (fun l => 2 / Real.log 2 * ((1 / 2 : ℝ) ^ (3 * L) / 96) ^ 2 *
        atWord w (l.map Prod.snd)) ≤
        R.Ex (RData.unif α) 0 t (fun l => R.stepKL 0 G T (l.map Prod.snd)) := by
      refine R.Ex_mono _ 0 fun h hh => ?_
      have hP := R.stepKL_ge 0 hκ G T (h.map Prod.snd)
        (hT _ (by simpa [hh] using Finset.mem_range.1 ht)) Emk
      refine le_trans ?_ hP
      unfold atWord
      split_ifs with hwd
      · rw [mul_one]
        have e1 : ∑ y ∈ Emk, R.q0 (R.bel 0 (h.map Prod.snd)) y = pm w := by
          rw [sum_Emk, R.bel_of_wd 0 hwd]
          simp only [RData.q0]
          rw [sum_zmod4, hR, ex_mk]; simp only [pm]; ring
        rw [e1]
        have h3 := pow_le_pow_left₀ (by positivity) (he₀ (G.node (h.map Prod.snd))) 2
        rw [sq_abs] at h3
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      · rw [mul_zero]; positivity
    refine le_trans ?_ hle
    rw [R.Ex_const_mul]
    split_ifs with hLt
    · have h3 := word_prob R (RData.unif α) 0 w (t := t) (by omega)
      rw [Fintype.card_bool] at h3
      have h4 : (1 / 2 : ℝ) ^ (2 * L) ≤ (1 / (2 * ((2 : ℕ) : ℝ))) ^ w.length := by
        rw [pow_mul]; norm_num
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hwl
      have h5 : 1 / 2 * (1 / 2 : ℝ) ^ (2 * L) ≤
          R.Ex (RData.unif α) 0 t (fun l => atWord w (l.map Prod.snd)) := by linarith
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (by positivity))
      rw [hc]
      have : (1 / 2 : ℝ) ^ (8 * L) = ((1 / 2) ^ (3 * L)) ^ 2 * (1 / 2) ^ (2 * L) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      rw [this]; field_simp <;> norm_num
    · exact mul_nonneg (by positivity) (hsum_nonneg fun l _ =>
        mul_nonneg (R.joint_nonneg _ _ _) (atWord_nonneg _ _))
  have h3 := Finset.sum_le_sum hstep
  have h4 : ∀ n : ℕ, c * ((n : ℝ) - (L + 1)) ≤ ∑ t ∈ range n, if L < t then c else 0 := by
    intro n
    induction n with
    | zero => simp; nlinarith
    | succ n ih =>
      rw [Finset.sum_range_succ]
      split_ifs with h
      · push_cast; linarith
      · have h5 : (n : ℝ) ≤ L := by exact_mod_cast not_lt.1 h
        have h6 : 0 ≤ ∑ t ∈ range n, (if L < t then c else 0) :=
          Finset.sum_nonneg fun t _ => by split_ifs <;> [exact hc0.le; exact le_rfl]
        push_cast; nlinarith
  linarith [h4 n]

/-- The gap in terms of the number `M` of nodes: at least `2^{-8⌈2√M⌉}/(9216 ln 2)`. -/
theorem qgraph_gap_nodes {Q : Type} [Fintype Q] (G : QGraph (YA Bool Bool) Q)
    (T : TestKernel (YA Bool Bool) Q) :
    ((Wex.capFb + (1 / 2) ^ (8 * ⌈2 * √(Fintype.card Q : ℝ)⌉₊) / (9216 * Real.log 2) : ℝ) : EReal) ≤
      Wex.dualBound G T := by
  apply qgraph_gap_lower
  set M := Fintype.card Q
  have hM : 1 ≤ M := Fintype.card_pos_iff.2 ⟨G.q₀⟩
  set L := ⌈2 * √(M : ℝ)⌉₊
  have h1 : 2 * √(M : ℝ) ≤ L := Nat.le_ceil _
  have h2 : 4 * M ≤ L * L := by
    have h3 : √(M : ℝ) ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg _)
    have h4 : (4 * M : ℝ) ≤ L * L := by nlinarith [Real.sqrt_nonneg (M : ℝ)]
    exact_mod_cast h4
  have hL : 2 ≤ L := by nlinarith
  rcases Nat.even_or_odd' (L + 1) with ⟨m, hm | hm⟩
  · have e1 : (L + 1) / 2 = m := by omega
    have e2 : L + 1 - m = m := by omega
    rw [e1, e2]
    have : L = 2 * m - 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have : L = 2 * k + 1 := by omega
    rw [this] at h2; nlinarith
  · have e1 : (L + 1) / 2 = m := by omega
    have e2 : L + 1 - m = m + 1 := by omega
    rw [e1, e2]
    have : L = 2 * m := by omega
    rw [this] at h2; nlinarith

/-! ### Upper bound: the counting graph -/

/-- Nodes of the counting graph: a length `s ≤ L` with a number `i ≤ s` of pluses, or overflow. -/
abbrev CNode (L : ℕ) := Option (Σ s : Fin (L + 1), Fin ((s : ℕ) + 1))

theorem card_CNode (L : ℕ) : Fintype.card (CNode L) = (L + 1) * (L + 2) / 2 + 1 := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun s => s + 1)]
  congr 1
  have h : ∀ m, 2 * ∑ s ∈ range m, (s + 1) = m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  exact (Nat.div_eq_of_eq_mul_right (by norm_num) (h (L + 1)).symm).symm

/-- The counting graph. -/
def cGraph (L : ℕ) : QGraph (YA Bool Bool) (CNode L) where
  q₀ := none
  g q y := match y with
    | .inr _ => some ⟨⟨0, Nat.succ_pos L⟩, ⟨0, Nat.succ_pos _⟩⟩
    | .inl b => match q with
      | none => none
      | some ⟨s, i⟩ => if h : (s : ℕ) + 1 < L + 1 then
          some ⟨⟨s + 1, h⟩, ⟨i + (if b then 1 else 0), by
            have := i.isLt; show _ < (s : ℕ) + 1 + 1; split_ifs <;> omega⟩⟩
        else none

/-- What a node of the counting graph knows about the renewal word. -/
def cRel {L : ℕ} : CNode L → Option (List Bool) → Prop
  | none, o => ∀ w, o = some w → L < w.length
  | some ⟨s, i⟩, o => ∃ w, o = some w ∧ w.length = s ∧ w.count true = i

theorem cRel_node (L : ℕ) (ys : List (YA Bool Bool)) : cRel ((cGraph L).node ys) (RData.wd ys) := by
  induction ys with
  | nil => intro w hw; simp [RData.wd] at hw
  | cons y ys ih =>
    rcases y with b | z
    · change cRel ((cGraph L).g ((cGraph L).node ys) (.inl b)) ((RData.wd ys).map (b :: ·))
      rcases hq : (cGraph L).node ys with _ | ⟨s, i⟩
      · rw [hq] at ih
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
        have := ih v hv
        rw [List.length_cons]; omega
      · rw [hq] at ih
        obtain ⟨v, hv, h1, h2⟩ := ih
        rw [hv]
        simp only [cGraph, Option.map_some]
        split_ifs with h hb
        · refine ⟨b :: v, rfl, by simp [h1], ?_⟩
          subst hb; simp [h2]
        · refine ⟨b :: v, rfl, by simp [h1], ?_⟩
          have : b = false := by simpa using hb
          subst this; simp [h2]
        · intro w hw
          simp only [Option.some.injEq] at hw
          subst hw
          rw [List.length_cons]; omega
    · exact ⟨[], rfl, rfl, rfl⟩

/-- State law assumed at a node. -/
noncomputable def cLaw {L : ℕ} (q : CNode L) : Fin 3 → ℝ :=
  match q with
  | none => fun _ => 1 / 3
  | some ⟨s, i⟩ => (exData 1 one_mem).bw (List.replicate i true ++ List.replicate (s - i) false)

theorem cLaw_prob {L : ℕ} (q : CNode L) : (∀ s, 0 ≤ cLaw q s) ∧ ∑ s, cLaw q s = 1 := by
  rcases q with _ | ⟨s, i⟩
  · exact ⟨fun s => by simp [cLaw], by simp [cLaw]⟩
  · exact (exData 1 one_mem).bw_prob _

/-- Test kernel of the counting graph. -/
noncomputable def cKern (L : ℕ) : TestKernel (YA Bool Bool) (CNode L) where
  T q y := (exData 1 one_mem).q0 (cLaw q) y
  nonneg q y := (exData 1 one_mem).q0_nonneg (cLaw_prob q).1 y
  sum_one q := (exData 1 one_mem).q0_sum (cLaw_prob q).2

theorem bw_counts {w w' : List Bool} (h1 : w.count true = w'.count true)
    (h2 : w.count false = w'.count false) :
    (exData 1 one_mem).bw w = (exData 1 one_mem).bw w' := by
  funext i
  rw [ex_bw, ex_bw, Aw_eq, Aw_eq, Bw_eq, Bw_eq, h1, h2]

/-- Divergence of the exogenous output law from the one at the uniform state law. -/
theorem kl_unif (β : Fin 3 → ℝ) (hb : ∀ s, 0 ≤ β s) (hs : ∑ s, β s = 1) (φ : Bool → ℝ)
    (hφ : ∀ μ, Real.logb 2 (2 * (exData 1 one_mem).mkP β μ) ≤ φ μ) :
    ∑ y, (exData 1 one_mem).q0 β y * (Real.logb 2 ((exData 1 one_mem).q0 β y) -
      Real.logb 2 ((exData 1 one_mem).q0 (fun _ => 1 / 3) y)) ≤
      1 / 2 * ∑ μ, (exData 1 one_mem).mkP β μ * φ μ := by
  have hm : ∀ μ, (exData 1 one_mem).mkP (fun _ => 1 / 3) μ = 1 / 2 := by
    intro μ
    cases μ <;> simp [RData.mkP, exData, kap, Fin.sum_univ_three] <;> norm_num
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have e1 : ∀ j : Bool, (exData 1 one_mem).q0 β (.inl j) =
      (exData 1 one_mem).q0 (fun _ => 1 / 3) (.inl j) := fun j => rfl
  simp only [e1, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hp := (exData 1 one_mem).mk_pos kap_pos hb hs μ
  have e2 : ∀ d : ZMod 4, (exData 1 one_mem).q0 β (.inr (μ, d)) *
      (Real.logb 2 ((exData 1 one_mem).q0 β (.inr (μ, d))) -
        Real.logb 2 ((exData 1 one_mem).q0 (fun _ => 1 / 3) (.inr (μ, d)))) =
      1 / 8 * ((exData 1 one_mem).mkP β μ * Real.logb 2 (2 * (exData 1 one_mem).mkP β μ)) := by
    intro d
    simp only [RData.q0, hm]
    rw [← Real.logb_div (by positivity) (by norm_num)]
    have : 1 / 2 * (exData 1 one_mem).mkP β μ * (1 / 4) / (1 / 2 * (1 / 2) * (1 / 4)) =
        2 * (exData 1 one_mem).mkP β μ := by ring
    rw [this]; ring
  simp only [e2]
  rw [sum_zmod4]
  have := mul_le_mul_of_nonneg_left (hφ μ) hp.le
  linarith

/-- Residual divergence after long words. -/
noncomputable def cD (L : ℕ) (w : List Bool) : ℝ :=
  if w.length < L + 1 then 0 else 1 / (288 * Real.log 2) * (1 / 16) ^ w.length

theorem cD_bounds (L : ℕ) (w : List Bool) : 0 ≤ cD L w ∧ cD L w ≤ 1 := by
  have h := Real.log_two_gt_d9
  have h1 : 1 / (288 * Real.log 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : (1 / 16 : ℝ) ^ w.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) < (1 / 16) ^ w.length := by positivity
  unfold cD
  split_ifs
  · norm_num
  · exact ⟨by positivity, by nlinarith [show (0 : ℝ) < 1 / (288 * Real.log 2) by positivity]⟩

theorem cStep (L : ℕ) (s₀ : Fin 3) (ys : List (YA Bool Bool)) :
    (exData 1 one_mem).stepKL s₀ (cGraph L) (cKern L) ys ≤
      RData.lift (cD L) ys + if RData.wd ys = none then 1 else 0 := by
  have hr := cRel_node L ys
  have hb := (exData 1 one_mem).bel_prob s₀ ys
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold RData.stepKL
  rcases hq : (cGraph L).node ys with _ | ⟨s, i⟩
  · rw [hq] at hr
    change ∑ y, _ * (_ - Real.logb 2 ((exData 1 one_mem).q0 (fun _ => 1 / 3) y)) ≤ _
    rcases hw : RData.wd ys with _ | w
    · refine (kl_unif _ hb.1 hb.2 (fun _ => 1) fun μ => ?_).trans ?_
      · have hp := (exData 1 one_mem).mk_pos kap_pos hb.1 hb.2 μ
        have h1 : (exData 1 one_mem).mkP ((exData 1 one_mem).bel s₀ ys) μ ≤ 1 := by
          exact (Finset.single_le_sum (fun μ _ => (exData 1 one_mem).mk_nonneg hb.1 μ) (mem_univ μ)).trans_eq
            ((exData 1 one_mem).mk_sum hb.2)
        rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_one]; linarith
      · simp only [mul_one, (exData 1 one_mem).mk_sum hb.2]
        simp [RData.lift, hw]; norm_num
    · have hlen := hr w hw
      rw [(exData 1 one_mem).bel_of_wd s₀ hw]
      have hb' := (exData 1 one_mem).bw_prob w
      refine (kl_unif _ hb'.1 hb'.2 (fun μ => 1 / Real.log 2 *
        (2 * (exData 1 one_mem).mkP ((exData 1 one_mem).bw w) μ - 1)) fun μ => ?_).trans ?_
      · have hp := (exData 1 one_mem).mk_pos kap_pos hb'.1 hb'.2 μ
        exact logb_le_sub (by positivity)
      · have hs := (exData 1 one_mem).mk_sum hb'.2
        rw [Fintype.sum_bool] at hs ⊢
        have h1 := ex_mk 1 one_mem w
        have h0 : (exData 1 one_mem).mkP ((exData 1 one_mem).bw w) false =
            1 / 2 - (1 * Aw w - Bw w) / 24 := by linarith
        rw [h1, h0]
        have hl : RData.lift (cD L) ys = 1 / (288 * Real.log 2) * (1 / 16) ^ w.length := by
          simp only [RData.lift, hw, Option.elim_some, cD]
          rw [if_neg (by omega)]
        rw [hl]
        simp only [reduceCtorEq, if_false, add_zero]
        obtain ⟨a1, a2, a3, a4⟩ := AB_bounds w
        have h5 : (Aw w - Bw w) ^ 2 ≤ (1 / 16) ^ w.length := by
          have : |Aw w - Bw w| ≤ (1 / 4) ^ w.length := by rw [abs_le]; constructor <;> linarith
          have h6 := pow_le_pow_left₀ (abs_nonneg _) this 2
          rw [sq_abs, ← pow_mul, mul_comm, pow_mul] at h6
          norm_num at h6 ⊢; exact h6
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 1 / (288 * Real.log 2))
        refine le_trans (le_of_eq ?_) h6
        field_simp; ring
  · rw [hq] at hr
    obtain ⟨w, hw, h1, h3⟩ := hr
    have hlaw : (cKern L).T (some ⟨s, i⟩) = (exData 1 one_mem).q0 ((exData 1 one_mem).bel s₀ ys) := by
      funext y
      rw [(exData 1 one_mem).bel_of_wd s₀ hw]
      change (exData 1 one_mem).q0 ((exData 1 one_mem).bw _) y = _
      congr 1
      have hc := List.count_true_add_count_false w
      apply bw_counts
      · simp [List.count_append, List.count_replicate, h3]
      · simp [List.count_append, List.count_replicate]; omega
    rw [hlaw]
    simp only [sub_self, mul_zero, Finset.sum_const_zero, hw]
    simp only [reduceCtorEq, if_false, add_zero, RData.lift, hw, Option.elim_some]
    exact (cD_bounds L w).1

/-- **Duality gap, upper bound.** The counting graph with `(L+1)(L+2)/2 + 1` nodes and a strictly
positive test kernel is within `2^{-5L}/(17856 ln 2)` of the feedback capacity. -/
theorem qgraph_gap_upper (L : ℕ) : (∀ q y, 0 < (cKern L).T q y) ∧
    Wex.dualBound (cGraph L) (cKern L) ≤
      ((Wex.capFb + (1 / 2) ^ (5 * L) / (17856 * Real.log 2) : ℝ) : EReal) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : ∀ q y, 0 < (cKern L).T q y := fun q y =>
    (exData 1 one_mem).q0_pos kap_pos (cLaw_prob q).1 (cLaw_prob q).2 y
  refine ⟨hpos, ?_⟩
  have htail := Eword_le_tail (g := cD L) (c := 1 / (288 * Real.log 2)) (r := 1 / 16) (n := L + 1)
    (by norm_num) (by norm_num) (by positivity) (fun w => (cD_bounds L w).1)
    (fun w hw => by unfold cD; rw [if_pos hw]) (fun w hw => by unfold cD; rw [if_neg (by omega)])
  have e : 1 / (288 * Real.log 2) / 2 * (1 / 16 / 2) ^ (L + 1) / (1 - 1 / 16 / 2) =
      (1 / 2 : ℝ) ^ (5 * L) / (17856 * Real.log 2) := by
    rw [pow_mul, pow_succ]; norm_num; field_simp <;> norm_num
  rw [e] at htail
  have hle : Wex.dualBound (cGraph L) (cKern L) ≤
      ((1 / 8 * Eword (exData 1 one_mem).gmax + Eword (cD L) : ℝ) : EReal) :=
    dualBound_le _ _ _ _ 3 fun n s₀ π =>
      (exData 1 one_mem).dualVal_le s₀ π kap_pos (cGraph L) (cKern L) hpos (fun _ _ _ => rfl) n (cD L)
        (fun w => (cD_bounds L w).1) (fun w => (cD_bounds L w).2) (cStep L s₀)
  refine hle.trans (EReal.coe_le_coe_iff.2 ?_)
  have : Wex.capFb = 1 / 8 * Eword (exData 1 one_mem).gmax := (exData 1 one_mem).capFb_eq
  rw [this]; linarith

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
