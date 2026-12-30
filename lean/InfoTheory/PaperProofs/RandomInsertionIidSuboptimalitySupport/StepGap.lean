import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Hybrid
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Strong

/-! # Lemma 5, one step: the entropy drop at a single output position. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

section Abstract

variable {Ω β : Type*} [Fintype Ω]

theorem ite_split_le (a b w : Prop) [Decidable a] [Decidable b] [Decidable w] (c : ℝ)
    (hab : b → a) :
    (if a ∧ w then c else 0) = (if b ∧ w then c else 0) + (if (a ∧ ¬ b) ∧ w then c else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hw : w <;> simp_all

theorem ite4_le (a b c d w : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable w] {μ : ℝ} (hμ : 0 ≤ μ)
    (hab : a → ¬ b) (hac : a → ¬ c) (had : a → ¬ d) (hbc : b → ¬ c) (hbd : b → ¬ d)
    (hcd : c → ¬ d) :
    (if a ∧ w then μ else 0) + (if b ∧ w then μ else 0) + (if c ∧ w then μ else 0) +
      (if d ∧ w then μ else 0) ≤ if w then μ else 0 := by
  by_cases hw : w <;> by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    by_cases hd : d <;> simp_all

theorem ite_mono_le (a b w : Prop) [Decidable a] [Decidable b] [Decidable w] {μ : ℝ}
    (hμ : 0 ≤ μ) (hab : a → b) :
    (if a ∧ w then μ else 0) ≤ if b ∧ w then μ else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hw : w <;> simp_all

theorem ite_nonneg' (a : Prop) [Decidable a] {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ if a then μ else 0 := by
  split_ifs <;> simp [hμ]

/-- The class-wise gap. -/
theorem class_gap {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (W : Ω → β)
    (Fa Fb : Ω → Bool) (I0 E0 E1 : Ω → Prop) (σ : Equiv.Perm Ω)
    (hab : ∀ ω, Fb ω = true → Fa ω = true)
    (hI0a : ∀ ω, I0 ω → Fa ω = false) (hI0b : ∀ ω, I0 ω → Fb ω = false)
    (hσμ : ∀ ω, μ (σ ω) = μ ω) (hσW : ∀ ω, W (σ ω) = W ω) (hσI : ∀ ω, I0 (σ ω) ↔ Fb ω = true)
    (hE0 : ∀ ω, E0 ω → Fa ω = false ∧ Fb ω = false ∧ ¬ I0 ω)
    (hE1 : ∀ ω, E1 ω → Fa ω = true ∧ Fb ω = false)
    (hEq : ∀ ω, (∑ ω', if E0 ω' ∧ W ω' = W ω then μ ω' else 0) =
      ∑ ω', if E1 ω' ∧ W ω' = W ω then μ ω' else 0)
    (ω : Ω) :
    2 * ((∑ ω', if E0 ω' ∧ W ω' = W ω then μ ω' else 0) / mass μ W ω) ^ 2 ≤
      Real.binEntropy (post μ Fa W ω) - Real.binEntropy (post μ Fb W ω) := by
  have hμ' : ∀ ω, 0 ≤ μ ω := fun ω => (hμ ω).le
  set M := mass μ W ω with hMdef
  have hM : 0 < M := (hμ ω).trans_le (self_le_mass hμ' W ω)
  set At := ∑ ω', if Fa ω' = true ∧ W ω' = W ω then μ ω' else 0 with hAtdef
  set Ab := ∑ ω', if Fb ω' = true ∧ W ω' = W ω then μ ω' else 0 with hAbdef
  set B := ∑ ω', if (Fa ω' = true ∧ ¬ Fb ω' = true) ∧ W ω' = W ω then μ ω' else 0 with hBdef
  set I := ∑ ω', if I0 ω' ∧ W ω' = W ω then μ ω' else 0 with hIdef
  set e0 := ∑ ω', if E0 ω' ∧ W ω' = W ω then μ ω' else 0 with he0def
  set e1 := ∑ ω', if E1 ω' ∧ W ω' = W ω then μ ω' else 0 with he1def
  have hpa : post μ Fa W ω = At / M := by
    unfold post; rw [← hMdef]
  have hpb : post μ Fb W ω = Ab / M := by
    unfold post; rw [← hMdef]
  have hAt : At = Ab + B := by
    rw [hAtdef, hAbdef, hBdef, ← sum_add_distrib]
    exact sum_congr rfl fun ω' _ => ite_split_le _ _ _ _ (hab ω')
  have hI : I = Ab := by
    rw [hIdef, hAbdef, ← Equiv.sum_comp σ]
    simp only [hσW, hσμ]
    exact sum_congr rfl fun ω' _ => if_congr (and_congr (hσI ω') Iff.rfl) rfl rfl
  have hsum4 : B + Ab + I + e0 ≤ M := by
    rw [hBdef, hAbdef, hIdef, he0def, hMdef, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    unfold mass
    refine sum_le_sum fun ω' _ => ?_
    refine (ite4_le _ _ _ _ _ (hμ' ω') ?_ ?_ ?_ ?_ ?_ ?_).trans (le_of_eq (if_congr Iff.rfl rfl rfl))
    · intro a b; exact a.2 b
    · intro a c; have := hI0a ω' c; rw [a.1] at this; exact absurd this (by simp)
    · intro a d; have := (hE0 ω' d).1; rw [a.1] at this; exact absurd this (by simp)
    · intro b c; have := hI0b ω' c; rw [b] at this; exact absurd this (by simp)
    · intro b d; have := (hE0 ω' d).2.1; rw [b] at this; exact absurd this (by simp)
    · intro c d; exact (hE0 ω' d).2.2 c
  have he1 : e1 ≤ B := by
    rw [he1def, hBdef]
    refine sum_le_sum fun ω' _ => ite_mono_le _ _ _ (hμ' ω') fun e => ?_
    obtain ⟨a, b⟩ := hE1 ω' e
    exact ⟨a, by rw [b]; simp⟩
  have he0e1 : e0 = e1 := hEq ω
  have he0 : 0 ≤ e0 := sum_nonneg fun ω' _ => ite_nonneg' _ (hμ' ω')
  have hB : 0 ≤ B := sum_nonneg fun ω' _ => ite_nonneg' _ (hμ' ω')
  have hAb : 0 ≤ Ab := sum_nonneg fun ω' _ => ite_nonneg' _ (hμ' ω')
  rw [hpa, hpb]
  have k1 : e0 / M ≤ 1 - At / M - Ab / M := by
    have : 1 - At / M - Ab / M = (M - At - Ab) / M := by field_simp
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hM.le
  have k2 : e0 / M ≤ At / M - Ab / M := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hM.le
  have k0 : 0 ≤ e0 / M := div_nonneg he0 hM.le
  have sg := strong_gap (u := At / M) (v := Ab / M) (div_nonneg hAb hM.le)
    (div_le_div_of_nonneg_right (by linarith) hM.le) (by linarith)
  have km := mul_le_mul k1 k2 k0 (k0.trans k1)
  nlinarith

/-- Summed form, with the Cauchy–Schwarz step. -/
theorem sum_gap {μ : Ω → ℝ} (hμ : ∀ ω, 0 < μ ω) (W : Ω → β)
    (Fa Fb : Ω → Bool) (I0 E0 E1 : Ω → Prop) (σ : Equiv.Perm Ω)
    (hab : ∀ ω, Fb ω = true → Fa ω = true)
    (hI0a : ∀ ω, I0 ω → Fa ω = false) (hI0b : ∀ ω, I0 ω → Fb ω = false)
    (hσμ : ∀ ω, μ (σ ω) = μ ω) (hσW : ∀ ω, W (σ ω) = W ω) (hσI : ∀ ω, I0 (σ ω) ↔ Fb ω = true)
    (hE0 : ∀ ω, E0 ω → Fa ω = false ∧ Fb ω = false ∧ ¬ I0 ω)
    (hE1 : ∀ ω, E1 ω → Fa ω = true ∧ Fb ω = false)
    (hEq : ∀ ω, (∑ ω', if E0 ω' ∧ W ω' = W ω then μ ω' else 0) =
      ∑ ω', if E1 ω' ∧ W ω' = W ω then μ ω' else 0) :
    2 * (∑ ω, if E0 ω then μ ω else 0) ^ 2 / ∑ ω, μ ω ≤
      ∑ ω, μ ω * (Real.binEntropy (post μ Fa W ω) - Real.binEntropy (post μ Fb W ω)) := by
  have hμ' : ∀ ω, 0 ≤ μ ω := fun ω => (hμ ω).le
  set e0 : Ω → ℝ := fun ω => ∑ ω', if E0 ω' ∧ W ω' = W ω then μ ω' else 0 with he0
  have tower : ∑ ω, (if E0 ω then μ ω else 0) = ∑ ω, μ ω * (e0 ω / mass μ W ω) := by
    have := sum_tower hμ' W (fun ω => if E0 ω then (1 : ℝ) else 0)
    have l : ∀ ω, μ ω * (if E0 ω then (1 : ℝ) else 0) = if E0 ω then μ ω else 0 := fun ω => by
      split_ifs <;> simp
    simp only [l] at this
    rw [this]
    refine sum_congr rfl fun ω _ => ?_
    congr 2
    refine sum_congr rfl fun ω' _ => ?_
    by_cases a : E0 ω' <;> by_cases b : W ω' = W ω <;> simp [a, b]
  have hpos : ∀ ω ∈ (univ : Finset Ω), 0 < μ ω := fun ω _ => hμ ω
  have sed := sq_sum_div_le_sum_sq_div univ (fun ω => μ ω * (e0 ω / mass μ W ω)) hpos
  rw [tower, mul_div_assoc]
  calc 2 * ((∑ ω, μ ω * (e0 ω / mass μ W ω)) ^ 2 / ∑ ω, μ ω)
      ≤ 2 * ∑ ω, (μ ω * (e0 ω / mass μ W ω)) ^ 2 / μ ω := by linarith
    _ = ∑ ω, μ ω * (2 * (e0 ω / mass μ W ω) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        have := (hμ ω).ne'
        field_simp
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (class_gap hμ W Fa Fb I0 E0 E1 σ hab hI0a hI0b hσμ hσW hσI hE0 hE1 hEq ω) (hμ' ω)

end Abstract

variable {p : ℝ} {n : ℕ}

/-- Position `t` is the genuine position of some input bit. -/
def genAt (t : ℕ) (h : Fin n → Option Bool) : Prop := ∃ i : Fin n, Lc i.val h = t

/-- Position `t` carries the inserted bit `z` of some site. -/
def insAt (t : ℕ) (h : Fin n → Option Bool) (z : Bool) : Prop :=
  ∃ i : Fin n, h i = some z ∧ Lc i.val h + 1 = t

theorem Lc_tail_succ (h : Fin (n + 1) → Option Bool) (j : ℕ) :
    Lc (j + 1) h = ell (h 0) + Lc j (Fin.tail h) := by
  have := Lc_cons_succ j (h 0) (Fin.tail h)
  rwa [Fin.cons_self_tail] at this

theorem classify (x : Fin n → Bool) (h : Fin n → Option Bool) {t : ℕ}
    (ht : t < (out x h).length) : genAt t h ∨ ∃ z, insAt t h z := by
  induction n generalizing t with
  | zero => simp [out_zero] at ht
  | succ n ih =>
    have hlen : (out x h).length = ell (h 0) + (out (Fin.tail x) (Fin.tail h)).length := by
      conv_lhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h, out_cons]
      simp only [List.length_cons, List.length_append, ell]; omega
    by_cases t0 : t = 0
    · left; exact ⟨0, by simp [Lc_zero, t0]⟩
    by_cases t1 : t = 1 ∧ (h 0).isSome
    · obtain ⟨rfl, hs⟩ := t1
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
      right; exact ⟨z, 0, hz, by simp [Lc_zero]⟩
    have hle : ell (h 0) ≤ t := by
      rcases hh : h 0 with _ | z
      · simp only [ell, Option.toList_none, List.length_nil]; omega
      · have : t ≠ 1 := fun e => t1 ⟨e, by simp [hh]⟩
        simp only [ell, Option.toList_some, List.length_singleton]; omega
    have hlt : t - ell (h 0) < (out (Fin.tail x) (Fin.tail h)).length := by omega
    rcases ih (Fin.tail x) (Fin.tail h) hlt with ⟨i, hi⟩ | ⟨z, i, hz, hi⟩
    · left; refine ⟨i.succ, ?_⟩
      rw [Fin.val_succ, Lc_tail_succ, hi]; omega
    · right; refine ⟨z, i.succ, by simpa [Fin.tail] using hz, ?_⟩
      rw [Fin.val_succ, Lc_tail_succ]; omega

theorem gen_not_ins {h : Fin n → Option Bool} {i i' : Fin n} {z : Bool}
    (hz : h i' = some z) (e : Lc i'.val h + 1 = Lc i.val h) : False := by
  rcases lt_or_ge i'.val i.val with c | c
  · have h1 := Lc_succ i'.val i'.isLt h
    have h2 := Lc_mono h (show i'.val + 1 ≤ i.val from c)
    simp only [Fin.eta, hz, ell, Option.toList_some, List.length_singleton] at h1
    omega
  · have := Lc_mono h c; omega

theorem genAt_not_insAt {t : ℕ} {h : Fin n → Option Bool} (hg : genAt t h) (z : Bool) :
    ¬ insAt t h z := by
  rintro ⟨i', hz, hi'⟩
  obtain ⟨i, hi⟩ := hg
  exact gen_not_ins hz (hi'.trans hi.symm)

/-- The bit at position `t` of `Y^{(t)}`. -/
def Ft (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) : Bool :=
  decide ((Yh t x h)[t]? = some true)

/-- The bit at position `t` of `Y^{(t+1)}`. -/
def F1 (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) : Bool :=
  decide ((Yh (t + 1) x h)[t]? = some true)

theorem Yh_ins (t' : ℕ) (x : Fin n → Bool) {t : ℕ} {h : Fin n → Option Bool} {z : Bool}
    (hi : insAt t h z) : (Yh t' x h)[t]? = some z := by
  obtain ⟨i, hz, hi⟩ := hi
  have g := out_get_inserted (zx t' x h) h i hz
  rw [hi] at g; exact g

theorem F1_iff (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) :
    F1 t x h = true ↔ insAt t h true := by
  unfold F1
  rw [decide_eq_true_iff]
  constructor
  · intro e
    unfold Yh at e
    have ht : t < (out (zx (t + 1) x h) h).length := by
      by_contra c
      rw [List.getElem?_eq_none (not_lt.1 c)] at e
      exact absurd e (by simp)
    rcases classify _ h ht with ⟨i, hi⟩ | ⟨z, i, hz, hi⟩
    · exfalso
      have g := out_get_genuine (zx (t + 1) x h) h i
      rw [hi, e] at g
      simp only [zx, Option.some.injEq] at g
      rw [if_pos (by omega)] at g
      exact absurd g (by simp)
    · have g := out_get_inserted (zx (t + 1) x h) h i hz
      rw [hi, e] at g
      simp only [Option.some.injEq] at g
      exact ⟨i, by rw [hz, g], hi⟩
  · intro hi
    exact Yh_ins (t + 1) x hi

theorem Ft_of_F1 (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) :
    F1 t x h = true → Ft t x h = true := by
  intro e
  unfold Ft; rw [Yh_ins t x ((F1_iff t x h).1 e)]; simp

theorem Ft_of_insFalse {t : ℕ} (x : Fin n → Bool) {h : Fin n → Option Bool}
    (hi : insAt t h false) : Ft t x h = false := by
  unfold Ft; rw [Yh_ins t x hi]; simp

theorem F1_of_insFalse {t : ℕ} (x : Fin n → Bool) {h : Fin n → Option Bool}
    (hi : insAt t h false) : F1 t x h = false := by
  unfold F1; rw [Yh_ins (t + 1) x hi]; simp

theorem F1_of_gen {t : ℕ} (x : Fin n → Bool) {h : Fin n → Option Bool} (hg : genAt t h) :
    F1 t x h = false := by
  cases e : F1 t x h
  · rfl
  · exact absurd ((F1_iff t x h).1 e) (genAt_not_insAt hg true)

/-! ### Flipping the inserted bit at position `t`. -/

/-- Flip the inserted bit sitting at output position `t`, if any. -/
def flipIns (t : ℕ) (h : Fin n → Option Bool) : Fin n → Option Bool :=
  fun i => if Lc i.val h + 1 = t then (h i).map not else h i

theorem mask_flipIns (t : ℕ) (h : Fin n → Option Bool) : mask (flipIns t h) = mask h := by
  funext i; unfold mask flipIns; split_ifs <;> simp

theorem Lc_flipIns (t : ℕ) (h : Fin n → Option Bool) (j : ℕ) : Lc j (flipIns t h) = Lc j h :=
  Lc_of_mask (mask_flipIns t h) j

theorem flipIns_invol (t : ℕ) (h : Fin n → Option Bool) : flipIns t (flipIns t h) = h := by
  funext i
  show (if Lc i.val (flipIns t h) + 1 = t then (flipIns t h i).map not else flipIns t h i) = h i
  rw [Lc_flipIns]
  unfold flipIns
  split_ifs
  · cases h i <;> simp
  · rfl

theorem hw_flipIns (t : ℕ) (h : Fin n → Option Bool) : hw p (flipIns t h) = hw p h := by
  unfold hw; refine prod_congr rfl fun i _ => ?_
  unfold flipIns; split_ifs
  · cases h i <;> simp [sw]
  · rfl

theorem flipIns_of_ins {t : ℕ} {h : Fin n → Option Bool} {i : Fin n} {z : Bool}
    (hz : h i = some z) (hi : Lc i.val h + 1 = t) :
    flipIns t h = Function.update h i (some (!z)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [flipIns, hi, hz]
  · rw [Function.update_of_ne hj]; unfold flipIns
    rw [if_neg]; intro e; exact hj (Lc_inj (h := h) (by omega))

theorem flipIns_of_noins {t : ℕ} {h : Fin n → Option Bool} (hno : ¬ ∃ z, insAt t h z) :
    flipIns t h = h := by
  funext j; unfold flipIns; split_ifs with hj
  · rcases hh : h j with _ | z
    · rfl
    · exact absurd ⟨z, j, hh, hj⟩ hno
  · rfl

theorem Yh_update_ins (t' : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) (i : Fin n)
    {z : Bool} (hz : h i = some z) (z' : Bool) :
    Yh t' x (Function.update h i (some z')) = (Yh t' x h).set (Lc i.val h + 1) z' := by
  have hm : mask (Function.update h i (some z')) = mask h := by
    funext j; by_cases hj : j = i
    · subst hj; simp [mask, hz]
    · simp [mask, Function.update_of_ne hj]
  unfold Yh; rw [zx_of_mask t' x hm, out_update_h _ _ i hz]

theorem Wt_flipIns (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) :
    Wt t x (flipIns t h) = Wt t x h := by
  by_cases hin : ∃ z, insAt t h z
  · obtain ⟨z, i, hz, hi⟩ := hin
    unfold Wt; rw [flipIns_of_ins hz hi, Yh_update_ins t x h i hz, hi, List.set_set]
  · rw [flipIns_of_noins hin]

theorem insAt_flipIns (t : ℕ) (h : Fin n → Option Bool) (z : Bool) :
    insAt t (flipIns t h) z ↔ insAt t h (!z) := by
  constructor
  · rintro ⟨i, hz, hi⟩
    have e := flipIns_of_ins hz hi
    rw [flipIns_invol] at e
    refine ⟨i, by rw [e]; simp, by rw [← Lc_flipIns t h]; exact hi⟩
  · rintro ⟨i, hz, hi⟩
    refine ⟨i, by rw [flipIns_of_ins hz hi]; simp, by rw [Lc_flipIns]; exact hi⟩

/-- The flip as a permutation. -/
def flipPerm (t : ℕ) : Equiv.Perm (Fin n → Option Bool) :=
  Function.Involutive.toPerm (flipIns t) (flipIns_invol t)

/-- **One step of Lemma 5.** For any pair of event families `E0`, `E1` of histories on which
position `t` is genuine and carries `0`, respectively `1`, in `Y^{(t)}`, and which have equal
mass in every class of `W`, the entropy drop is at least `2 P(E0)^2` (nats). -/
theorem step_bound (hp : 0 < p) (hp1 : p < 1) (t : ℕ) (x : Fin n → Bool)
    (E0 E1 : (Fin n → Option Bool) → Prop)
    (hE0 : ∀ h, E0 h → genAt t h ∧ Ft t x h = false)
    (hE1 : ∀ h, E1 h → genAt t h ∧ Ft t x h = true)
    (hEq : ∀ h, (∑ h', if E0 h' ∧ Wt t x h' = Wt t x h then hw p h' else 0) =
      ∑ h', if E1 h' ∧ Wt t x h' = Wt t x h then hw p h' else 0) :
    2 * (∑ h, if E0 h then hw p h else 0) ^ 2 ≤
      ent (hw p) (Yh t x) - ent (hw p) (Yh (t + 1) x) := by
  have hμ : ∀ h : Fin n → Option Bool, 0 < hw p h := hw_pos hp hp1
  have hμ' : ∀ h : Fin n → Option Bool, 0 ≤ hw p h := fun h => (hμ h).le
  have s1 := ent_split (p := p) t (Yh t x) (Wt t x) (fun h => rfl)
  have s2 := ent_split (p := p) t (Yh (t + 1) x) (Wt t x) (fun h => (Wt_succ t x h).symm)
  change ent _ (Yh t x) = cent _ (Ft t x) (Wt t x) + ent _ (Wt t x) at s1
  change ent _ (Yh (t + 1) x) = cent _ (F1 t x) (Wt t x) + ent _ (Wt t x) at s2
  rw [s1, s2, cent_bool hμ', cent_bool hμ']
  have key := sum_gap hμ (Wt t x) (Ft t x) (F1 t x) (fun h => insAt t h false) E0 E1
    (flipPerm t) (Ft_of_F1 t x) (fun h hi => Ft_of_insFalse x hi)
    (fun h hi => F1_of_insFalse x hi) (fun h => hw_flipIns t h) (fun h => Wt_flipIns t x h)
    (fun h => by
      show insAt t (flipIns t h) false ↔ _
      rw [insAt_flipIns, F1_iff]; rfl)
    (fun h e => ⟨(hE0 h e).2, F1_of_gen x (hE0 h e).1, genAt_not_insAt (hE0 h e).1 false⟩)
    (fun h e => ⟨(hE1 h e).2, F1_of_gen x (hE1 h e).1⟩) (fun ω => by convert hEq ω)
  rw [sum_hw, div_one] at key
  simp only [mul_sub, sum_sub_distrib] at key
  linarith

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
