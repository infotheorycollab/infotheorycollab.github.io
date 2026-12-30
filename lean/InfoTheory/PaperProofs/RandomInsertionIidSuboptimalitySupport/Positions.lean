import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Local

/-! # Cumulative lengths, genuine and inserted positions, prefixes and tail swaps. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

/-- Cumulative emission length `L_j` of the first `j` sites. -/
def Lc {m : ℕ} (j : ℕ) (h : Fin m → Option Bool) : ℕ := ∑ i : Fin m, if i.val < j then ell (h i) else 0

theorem Lc_zero {m : ℕ} (h : Fin m → Option Bool) : Lc 0 h = 0 := by simp [Lc]

theorem Lc_cons_succ {m : ℕ} (j : ℕ) (s : Option Bool) (h : Fin m → Option Bool) :
    Lc (j + 1) (Fin.cons s h : Fin (m + 1) → Option Bool) = ell s + Lc j h := by
  simp [Lc, Fin.sum_univ_succ]

theorem Lc_of_fin0 (j : ℕ) (h : Fin 0 → Option Bool) : Lc j h = 0 := by simp [Lc]

theorem Lc_succ {m : ℕ} (j : ℕ) (hj : j < m) (h : Fin m → Option Bool) :
    Lc (j + 1) h = Lc j h + ell (h ⟨j, hj⟩) := by
  unfold Lc
  have e : ell (h ⟨j, hj⟩) = ∑ i : Fin m, if i = ⟨j, hj⟩ then ell (h i) else 0 := by simp
  rw [e, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : i.val < j
  · have : i ≠ ⟨j, hj⟩ := fun e => by rw [e] at h1; exact lt_irrefl _ h1
    simp [h1, Nat.lt_succ_of_lt h1, this]
  · by_cases h2 : i.val = j
    · have : i = ⟨j, hj⟩ := Fin.ext h2
      simp [this]
    · have : ¬ i.val < j + 1 := by omega
      have h3 : i ≠ ⟨j, hj⟩ := fun e => h2 (by rw [e])
      simp [h1, this, h3]

theorem ell_le_two (s : Option Bool) : ell s ≤ 2 := by cases s <;> simp [ell]
theorem one_le_ell (s : Option Bool) : 1 ≤ ell s := by cases s <;> simp [ell]

theorem Lc_le_two_mul {m : ℕ} (j : ℕ) (h : Fin m → Option Bool) : Lc j h ≤ 2 * j := by
  induction m generalizing j with
  | zero => simp [Lc_of_fin0]
  | succ m ih =>
    rw [← Fin.cons_self_tail h]
    cases j with
    | zero => simp [Lc_zero]
    | succ j => rw [Lc_cons_succ]; have := ih j (Fin.tail h); have := ell_le_two (h 0); omega

theorem Lc_mono {m : ℕ} (h : Fin m → Option Bool) {j j' : ℕ} (hj : j ≤ j') : Lc j h ≤ Lc j' h :=
  sum_le_sum fun i _ => by split_ifs with a b <;> omega

/-- Strict increase inside the word. -/
theorem Lc_lt_succ {m : ℕ} {j : ℕ} (hj : j < m) (h : Fin m → Option Bool) :
    Lc j h < Lc (j + 1) h := by
  rw [Lc_succ j hj]; have := one_le_ell (h ⟨j, hj⟩); omega

theorem Lc_strictMono {m : ℕ} (h : Fin m → Option Bool) {j j' : ℕ} (hjj : j < j')
    (hj' : j' ≤ m) : Lc j h < Lc j' h :=
  (Lc_lt_succ (by omega) h).trans_le (Lc_mono h (by omega))

/-- The genuine position of input bit `i` carries `x_i`. -/
theorem out_get_genuine {m : ℕ} (x : Fin m → Bool) (h : Fin m → Option Bool) (i : Fin m) :
    (out x h)[Lc i.val h]? = some (x i) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h, out_cons]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [Lc_zero]
    · rw [Fin.val_succ, Lc_cons_succ, Fin.cons_succ]
      have := ih (Fin.tail x) (Fin.tail h) i'
      rw [show ell (h 0) + Lc i' (Fin.tail h) = ((h 0).toList.length + 1) + Lc i' (Fin.tail h)
        by simp [ell]]
      rw [← List.cons_append, List.getElem?_append_right (by simp)]
      simpa using this

/-- An inserted bit sits right after its genuine bit. -/
theorem out_get_inserted {m : ℕ} (x : Fin m → Bool) (h : Fin m → Option Bool) (i : Fin m)
    {z : Bool} (hz : h i = some z) : (out x h)[Lc i.val h + 1]? = some z := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h, out_cons]
    revert hz
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro hz; simp [Lc_zero, hz]
    · intro hz
      rw [Fin.val_succ, Lc_cons_succ]
      have := ih (Fin.tail x) (Fin.tail h) i' hz
      rw [show ell (h 0) + Lc i' (Fin.tail h) + 1 =
        ((h 0).toList.length + 1) + (Lc i' (Fin.tail h) + 1) by simp [ell]; ring]
      rw [← List.cons_append, List.getElem?_append_right (by simp)]
      simpa using this

/-- Emission of the first `j` sites. -/
def pre {m : ℕ} (j : ℕ) (x : Fin m → Bool) (h : Fin m → Option Bool) : List Bool :=
  emitL ((List.ofFn x).take j) ((List.ofFn h).take j)

/-- Emission of the sites from `j` on. -/
def suf {m : ℕ} (j : ℕ) (x : Fin m → Bool) (h : Fin m → Option Bool) : List Bool :=
  emitL ((List.ofFn x).drop j) ((List.ofFn h).drop j)

theorem out_eq_pre_suf {m : ℕ} (j : ℕ) (x : Fin m → Bool) (h : Fin m → Option Bool) :
    out x h = pre j x h ++ suf j x h := by
  unfold out pre suf
  rw [← emitL_append (by simp)]
  simp

theorem length_emitL {xs : List Bool} {hs : List (Option Bool)} (hl : xs.length = hs.length) :
    (emitL xs hs).length = (hs.map ell).sum := by
  induction xs generalizing hs with
  | nil => cases hs <;> simp_all [emitL]
  | cons b xs ih =>
    cases hs with
    | nil => simp at hl
    | cons s hs =>
      simp only [emitL, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [ih (by simpa using hl)]; simp [ell]; ring

theorem length_pre {m : ℕ} (j : ℕ) (x : Fin m → Bool) (h : Fin m → Option Bool) :
    (pre j x h).length = Lc j h := by
  unfold pre
  rw [length_emitL (by simp)]
  induction m generalizing j with
  | zero => simp [Lc_of_fin0]
  | succ m ih =>
    rw [← Fin.cons_self_tail h]
    cases j with
    | zero => simp [Lc_zero]
    | succ j =>
      rw [Lc_cons_succ, ← ih j (Fin.tail x) (Fin.tail h)]
      simp [List.ofFn_succ]
      rfl

/-- Mixing two histories: sites before `τ` from `h`, the rest from `h'`. -/
def mix {m : ℕ} (τ : ℕ) (h h' : Fin m → Option Bool) : Fin m → Option Bool :=
  fun i => if i.val < τ then h i else h' i

theorem take_ofFn_mix {m : ℕ} (τ : ℕ) (h h' : Fin m → Option Bool) :
    (List.ofFn (mix τ h h')).take τ = (List.ofFn h).take τ := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_ofFn, mix]
  simp at h1
  rw [if_pos h1.1]

theorem drop_ofFn_mix {m : ℕ} (τ : ℕ) (h h' : Fin m → Option Bool) :
    (List.ofFn (mix τ h h')).drop τ = (List.ofFn h').drop τ := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, List.getElem_ofFn, mix]
  rw [if_neg (by simp)]

theorem pre_mix {m : ℕ} (τ : ℕ) (x : Fin m → Bool) (h h' : Fin m → Option Bool) :
    pre τ x (mix τ h h') = pre τ x h := by
  unfold pre; rw [take_ofFn_mix]

theorem suf_mix {m : ℕ} (τ : ℕ) (x : Fin m → Bool) (h h' : Fin m → Option Bool) :
    suf τ x (mix τ h h') = suf τ x h' := by
  unfold suf; rw [drop_ofFn_mix]

theorem Lc_mix {m : ℕ} {τ j : ℕ} (hj : j ≤ τ) (h h' : Fin m → Option Bool) :
    Lc j (mix τ h h') = Lc j h := by
  unfold Lc mix
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < j
  · simp [hi, show i.val < τ by omega]
  · simp [hi]

theorem mix_mix {m : ℕ} (τ : ℕ) (h h' : Fin m → Option Bool) :
    mix τ (mix τ h h') (mix τ h' h) = h := by
  funext i; unfold mix; split_ifs <;> rfl

theorem hw_mix (p : ℝ) {m : ℕ} (τ : ℕ) (h h' : Fin m → Option Bool) :
    hw p (mix τ h h') * hw p (mix τ h' h) = hw p h * hw p h' := by
  unfold hw
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold mix; split_ifs <;> ring

theorem A1_mix {m : ℕ} {τ : ℕ} (hτ : 1 ≤ τ) (h h' : Fin m → Option Bool) :
    A1 (mix τ h h') = A1 h := by
  cases m with
  | zero => simp [A1]
  | succ m =>
    unfold A1
    simp [List.ofFn_succ, mix, show (0 : ℕ) < τ by omega]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
