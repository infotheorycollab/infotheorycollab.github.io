import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Flip
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Ident

/-! # Lemma 5: hybrid outputs and the telescoping identity. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {n : ℕ}

/-- Input with every genuine bit at an output position `< t` replaced by `0`. -/
def zx (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) : Fin n → Bool :=
  fun i => if Lc i.val h < t then false else x i

/-- The hybrid output `Y^{(t)}`. -/
def Yh (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) : List Bool := out (zx t x h) h

theorem Lc_of_mask {h h' : Fin n → Option Bool} (hm : mask h = mask h') (j : ℕ) :
    Lc j h = Lc j h' :=
  Lc_congr fun s _ => by
    have := congrFun hm s
    simp only [mask] at this
    rw [ell_eq_isNone, ell_eq_isNone, this]

theorem zx_of_mask (t : ℕ) (x : Fin n → Bool) {h h' : Fin n → Option Bool} (hm : mask h = mask h') :
    zx t x h = zx t x h' := by
  funext i; unfold zx; rw [Lc_of_mask hm]

theorem ent_mask_Yh (t : ℕ) (x : Fin n → Bool) :
    ent (hw p) (fun h => (mask h, Yh t x h)) = ent (hw p) (id : (Fin n → Option Bool) → _) := by
  refine ent_congr fun h h' => ?_
  simp only [Prod.mk.injEq, id]
  constructor
  · rintro ⟨hm, hy⟩
    unfold Yh at hy
    rw [zx_of_mask t x hm] at hy
    exact hist_determined _ hm hy
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem cent_mask_Yh (t : ℕ) (x : Fin n → Bool) :
    cent (hw p) mask (Yh t x) = ent (hw p) (id : (Fin n → Option Bool) → _) - ent (hw p) (Yh t x) := by
  unfold cent; rw [ent_mask_Yh]

theorem Yh_zero (x : Fin n → Bool) : Yh 0 x = out x := by
  funext h
  have e : zx 0 x h = x := funext fun i => by unfold zx; simp
  unfold Yh; rw [e]

theorem Yh_top (x : Fin n → Bool) : Yh (2 * n) x = out (fun _ => false) := by
  funext h; unfold Yh; congr 1; funext i
  have := Lc_le_two_mul i.val h
  have := i.isLt
  simp only [zx]; rw [if_pos (by omega)]

/-- Telescoping: `H_n(0^n) - H_n(x) = Σ_{t < 2n} (H(Y^{(t)}) - H(Y^{(t+1)}))`. -/
theorem HH_zero_sub (x : Fin n → Bool) :
    HH p (fun _ : Fin n => false) - HH p x =
      ∑ t ∈ range (2 * n), (ent (hw p) (Yh t x) - ent (hw p) (Yh (t + 1) x)) := by
  rw [sum_range_sub' (fun t => ent (hw p) (Yh t x)), Yh_zero, Yh_top]
  unfold HH
  have h1 := cent_mask_Yh (p := p) 0 x
  have h2 := cent_mask_Yh (p := p) (2 * n) x
  rw [Yh_zero] at h1; rw [Yh_top] at h2
  rw [h1, h2]; ring

/-- Changing one input bit changes the output at its genuine position only. -/
theorem out_update_x (x : Fin n → Bool) (h : Fin n → Option Bool) (i : Fin n) (b : Bool) :
    out (Function.update x i b) h = (out x h).set (Lc i.val h) b := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h]
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.update_cons_zero, out_cons, out_cons]; simp [Lc_zero]
    · rw [← Fin.cons_update, out_cons, out_cons, ih, Fin.val_succ, Lc_cons_succ]
      simp only [ell]
      rw [show (h 0).toList.length + 1 + Lc i' (Fin.tail h) =
        ((h 0).toList.length + Lc i' (Fin.tail h)) + 1 by ring, List.set_cons_succ,
        List.set_append_right _ _ (by omega)]
      simp

/-- Changing one inserted bit changes the output at its position only. -/
theorem out_update_h (x : Fin n → Bool) (h : Fin n → Option Bool) (i : Fin n) {z : Bool}
    (hz : h i = some z) (z' : Bool) :
    out x (Function.update h i (some z')) = (out x h).set (Lc i.val h + 1) z' := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail h]
    rw [← Fin.cons_self_tail h] at hz
    revert hz
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro hz
      simp only [Fin.cons_zero] at hz
      rw [Fin.update_cons_zero, out_cons, out_cons, hz]; simp [Lc_zero]
    · intro hz
      simp only [Fin.cons_succ] at hz
      rw [← Fin.cons_update, out_cons, out_cons, ih _ _ _ hz, Fin.val_succ, Lc_cons_succ]
      simp only [ell]
      rw [show (h 0).toList.length + 1 + Lc i' (Fin.tail h) + 1 =
        ((h 0).toList.length + (Lc i' (Fin.tail h) + 1)) + 1 by ring, List.set_cons_succ,
        List.set_append_right _ _ (by omega)]
      simp

theorem Lc_inj {h : Fin n → Option Bool} {i i' : Fin n} (e : Lc i.val h = Lc i'.val h) : i = i' := by
  rcases lt_trichotomy i.val i'.val with c | c | c
  · exact absurd e (Lc_strictMono h c (by omega)).ne
  · exact Fin.ext c
  · exact absurd e.symm (Lc_strictMono h c (by omega)).ne

theorem zx_succ_gen (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) {i : Fin n}
    (hi : Lc i.val h = t) : zx (t + 1) x h = Function.update (zx t x h) i false := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [zx, hi]
  · rw [Function.update_of_ne hj]
    have : Lc j.val h ≠ t := fun e => hj (Lc_inj (e.trans hi.symm))
    unfold zx
    by_cases c : Lc j.val h < t
    · rw [if_pos c, if_pos (by omega)]
    · rw [if_neg c, if_neg (by omega)]

theorem zx_succ_nogen (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool)
    (hg : ∀ i : Fin n, Lc i.val h ≠ t) : zx (t + 1) x h = zx t x h := by
  funext j
  have := hg j
  unfold zx
  by_cases c : Lc j.val h < t
  · rw [if_pos c, if_pos (by omega)]
  · rw [if_neg c, if_neg (by omega)]

/-- The common part `W = (S, Y_s, s ≠ t)` of `Y^{(t)}` and `Y^{(t+1)}`. -/
def Wt (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) : List Bool := (Yh t x h).set t false

theorem Wt_succ (t : ℕ) (x : Fin n → Bool) (h : Fin n → Option Bool) :
    (Yh (t + 1) x h).set t false = Wt t x h := by
  unfold Wt Yh
  by_cases hg : ∃ i : Fin n, Lc i.val h = t
  · obtain ⟨i, hi⟩ := hg
    rw [zx_succ_gen t x h hi, out_update_x, hi, List.set_set]
  · push Not at hg
    rw [zx_succ_nogen t x h hg]

/-- `Y` is recovered from `W` and the bit at `t`. -/
theorem ent_split (t : ℕ) (Y W : (Fin n → Option Bool) → List Bool)
    (hW : ∀ h, W h = (Y h).set t false) :
    ent (hw p) Y = cent (hw p) (fun h => decide ((Y h)[t]? = some true)) W + ent (hw p) W := by
  unfold cent
  have : ent (hw p) Y = ent (hw p) (fun h => (decide ((Y h)[t]? = some true), W h)) := by
    refine ent_congr fun h h' => ?_
    simp only [Prod.mk.injEq]
    constructor
    · intro e; rw [hW, hW, e]; exact ⟨rfl, rfl⟩
    · rintro ⟨e1, e2⟩
      rw [hW, hW] at e2
      have hl : (Y h).length = (Y h').length := by
        have := congrArg List.length e2; simpa using this
      by_cases ht : t < (Y h).length
      · have ht' : t < (Y h').length := hl ▸ ht
        have v1 : (Y h)[t]? = some ((Y h)[t]) := List.getElem?_eq_getElem ht
        have v2 : (Y h')[t]? = some ((Y h')[t]) := List.getElem?_eq_getElem ht'
        have hb : (Y h)[t] = (Y h')[t] := by
          rw [v1, v2] at e1
          cases a : (Y h)[t] <;> cases b : (Y h')[t] <;> simp_all
        calc Y h = ((Y h).set t false).set t ((Y h)[t]) := by
              rw [List.set_set, List.set_getElem_self]
          _ = ((Y h').set t false).set t ((Y h')[t]) := by rw [e2, hb]
          _ = Y h' := by rw [List.set_set, List.set_getElem_self]
      · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)] at e2
        exact e2
  rw [this]; ring

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
