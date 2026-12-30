import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Envelope
import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.History

/-! The pre-optimized single-letter converse for weighted sums. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Y₁ Y₂ Y₃ Y₄ D : Type} [Fintype X] [Fintype Y] [Fintype Y₁] [Fintype Y₂]
  [Fintype Y₃] [Fintype Y₄] [Fintype D]

/-- Weighted sum of the four superposition rates, for general functionals in place of
mutual informations. The indices `k, l, m` are the auxiliaries of receivers 4, 3 and 2. -/
def tv {E : Type} [AddCommMonoid E] {K L M : Type} [Fintype K] [Fintype L] [Fintype M]
    (G₁ G₂ G₃ G₄ : E → ℝ) (t : K → L → M → E) : ℝ :=
  (G₄ (∑ k, ∑ l, ∑ m, t k l m) - ∑ k, G₄ (∑ l, ∑ m, t k l m)) +
  (∑ k, G₃ (∑ l, ∑ m, t k l m) - ∑ k, ∑ l, G₃ (∑ m, t k l m)) +
  (∑ k, ∑ l, G₂ (∑ m, t k l m) - ∑ k, ∑ l, ∑ m, G₂ (t k l m)) +
  ∑ k, ∑ l, ∑ m, G₁ (t k l m)

/-- Total mass of a tower. -/
def mass {K L M : Type} [Fintype K] [Fintype L] [Fintype M] (t : K → L → M → X → ℝ) : ℝ :=
  ∑ x, (∑ k, ∑ l, ∑ m, t k l m) x

variable (W₁ : DMC X Y₁) (W₂ : DMC X Y₂) (W₃ : DMC X Y₃) (W₄ : DMC X Y₄) (a₁ a₂ a₃ a₄ : ℝ)

/-- `h` bounds the weighted superposition sum rate of every single-letter tower. -/
def Bnd (h : ℝ) : Prop := ∀ (K L M : Type) [Fintype K] [Fintype L] [Fintype M]
  (t : K → L → M → X → ℝ), (∀ k l m, 0 ≤ t k l m) →
  tv (fun v => a₁ * prof W₁ v) (fun v => a₂ * prof W₂ v) (fun v => a₃ * prof W₃ v)
    (fun v => a₄ * prof W₄ v) t ≤ h * mass t

/-- The functional whose envelope is optimized before the histories are compared. -/
def diff (v : X → ℝ) : ℝ := a₁ * prof W₁ v - a₂ * prof W₂ v

/-- The pre-optimized functional `F = λ₂J₂ + cav(λ₁J₁ - λ₂J₂)`. -/
def pre (v : X → ℝ) : ℝ := a₂ * prof W₂ v + env (diff W₁ W₂ a₁ a₂) v

variable {W₁ W₂ W₃ W₄ a₁ a₂ a₃ a₄}

lemma diff_nice (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) : Nice (diff W₁ W₂ a₁ a₂) where
  hom c v hc hv := by unfold diff; rw [prof_hom _ c v hc hv, prof_hom _ c v hc hv]; ring
  bdd := ⟨a₁ * Fintype.card Y₁, by positivity, fun v hv => by
    unfold diff
    have a := mul_le_mul_of_nonneg_left (prof_le W₁ hv) h1
    have b := mul_nonneg h2 (prof_nonneg W₂ hv)
    linarith⟩

lemma env_diff_nonneg (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) {v : X → ℝ} (hv : 0 ≤ v) :
    0 ≤ env (diff W₁ W₂ a₁ a₂) v := by
  classical
  have h := sum_le_env (diff_nice (W₁ := W₁) (W₂ := W₂) h1 h2) (fun x => Pi.single x (v x))
    fun x => Pi.single_nonneg.mpr (hv x)
  have e : ∑ x, Pi.single x (v x) = v := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  rw [e] at h
  simpa [diff, prof_point _ _ (hv _)] using h

/-- Simultaneous near-optimal splits with a common index set. -/
lemma common_split {f : (X → ℝ) → ℝ} (h0 : f 0 = 0) (v : D → X → ℝ) (hv : ∀ d, 0 ≤ v d)
    {ε : ℝ} (he : 0 < ε) : ∃ (M : Type) (_ : Fintype M) (w : D → M → X → ℝ),
      (∀ d m, 0 ≤ w d m) ∧ (∀ d, ∑ m, w d m = v d) ∧ ∀ d, env f (v d) - ε ≤ ∑ m, f (w d m) := by
  classical
  choose k u hu hs hl using fun d => near_split (f := f) (hv d) he
  let w : D → (Σ d, Fin (k d)) → X → ℝ := fun d m => if m.1 = d then u m.1 m.2 else 0
  have c {E : Type} [AddCommMonoid E] (g : (X → ℝ) → E) (hg : g 0 = 0) (d : D) :
      ∑ m, g (w d m) = ∑ i, g (u d i) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single d]
    · simp [w]
    · intro b _ hb; simp [w, hb, hg]
    · simp
  refine ⟨_, inferInstance, w, fun d m => ?_, fun d => ?_, fun d => ?_⟩
  · unfold w; split_ifs
    · exact hu _ _
    · exact le_rfl
  · exact (c (fun v => v) rfl d).trans (hs d)
  · rw [c f h0 d]; exact (hl d).le

/-- One step of the converse. The hypothesis `hd` compares the two top levels under the
history of receiver 2 with the pre-optimized functional under the history of receiver 3. -/
lemma step {h c : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h4 : 0 ≤ a₄)
    (ln : IsLessNoisy W₃ W₄) (hb : Bnd W₁ W₂ W₃ W₄ a₁ a₂ a₃ a₄ h) {n : ℕ}
    (hd : ∀ (M : Type) [Fintype M] (q : M → (Fin n → X) → X → ℝ), (∀ m s, 0 ≤ q m s) →
      a₂ * Hist (prof W₂) W₂ n (∑ m, q m) - ∑ m, a₂ * Hist (prof W₂) W₂ n (q m) +
        ∑ m, a₁ * Hist (prof W₁) W₁ n (q m) ≤
      a₂ * Hist (prof W₂) W₃ n (∑ m, q m) + Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q m) +
        c * ∑ s, ∑ x, (∑ m, q m) s x)
    {K L M : Type} [Fintype K] [Fintype L] [Fintype M]
    (q : K → L → M → (Fin n → X) → X → ℝ) (hq : ∀ k l m s, 0 ≤ q k l m s) :
    tv (fun v => a₁ * Hist (prof W₁) W₁ n v) (fun v => a₂ * Hist (prof W₂) W₂ n v)
      (fun v => a₃ * Hist (prof W₃) W₃ n v) (fun v => a₄ * Hist (prof W₄) W₄ n v) q ≤
    (h + c) * ∑ s, ∑ x, (∑ k, ∑ l, ∑ m, q k l m) s x := by
  have q2 (k l) (s) : 0 ≤ (∑ m, q k l m) s := by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun m _ => hq k l m s
  have q3 (k) (s) : 0 ≤ (∑ l, ∑ m, q k l m) s := by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => q2 k l s
  have q4 (s) : 0 ≤ (∑ k, ∑ l, ∑ m, q k l m) s := by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun k _ => q3 k s
  apply le_of_forall_pos_le_add
  intro ε he
  let N : ℝ := Fintype.card ((K × (Fin n → Y₃)) × L) + 1
  have hN : 0 < N := by positivity
  have hf := diff_nice (W₁ := W₁) (W₂ := W₂) h1 h2
  obtain ⟨M', _, w, hw, ws, wl⟩ := common_split hf.hom.zero
    (fun d : (K × (Fin n → Y₃)) × L => cond W₃ n (∑ m, q d.1.1 d.2 m) d.1.2)
    (fun d => cond_nonneg W₃ (q2 _ _) _) (div_pos he hN)
  have B := hb (K × (Fin n → Y₃)) L M' (fun k l m => w (k, l) m) fun k l m => hw _ _
  have s3 (k : K) (y : Fin n → Y₃) : ∑ l, cond W₃ n (∑ m, q k l m) y =
      cond W₃ n (∑ l, ∑ m, q k l m) y := (cond_sum W₃ _ y).symm
  have s4 : ∑ k, ∑ y, cond W₃ n (∑ l, ∑ m, q k l m) y = ∑ s, (∑ k, ∑ l, ∑ m, q k l m) s := by
    simp only [cond_total, Finset.sum_apply]
    exact Finset.sum_comm
  have ms : mass (fun (k : K × (Fin n → Y₃)) l m => w (k, l) m) =
      ∑ s, ∑ x, (∑ k, ∑ l, ∑ m, q k l m) s x := by
    unfold mass
    simp only [ws, Fintype.sum_prod_type, s3]
    rw [s4]
    exact mass_sum _
  rw [ms] at B
  unfold tv at B ⊢
  simp only [ws, Fintype.sum_prod_type, s3] at B
  rw [s4] at B
  -- near optimality of the common split
  have C : ∑ k, ∑ l, Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q k l m) - ε ≤
      ∑ k, ∑ y : Fin n → Y₃, ∑ l, ∑ m, a₁ * prof W₁ (w ((k, y), l) m) -
      ∑ k, ∑ y : Fin n → Y₃, ∑ l, ∑ m, a₂ * prof W₂ (w ((k, y), l) m) := by
    have a := Finset.sum_le_sum (s := Finset.univ) fun d _ => wl d
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at a
    have b : (Fintype.card ((K × (Fin n → Y₃)) × L) : ℝ) * (ε / N) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hN]
      have : (Fintype.card ((K × (Fin n → Y₃)) × L) : ℝ) ≤ N := by simp [N]
      nlinarith
    simp only [Fintype.sum_prod_type, diff, Finset.sum_sub_distrib] at a
    have e : ∑ k, ∑ l, Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q k l m) =
        ∑ k, ∑ y : Fin n → Y₃, ∑ l, env (diff W₁ W₂ a₁ a₂)
          (cond W₃ n (∑ m, q k l m) y) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold Hist
      exact Finset.sum_comm
    rw [e]
    linarith
  -- receiver 4
  have R4 : a₄ * Hist (prof W₄) W₄ n (∑ k, ∑ l, ∑ m, q k l m) ≤
      a₄ * prof W₄ (∑ s, (∑ k, ∑ l, ∑ m, q k l m) s) := by
    apply mul_le_mul_of_nonneg_left _ h4
    have := prof_sup W₄ _ (cond W₄ n (∑ k, ∑ l, ∑ m, q k l m)) (cond_nonneg W₄ q4)
    unfold gap at this
    rw [cond_total] at this
    unfold Hist
    linarith
  have R4' : ∑ k, a₄ * Hist (prof W₄) W₃ n (∑ l, ∑ m, q k l m) ≤
      ∑ k, a₄ * Hist (prof W₄) W₄ n (∑ l, ∑ m, q k l m) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (hist_mono (dom_prof W₄ ln) n _ (q3 k)) h4
  -- receivers 1 and 2
  have R2 := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    Finset.sum_le_sum (s := Finset.univ) fun l _ => hd M (q k l) (hq k l)
  have mm : ∑ k, ∑ l, ∑ s, ∑ x, (∑ m, q k l m) s x = ∑ s, ∑ x, (∑ k, ∑ l, ∑ m, q k l m) s x := by
    have e1 (g : L → (Fin n → X) → X → ℝ) : ∑ l, ∑ s, ∑ x, g l s x = ∑ s, ∑ x, (∑ l, g l) s x := by
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have e2 (g : K → (Fin n → X) → X → ℝ) : ∑ l, ∑ s, ∑ x, g l s x = ∑ s, ∑ x, (∑ l, g l) s x := by
      simp only [Finset.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp only [e1, e2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at R2 B C R4' ⊢
  rw [mm] at R2
  have u4 : ∑ k, Hist (prof W₄) W₃ n (∑ l, ∑ m, q k l m) =
      ∑ k, ∑ y, prof W₄ (cond W₃ n (∑ l, ∑ m, q k l m) y) := rfl
  have u3 : ∑ k, Hist (prof W₃) W₃ n (∑ l, ∑ m, q k l m) =
      ∑ k, ∑ y, prof W₃ (cond W₃ n (∑ l, ∑ m, q k l m) y) := rfl
  have u3' : ∑ k, ∑ l, Hist (prof W₃) W₃ n (∑ m, q k l m) =
      ∑ k, ∑ y : Fin n → Y₃, ∑ l, prof W₃ (cond W₃ n (∑ m, q k l m) y) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have u2 : ∑ k, ∑ l, Hist (prof W₂) W₃ n (∑ m, q k l m) =
      ∑ k, ∑ y : Fin n → Y₃, ∑ l, prof W₂ (cond W₃ n (∑ m, q k l m) y) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [u2] at R2
  rw [u4] at R4'
  rw [u3, u3']
  linarith

lemma prof_power_zero (A : DMC X Y) (q : (Fin 0 → X) → ℝ) : prof (A.power 0) q = 0 := by
  simp [prof, out, DMC.power, negPLogP, log2]

/-- Tensorization: a single-letter bound passes to blocks, with excess `c` per letter. -/
theorem tensor {h c : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h4 : 0 ≤ a₄)
    (ln : IsLessNoisy W₃ W₄) (hb : Bnd W₁ W₂ W₃ W₄ a₁ a₂ a₃ a₄ h)
    (hd : ∀ (n : ℕ) (M : Type) [Fintype M] (q : M → (Fin n → X) → X → ℝ), (∀ m s, 0 ≤ q m s) →
      a₂ * Hist (prof W₂) W₂ n (∑ m, q m) - ∑ m, a₂ * Hist (prof W₂) W₂ n (q m) +
        ∑ m, a₁ * Hist (prof W₁) W₁ n (q m) ≤
      a₂ * Hist (prof W₂) W₃ n (∑ m, q m) + Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q m) +
        c * ∑ s, ∑ x, (∑ m, q m) s x) (n : ℕ) :
    Bnd (W₁.power n) (W₂.power n) (W₃.power n) (W₄.power n) a₁ a₂ a₃ a₄ (n * (h + c)) := by
  induction n with
  | zero =>
    intro K L M _ _ _ t _
    simp [tv, prof_power_zero]
  | succ n ih =>
    intro K L M _ _ _ t ht
    have A := ih K L M (fun k l m => past (t k l m)) fun k l m s =>
      Finset.sum_nonneg fun a _ => ht k l m _
    have B := step h1 h2 h4 ln hb (hd n) (fun k l m => cur (t k l m)) fun k l m s a => ht k l m _
    have e : tv (fun v => a₁ * prof (W₁.power (n+1)) v) (fun v => a₂ * prof (W₂.power (n+1)) v)
        (fun v => a₃ * prof (W₃.power (n+1)) v) (fun v => a₄ * prof (W₄.power (n+1)) v) t =
        tv (fun v => a₁ * prof (W₁.power n) v) (fun v => a₂ * prof (W₂.power n) v)
          (fun v => a₃ * prof (W₃.power n) v) (fun v => a₄ * prof (W₄.power n) v)
          (fun k l m => past (t k l m)) +
        tv (fun v => a₁ * Hist (prof W₁) W₁ n v) (fun v => a₂ * Hist (prof W₂) W₂ n v)
          (fun v => a₃ * Hist (prof W₃) W₃ n v) (fun v => a₄ * Hist (prof W₄) W₄ n v)
          (fun k l m => cur (t k l m)) := by
      unfold tv
      simp only [prof_succ, past_sum, cur_sum, mul_add, Finset.sum_add_distrib]
      ring
    have m1 : mass (fun k l m => past (t k l m)) = mass t := by
      unfold mass
      simp only [← past_sum]
      rw [sum_snoc]
      rfl
    have m2 : ∑ s, ∑ x, (∑ k, ∑ l, ∑ m, cur (t k l m)) s x = mass t := by
      unfold mass
      simp only [← cur_sum]
      rw [sum_snoc]
      rfl
    rw [m1] at A
    rw [m2] at B
    rw [e]
    push_cast
    linarith

lemma hist_add (F G : (X → ℝ) → ℝ) (A : DMC X Y) (n : ℕ) (q : (Fin n → X) → X → ℝ) (a : ℝ) :
    Hist (fun v => a * F v + G v) A n q = a * Hist F A n q + Hist G A n q := by
  simp only [Hist, Finset.sum_add_distrib, Finset.mul_sum]

/-- The top-level comparison under the pre-optimized curvature condition. -/
lemma top_pre (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (ln : IsLessNoisy W₁ W₂)
    (dom : Dom (pre W₁ W₂ a₁ a₂) W₂ W₃) (n : ℕ) (M : Type) [Fintype M]
    (q : M → (Fin n → X) → X → ℝ) (hq : ∀ m s, 0 ≤ q m s) :
      a₂ * Hist (prof W₂) W₂ n (∑ m, q m) - ∑ m, a₂ * Hist (prof W₂) W₂ n (q m) +
        ∑ m, a₁ * Hist (prof W₁) W₁ n (q m) ≤
      a₂ * Hist (prof W₂) W₃ n (∑ m, q m) + Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q m) +
        0 * ∑ s, ∑ x, (∑ m, q m) s x := by
  have hs (s) : 0 ≤ (∑ m, q m) s := by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun m _ => hq m s
  have A := hist_mono dom n (∑ m, q m) hs
  unfold pre at A
  rw [hist_add, hist_add] at A
  have B : ∑ m, a₁ * Hist (prof W₁) W₁ n (q m) ≤ ∑ m, a₁ * Hist (prof W₁) W₂ n (q m) :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (hist_mono (dom_prof W₁ ln) n _ (hq m)) h1
  have C : ∑ m, a₁ * Hist (prof W₁) W₂ n (q m) - ∑ m, a₂ * Hist (prof W₂) W₂ n (q m) ≤
      Hist (env (diff W₁ W₂ a₁ a₂)) W₂ n (∑ m, q m) := by
    rw [← Finset.sum_sub_distrib]
    unfold Hist
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [cond_sum]
    exact sum_le_env (diff_nice h1 h2) (fun m => cond W₂ n (q m) y)
      fun m => cond_nonneg W₂ (hq m) y
  linarith

/-- The top-level comparison with an additive excess and no curvature condition. -/
lemma top_excess {c : ℝ} (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (ln : IsLessNoisy W₁ W₂)
    (ln' : IsLessNoisy W₂ W₃) (hc : ∀ v, 0 ≤ v → diff W₁ W₂ a₁ a₂ v ≤ c * ∑ x, v x)
    (n : ℕ) (M : Type) [Fintype M]
    (q : M → (Fin n → X) → X → ℝ) (hq : ∀ m s, 0 ≤ q m s) :
      a₂ * Hist (prof W₂) W₂ n (∑ m, q m) - ∑ m, a₂ * Hist (prof W₂) W₂ n (q m) +
        ∑ m, a₁ * Hist (prof W₁) W₁ n (q m) ≤
      a₂ * Hist (prof W₂) W₃ n (∑ m, q m) + Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q m) +
        c * ∑ s, ∑ x, (∑ m, q m) s x := by
  have hs (s) : 0 ≤ (∑ m, q m) s := by
    rw [Finset.sum_apply]; exact Finset.sum_nonneg fun m _ => hq m s
  have A := mul_le_mul_of_nonneg_left (hist_mono (dom_prof W₂ ln') n (∑ m, q m) hs) h2
  have B : ∑ m, a₁ * Hist (prof W₁) W₁ n (q m) ≤ ∑ m, a₁ * Hist (prof W₁) W₂ n (q m) :=
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (hist_mono (dom_prof W₁ ln) n _ (hq m)) h1
  have E : 0 ≤ Hist (env (diff W₁ W₂ a₁ a₂)) W₃ n (∑ m, q m) :=
    Finset.sum_nonneg fun y _ => env_diff_nonneg h1 h2 (cond_nonneg W₃ hs y)
  have C : ∑ m, a₁ * Hist (prof W₁) W₂ n (q m) - ∑ m, a₂ * Hist (prof W₂) W₂ n (q m) ≤
      c * ∑ s, ∑ x, (∑ m, q m) s x := by
    rw [← Finset.sum_sub_distrib]
    unfold Hist
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ y, c * ∑ x, cond W₂ n (∑ m, q m) y x := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [cond_sum]
          exact (sum_le_env (diff_nice h1 h2) (fun m => cond W₂ n (q m) y)
            fun m => cond_nonneg W₂ (hq m) y).trans
              (env_bdd hc (Finset.sum_nonneg fun m _ => cond_nonneg W₂ (hq m) y))
      _ = _ := by
          rw [← Finset.mul_sum, ← mass_sum, cond_total, mass_sum]
          simp only [Finset.mul_sum]
  linarith

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
