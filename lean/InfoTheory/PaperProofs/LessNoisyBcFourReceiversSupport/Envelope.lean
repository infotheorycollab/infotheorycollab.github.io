import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Basic

/-! Upper concave envelopes of homogeneous functionals, and the curvature-reserve lemma. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Z T D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype D]

/-- Values of all finite splits. -/
def splits (f : (X → ℝ) → ℝ) (v : X → ℝ) : Set ℝ :=
  {r | ∃ (k : ℕ) (u : Fin k → X → ℝ), (∀ i, 0 ≤ u i) ∧ ∑ i, u i = v ∧ r = ∑ i, f (u i)}

/-- Upper concave envelope of a homogeneous functional. -/
def env (f : (X → ℝ) → ℝ) (v : X → ℝ) : ℝ := sSup (splits f v)

/-- A homogeneous functional bounded above by a multiple of the mass. -/
structure Nice (f : (X → ℝ) → ℝ) : Prop where
  hom : Hom f
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ v, 0 ≤ v → f v ≤ C * ∑ x, v x

lemma mass_sum (u : D → X → ℝ) : ∑ x, (∑ d, u d) x = ∑ d, ∑ x, u d x := by
  simp only [Finset.sum_apply]; exact Finset.sum_comm

lemma splits_bdd {f : (X → ℝ) → ℝ} {C : ℝ} (h : ∀ v, 0 ≤ v → f v ≤ C * ∑ x, v x) (v : X → ℝ) :
    ∀ r ∈ splits f v, r ≤ C * ∑ x, v x := by
  rintro r ⟨k, u, hu, rfl, rfl⟩
  rw [mass_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _ (hu i)

lemma mem_splits (f : (X → ℝ) → ℝ) (u : D → X → ℝ) (hu : ∀ d, 0 ≤ u d) :
    ∑ d, f (u d) ∈ splits f (∑ d, u d) :=
  ⟨Fintype.card D, fun i => u ((Fintype.equivFin D).symm i), fun i => hu _,
    (Fintype.equivFin D).symm.sum_comp u, ((Fintype.equivFin D).symm.sum_comp fun d => f (u d)).symm⟩

lemma self_mem (f : (X → ℝ) → ℝ) {v : X → ℝ} (hv : 0 ≤ v) : f v ∈ splits f v := by
  simpa using mem_splits f (fun _ : Unit => v) fun _ => hv

variable {f : (X → ℝ) → ℝ}

lemma sum_le_env (hf : Nice f) (u : D → X → ℝ) (hu : ∀ d, 0 ≤ u d) :
    ∑ d, f (u d) ≤ env f (∑ d, u d) :=
  have ⟨_, _, h⟩ := hf.bdd
  le_csSup ⟨_, splits_bdd h _⟩ (mem_splits f u hu)

lemma le_env (hf : Nice f) {v : X → ℝ} (hv : 0 ≤ v) : f v ≤ env f v :=
  have ⟨_, _, h⟩ := hf.bdd
  le_csSup ⟨_, splits_bdd h _⟩ (self_mem f hv)

lemma env_le {G : (X → ℝ) → ℝ} (hG : Sup G) (h : ∀ v, 0 ≤ v → f v ≤ G v) {v : X → ℝ}
    (hv : 0 ≤ v) : env f v ≤ G v := by
  apply csSup_le ⟨_, self_mem f hv⟩
  rintro r ⟨k, u, hu, rfl, rfl⟩
  have := hG (Fin k) u hu
  unfold gap at this
  linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ => h (u i) (hu i)]

lemma near_split {v : X → ℝ} (hv : 0 ≤ v) {ε : ℝ} (he : 0 < ε) :
    ∃ (k : ℕ) (u : Fin k → X → ℝ), (∀ i, 0 ≤ u i) ∧ ∑ i, u i = v ∧
      env f v - ε < ∑ i, f (u i) := by
  obtain ⟨_, ⟨k, u, hu, hs, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup ⟨_, self_mem f hv⟩ (sub_lt_self (env f v) he)
  exact ⟨k, u, hu, hs, h⟩

lemma env_sup (hf : Nice f) : Sup (env f) := by
  intro D _ u hu
  unfold gap
  rw [sub_nonneg]
  apply le_of_forall_pos_le_add
  intro ε he
  let n : ℝ := Fintype.card D + 1
  have hn : 0 < n := by positivity
  choose k w hw hs hl using fun d => near_split (f := f) (hu d) (div_pos he hn)
  have a := sum_le_env hf (fun p : Σ d, Fin (k d) => w p.1 p.2) fun p => hw _ _
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at a
  simp only [hs] at a
  have b := Finset.sum_le_sum (s := Finset.univ) fun d _ => (hl d).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b
  have c : (Fintype.card D : ℝ) * (ε / n) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hn]
    nlinarith
  linarith

lemma env_hom (hf : Nice f) : Hom (env f) := by
  have le {c : ℝ} {v : X → ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v) : c * env f v ≤ env f (c • v) := by
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨k, u, hu, hs, hl⟩ := near_split (f := f) hv (div_pos he (by positivity : 0 < c + 1))
    have a := sum_le_env hf (fun i => c • u i) fun i => smul_nonneg hc (hu i)
    rw [← Finset.smul_sum, hs] at a
    simp only [hf.hom _ _ hc (hu _), ← Finset.mul_sum] at a
    have b := mul_le_mul_of_nonneg_left hl.le hc
    have d : c * (ε / (c + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  intro c v hc hv
  rcases hc.eq_or_lt with rfl | h
  · have a := le le_rfl hv
    obtain ⟨C, _, hC⟩ := hf.bdd
    have b : env f 0 ≤ 0 := csSup_le ⟨_, self_mem f le_rfl⟩ fun r hr => by
      simpa using splits_bdd hC 0 r hr
    simp only [zero_smul, zero_mul] at a ⊢
    linarith
  · refine le_antisymm ?_ (le hc hv)
    have a := le (inv_nonneg.mpr hc) (smul_nonneg hc hv)
    rw [smul_smul, inv_mul_cancel₀ h.ne', one_smul] at a
    calc env f (c • v) = c * (c⁻¹ * env f (c • v)) := by
          rw [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left a hc

lemma env_bdd {C : ℝ} (h : ∀ v, 0 ≤ v → f v ≤ C * ∑ x, v x) {v : X → ℝ} (hv : 0 ≤ v) :
    env f v ≤ C * ∑ x, v x :=
  csSup_le ⟨_, self_mem f hv⟩ (splits_bdd h v)

lemma env_nice (hf : Nice f) : Nice (env f) :=
  ⟨env_hom hf, have ⟨C, h0, h⟩ := hf.bdd; ⟨C, h0, fun _ hv => env_bdd h hv⟩⟩

lemma env_gap_nonneg (hf : Nice f) {u : D → X → ℝ} (hu : ∀ d, 0 ≤ u d) : 0 ≤ gap (env f) u :=
  env_sup hf D u hu

/-- For a joint law given by an input vector and a channel, `mi` is the profile. -/
lemma mi_channel (K : DMC X D) {w : X → ℝ} (hw : 0 ≤ w) :
    mi (fun d x => w x * K.trans x d) = prof K w := by
  rw [mi_comm]
  have e (x : X) : ∑ d, negPLogP (w x * K.trans x d) =
      w x * ∑ d, negPLogP (K.trans x d) + negPLogP (w x) := by
    rw [sum_ph_mul (hw x) (K.nonneg x), K.sum_one, one_mul]
  unfold mi prof out
  simp only [e, ← Finset.mul_sum, K.sum_one, mul_one, Finset.sum_add_distrib]
  ring

/-- **Curvature reserve.** If `c·H - f` is concave (in gap form), then so is `c·H - env f`:
passing to the upper concave envelope never costs more entropy curvature than `f` itself. -/
theorem env_reserve (hf : Nice f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (D : Type) [Fintype D] (u : D → X → ℝ), (∀ d, 0 ≤ u d) → gap f u ≤ c * gap ent u)
    (u : D → X → ℝ) (hu : ∀ d, 0 ≤ u d) : gap (env f) u ≤ c * gap ent u := by
  classical
  rcases isEmpty_or_nonempty D with hD | ⟨⟨d₀⟩⟩
  · have : gap (env f) u = 0 := by simp [gap, (env_hom hf).zero]
    have : gap ent u = 0 := by simp [gap, (ent_hom (X := X)).zero]
    simp [*]
  let v : X → ℝ := ∑ d, u d
  have hv : 0 ≤ v := Finset.sum_nonneg fun d _ => hu d
  have vx (x : X) : v x = ∑ d, u d x := by simp [v, Finset.sum_apply]
  let K : DMC X D :=
    { trans := fun x d => if v x = 0 then (if d = d₀ then 1 else 0) else u d x / v x
      nonneg := fun x d => by
        split_ifs
        · exact zero_le_one
        · exact le_rfl
        · exact div_nonneg (hu d x) (hv x)
      sum_one := fun x => by
        by_cases e : v x = 0
        · simp [e]
        · simp only [e, if_false]
          rw [← Finset.sum_div, ← vx, div_self e] }
  have hK (x : X) (d : D) : v x * K.trans x d = u d x := by
    by_cases e : v x = 0
    · have : u d x = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hu d x).mp
        ((vx x).symm.trans e) d (Finset.mem_univ d)
      rw [e, zero_mul, this]
    · simp only [K, e, if_false]
      exact mul_div_cancel₀ _ e
  unfold gap
  rw [sub_le_iff_le_add]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n, w, hw, hs, hl⟩ := near_split (f := f) hv he
  let r : Fin n → D → X → ℝ := fun i d x => w i x * K.trans x d
  have hr (i : Fin n) (d : D) : 0 ≤ r i d := fun x => mul_nonneg (hw i x) (K.nonneg x d)
  have r1 (i : Fin n) : ∑ d, r i d = w i := by
    funext x
    simp only [r, Finset.sum_apply, ← Finset.mul_sum, K.sum_one, mul_one]
  have r2 (d : D) : ∑ i, r i d = u d := by
    funext x
    simp only [r, Finset.sum_apply, ← Finset.sum_mul]
    rw [← hK x d, ← hs, Finset.sum_apply]
  have a := Finset.sum_le_sum (s := Finset.univ) fun d _ =>
    sum_le_env hf (fun i => r i d) fun i => hr i d
  simp only [r2] at a
  rw [Finset.sum_comm] at a
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => h D (r i) (hr i)
  rw [← Finset.mul_sum] at b
  have g : ∑ i, gap ent (r i) ≤ gap ent u := by
    have e (i : Fin n) : gap ent (r i) = prof K (w i) := by rw [gap_ent]; exact mi_channel K (hw i)
    have e' : gap ent u = prof K v := by
      rw [gap_ent, ← mi_channel K hv]
      simp only [hK]
    simp only [e, e']
    have := prof_sup K (Fin n) w hw
    unfold gap at this
    rw [hs] at this
    linarith
  have g' := mul_le_mul_of_nonneg_left g hc
  simp only [gap, r1, Finset.sum_sub_distrib] at b
  unfold gap at g'
  simp only [r1, Finset.sum_sub_distrib] at g'
  change env f v ≤ _
  linarith

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
