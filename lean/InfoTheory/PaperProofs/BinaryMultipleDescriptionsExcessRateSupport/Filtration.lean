import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.CellTest
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.CitedInputs

/-!
# Lemma 4: the multiscale filtration

A depth-`L` filtration of a law `P` of `(A,B)` on `S = α × β` is a law `Q` on `S × 𝒲` with
`𝒲 = Fin L → Fin (|S|+1)`; the variable `W_j` is the first `j` coordinates of `w`
(`lev j w`).  `mass Q j v`, `wt Q j v` and `cl Q j v` are the (unnormalized) law of `(A,B)` on
`{W_j = v}`, its weight, and the conditional law; `avg Q j G = Σ_v P(W_j = v) G(P_{AB | W_j = v})`.
So `avg Q j MI = I(A;B | W_j)` and `avg Q j Hn = H(A,B | W_j)` (nats).

`IsFilt L η P Q` records the three properties the paper derives from the choice of the `U_j` as
minimizers of (Jfun):
* `budget`: `I(A;B|W_j) + η_j I(AB;W_j|W_{j-1}) ≤ I(A;B|W_{j-1})` (comparison with constant `U`);
* `extremal`: every cell of `W_j` is `η_j`-extremal (comparison with refinements `(U_j, V)`).

`filt_exists` (Lemma 4(a)) constructs such a filtration from the cited envelope-attainment input,
by recursion on the depth; `filt_telescope` is Lemma 4(b) and `filt_cell` is Lemma 4(c).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

section Levels

variable {S : Type} [Fintype S] {L N : ℕ}

/-- `W_j`: keep the first `j` coordinates. -/
def lev (j : ℕ) (w : Fin L → Fin (N + 1)) : Fin L → Fin (N + 1) :=
  fun i => if (i : ℕ) < j then w i else 0

lemma lev_zero (w : Fin L → Fin (N + 1)) : lev 0 w = 0 := by
  funext i; simp [lev]

lemma lev_lev (j k : ℕ) (w : Fin L → Fin (N + 1)) : lev j (lev k w) = lev (min j k) w := by
  funext i; simp only [lev, lt_min_iff]; split_ifs <;> simp_all

lemma lev_cons (j : ℕ) (u : Fin (N + 1)) (w : Fin L → Fin (N + 1)) :
    lev (j + 1) (Fin.cons u w : Fin (L + 1) → Fin (N + 1)) = Fin.cons u (lev j w) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [lev]
  · simp [lev, Fin.cons_succ]

lemma cons_eq_iff (u : Fin (N + 1)) (w : Fin L → Fin (N + 1)) (v : Fin (L + 1) → Fin (N + 1)) :
    (Fin.cons u w : Fin (L + 1) → Fin (N + 1)) = v ↔ u = v 0 ∧ w = Fin.tail v := by
  constructor
  · rintro rfl; simp
  · rintro ⟨rfl, rfl⟩; exact Fin.cons_self_tail v

lemma sum_cons (F : (Fin (L + 1) → Fin (N + 1)) → ℝ) :
    ∑ w, F w = ∑ u, ∑ w' : Fin L → Fin (N + 1), F (Fin.cons u w') := by
  rw [← (Fin.consEquiv fun _ => Fin (N + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- Unnormalized law of `(A,B)` on the cell `{W_j = v}`. -/
noncomputable def mass (Q : S × (Fin L → Fin (N + 1)) → ℝ) (j : ℕ) (v : Fin L → Fin (N + 1))
    (s : S) : ℝ :=
  ∑ w, if lev j w = v then Q (s, w) else 0

/-- `P(W_j = v)`. -/
noncomputable def wt (Q : S × (Fin L → Fin (N + 1)) → ℝ) (j : ℕ) (v : Fin L → Fin (N + 1)) : ℝ :=
  ∑ s, mass Q j v s

/-- `P_{AB | W_j = v}`. -/
noncomputable def cl (Q : S × (Fin L → Fin (N + 1)) → ℝ) (j : ℕ) (v : Fin L → Fin (N + 1))
    (s : S) : ℝ :=
  mass Q j v s / wt Q j v

/-- `Σ_v P(W_j = v) G(P_{AB|W_j=v})`. -/
noncomputable def avg (Q : S × (Fin L → Fin (N + 1)) → ℝ) (j : ℕ) (G : (S → ℝ) → ℝ) : ℝ :=
  ∑ v, wt Q j v * G (cl Q j v)

variable (Q : S × (Fin L → Fin (N + 1)) → ℝ)

lemma mass_nonneg (hQ : ∀ x, 0 ≤ Q x) (j v s) : 0 ≤ mass Q j v s :=
  Finset.sum_nonneg fun w _ => by split_ifs <;> simp [hQ]

lemma wt_nonneg (hQ : ∀ x, 0 ≤ Q x) (j v) : 0 ≤ wt Q j v :=
  Finset.sum_nonneg fun s _ => mass_nonneg Q hQ j v s

lemma cl_isLaw (hQ : ∀ x, 0 ≤ Q x) (j v) (h : 0 < wt Q j v) : IsLaw (cl Q j v) :=
  ⟨fun s => div_nonneg (mass_nonneg Q hQ j v s) h.le, by
    unfold cl; rw [← Finset.sum_div]; exact div_self h.ne'⟩

lemma mass_eq_zero_of_wt (hQ : ∀ x, 0 ≤ Q x) (j v) (h : wt Q j v = 0) (s) : mass Q j v s = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mass_nonneg Q hQ j v s).mp h s (Finset.mem_univ s)

lemma wt_mul_cl (hQ : ∀ x, 0 ≤ Q x) (j v s) : wt Q j v * cl Q j v s = mass Q j v s := by
  unfold cl
  by_cases h : wt Q j v = 0
  · rw [h, zero_mul, mass_eq_zero_of_wt Q hQ j v h]
  · field_simp

lemma mass_zero (P : S → ℝ) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (v s) :
    mass Q 0 v s = if v = 0 then P s else 0 := by
  unfold mass; simp_rw [lev_zero]
  by_cases h : v = 0
  · subst h; simp [hmarg]
  · have h' : (0 : Fin L → Fin (N + 1)) ≠ v := Ne.symm h
    simp [h, h']

lemma wt_zero (P : S → ℝ) (hP : IsLaw P) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (v) :
    wt Q 0 v = if v = 0 then 1 else 0 := by
  unfold wt; simp_rw [mass_zero Q P hmarg]
  split_ifs <;> simp [hP.2]

lemma avg_zero (P : S → ℝ) (hP : IsLaw P) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (G) :
    avg Q 0 G = G P := by
  unfold avg
  simp_rw [wt_zero Q P hP hmarg]
  rw [Finset.sum_eq_single 0]
  · simp only [if_true, one_mul]
    congr 1; funext s; unfold cl; rw [wt_zero Q P hP hmarg, mass_zero Q P hmarg]; simp
  · intro v _ hv; simp [hv]
  · simp

end Levels


section Prepend

variable {S : Type} [Fintype S] {L N : ℕ}

/-- Prepend one level: `Q(s, (u, w')) = λ_u Q_u(s, w')`. -/
noncomputable def Qp (lam : Fin (N + 1) → ℝ) (Qu : Fin (N + 1) → S × (Fin L → Fin (N + 1)) → ℝ) :
    S × (Fin (L + 1) → Fin (N + 1)) → ℝ :=
  fun x => lam (x.2 0) * Qu (x.2 0) (x.1, Fin.tail x.2)

variable (lam : Fin (N + 1) → ℝ) (Qu : Fin (N + 1) → S × (Fin L → Fin (N + 1)) → ℝ)

lemma mass_prepend (j : ℕ) (v : Fin (L + 1) → Fin (N + 1)) (s : S) :
    mass (Qp lam Qu) (j + 1) v s = lam (v 0) * mass (Qu (v 0)) j (Fin.tail v) s := by
  unfold mass
  rw [sum_cons]
  simp only [lev_cons, cons_eq_iff, Qp, Fin.cons_zero, Fin.tail_cons, ite_and]
  rw [Finset.sum_eq_single (v 0)]
  · simp only [if_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  · intro u _ hu; simp [hu]
  · simp

lemma wt_prepend (j : ℕ) (v : Fin (L + 1) → Fin (N + 1)) :
    wt (Qp lam Qu) (j + 1) v = lam (v 0) * wt (Qu (v 0)) j (Fin.tail v) := by
  unfold wt; simp_rw [mass_prepend]; rw [Finset.mul_sum]

lemma cl_prepend (j : ℕ) (v : Fin (L + 1) → Fin (N + 1)) (h : lam (v 0) ≠ 0) :
    cl (Qp lam Qu) (j + 1) v = cl (Qu (v 0)) j (Fin.tail v) := by
  funext s; unfold cl; rw [mass_prepend, wt_prepend, mul_div_mul_left _ _ h]

lemma avg_prepend (j : ℕ) (G : (S → ℝ) → ℝ) :
    avg (Qp lam Qu) (j + 1) G = ∑ u, lam u * avg (Qu u) j G := by
  unfold avg
  rw [sum_cons]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v' _ => ?_
  have h0 : (Fin.cons u v' : Fin (L + 1) → Fin (N + 1)) 0 = u := Fin.cons_zero _ _
  have ht : Fin.tail (Fin.cons u v' : Fin (L + 1) → Fin (N + 1)) = v' := Fin.tail_cons _ _
  rw [wt_prepend, h0, ht]
  by_cases hl : lam u = 0
  · simp [hl]
  · rw [cl_prepend lam Qu j _ (by rw [h0]; exact hl), h0, ht]; ring

end Prepend

section Construction

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Number of parts allowed in each decomposition. -/
abbrev NP (α β : Type) [Fintype α] [Fintype β] : ℕ := Fintype.card (α × β)

/-- The properties of the filtration produced by Lemma 4. -/
structure IsFilt (L : ℕ) (η : ℕ → ℝ) (P : α × β → ℝ)
    (Q : (α × β) × (Fin L → Fin (NP α β + 1)) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ Q x
  marg : ∀ s, ∑ w, Q (s, w) = P s
  budget : ∀ j < L, avg Q (j + 1) MI + η (j + 1) * (avg Q j Hn - avg Q (j + 1) Hn) ≤ avg Q j MI
  extremal : ∀ j < L, ∀ v, 0 < wt Q (j + 1) v → Extremal (η (j + 1)) (cl Q (j + 1) v)

lemma continuous_Hn {S : Type} [Fintype S] : Continuous (fun R : S → ℝ => Hn R) :=
  continuous_finsetSum _ fun s _ => Real.continuous_negMulLog.comp (continuous_apply s)

lemma continuous_phiF (η : ℝ) : Continuous (phiF (α := α) (β := β) η) := by
  have hA : Continuous (fun R : α × β → ℝ => mA R) :=
    continuous_pi fun a => continuous_finsetSum _ fun b _ => continuous_apply _
  have hB : Continuous (fun R : α × β → ℝ => mB R) :=
    continuous_pi fun b => continuous_finsetSum _ fun a _ => continuous_apply _
  unfold phiF MI
  exact (((continuous_Hn.comp hA).add (continuous_Hn.comp hB)).sub continuous_Hn).sub
    (continuous_const.mul continuous_Hn)

/-- A part of an optimal decomposition with positive weight is extremal. -/
lemma extremal_of_opt (η : ℝ) (P : α × β → ℝ) (lam : Fin (NP α β + 1) → ℝ)
    (R : Fin (NP α β + 1) → α × β → ℝ) (hlam : ∀ u, 0 ≤ lam u) (hlam1 : ∑ u, lam u = 1)
    (hR : ∀ u, IsLaw (R u)) (hdec : ∀ s, P s = ∑ u, lam u * R u s)
    (hopt : ∀ (ι : Type) [Fintype ι] (μ : ι → ℝ) (R' : ι → α × β → ℝ), (∀ t, 0 ≤ μ t) →
      ∑ t, μ t = 1 → (∀ t, IsLaw (R' t)) → (∀ s, P s = ∑ t, μ t * R' t s) →
      ∑ u, lam u * phiF η (R u) ≤ ∑ t, μ t * phiF η (R' t))
    (u : Fin (NP α β + 1)) (hu : 0 < lam u) : Extremal η (R u) := by
  intro ι _ μ R' hμ hμ1 hR' hdec'
  let μ' : Fin (NP α β + 1) ⊕ ι → ℝ := fun x => match x with
    | Sum.inl u' => if u' = u then 0 else lam u'
    | Sum.inr t => lam u * μ t
  let R'' : Fin (NP α β + 1) ⊕ ι → α × β → ℝ := fun x => match x with
    | Sum.inl u' => R u'
    | Sum.inr t => R' t
  have hite : ∀ f : Fin (NP α β + 1) → ℝ,
      ∑ u', (if u' = u then 0 else lam u') * f u' = ∑ u', lam u' * f u' - lam u * f u := by
    intro f
    have : ∀ u', (if u' = u then 0 else lam u') * f u'
        = lam u' * f u' - if u' = u then lam u * f u else 0 := by
      intro u'; split_ifs with h
      · subst h; ring
      · ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h := hopt (Fin (NP α β + 1) ⊕ ι) μ' R''
    (fun x => by cases x <;> simp only [μ'] <;> [split_ifs <;> simp [hlam _]; exact mul_nonneg (hlam u) (hμ _)])
    (by
      rw [Fintype.sum_sum_type]; simp only [μ']
      have := hite (fun _ => 1); simp only [mul_one] at this
      rw [this, ← Finset.mul_sum, hμ1, hlam1]; ring)
    (fun x => by cases x <;> simp [R'', hR, hR'])
    (fun s => by
      rw [Fintype.sum_sum_type]; simp only [μ', R'']
      rw [hite (fun u' => R u' s), hdec s, hdec' s, Finset.mul_sum]
      have : ∀ t, lam u * (μ t * R' t s) = lam u * μ t * R' t s := fun t => by ring
      simp_rw [this]; ring)
  rw [Fintype.sum_sum_type] at h
  simp only [μ', R''] at h
  rw [hite (fun u' => phiF η (R u'))] at h
  have h2 : lam u * phiF η (R u) ≤ lam u * ∑ t, μ t * phiF η (R' t) := by
    rw [Finset.mul_sum]
    have : ∀ t, lam u * (μ t * phiF η (R' t)) = lam u * μ t * phiF η (R' t) := fun t => by ring
    simp_rw [this]; linarith
  exact le_of_mul_le_mul_left h2 hu

/-- **Lemma 4(a): existence of the filtration** (from the cited envelope-attainment input). -/
theorem filt_exists (hC : LowerEnvelopeAttained) (L : ℕ) :
    ∀ (η : ℕ → ℝ) (P : α × β → ℝ), IsLaw P → ∃ Q, IsFilt L η P Q := by
  induction L with
  | zero =>
    intro η P hP
    refine ⟨fun x => P x.1, fun x => hP.1 _, fun s => by simp, fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega)⟩
  | succ L ih =>
    intro η P hP
    obtain ⟨lam, R, hlam, hlam1, hR, hdec, hopt⟩ :=
      hC (α × β) (phiF (η 1)) (continuous_phiF _) P hP
    choose Qu hQu using fun u => ih (fun j => η (j + 1)) (R u) (hR u)
    have hpos : ∀ v, 0 < wt (Qp lam Qu) (0 + 1) v → 0 < lam (v 0) ∧
        0 < wt (Qu (v 0)) 0 (Fin.tail v) := by
      intro v hv
      rw [wt_prepend] at hv
      have h1 := hlam (v 0)
      have h2 := wt_nonneg (Qu (v 0)) (hQu (v 0)).nonneg 0 (Fin.tail v)
      constructor
      · rcases eq_or_lt_of_le h1 with h | h
        · rw [← h] at hv; simp at hv
        · exact h
      · rcases eq_or_lt_of_le h2 with h | h
        · rw [← h] at hv; simp at hv
        · exact h
    refine ⟨Qp lam Qu, fun x => mul_nonneg (hlam _) ((hQu _).nonneg _), ?_, ?_, ?_⟩
    · intro s
      rw [sum_cons]
      simp only [Qp, Fin.cons_zero, Fin.tail_cons]
      simp_rw [← Finset.mul_sum, (hQu _).marg]
      exact (hdec s).symm
    · intro j hj
      cases j with
      | zero =>
        rw [avg_prepend, avg_prepend]
        have hz : ∀ u G, avg (Qu u) 0 G = G (R u) := fun u G =>
          avg_zero (Qu u) (R u) (hR u) (hQu u).marg G
        simp_rw [hz]
        have h0 : ∀ G, avg (Qp lam Qu) 0 G = G P := by
          intro G
          apply avg_zero _ P hP
          intro s
          rw [sum_cons]
          simp only [Qp, Fin.cons_zero, Fin.tail_cons]
          simp_rw [← Finset.mul_sum, (hQu _).marg]
          exact (hdec s).symm
        rw [h0, h0]
        have := hopt Unit (fun _ => 1) (fun _ => P) (fun _ => zero_le_one) (by simp)
          (fun _ => hP) (fun s => by simp)
        simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at this
        unfold phiF at this
        simp only [mul_sub, Finset.sum_sub_distrib] at this
        have e : ∑ u, lam u * (η 1 * Hn (R u)) = η 1 * ∑ u, lam u * Hn (R u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        rw [e] at this
        show _ + η 1 * _ ≤ _
        linarith
      | succ k =>
        rw [avg_prepend, avg_prepend, avg_prepend, avg_prepend]
        have hk : k < L := by omega
        have : ∀ u, lam u * avg (Qu u) (k + 1) MI
            + η (k + 1 + 1) * (lam u * avg (Qu u) k Hn - lam u * avg (Qu u) (k + 1) Hn)
            ≤ lam u * avg (Qu u) k MI := by
          intro u
          have := mul_le_mul_of_nonneg_left ((hQu u).budget k hk) (hlam u)
          nlinarith
        have hs := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => this u
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
        linarith
    · intro j hj v hv
      cases j with
      | zero =>
        obtain ⟨hl, hw⟩ := hpos v hv
        rw [cl_prepend lam Qu 0 v hl.ne']
        have ht : Fin.tail v = 0 := by
          by_contra h
          rw [wt_zero (Qu (v 0)) (R (v 0)) (hR _) (hQu _).marg, if_neg h] at hw
          exact lt_irrefl _ hw
        have : cl (Qu (v 0)) 0 (Fin.tail v) = R (v 0) := by
          funext s; unfold cl
          rw [wt_zero (Qu (v 0)) (R (v 0)) (hR _) (hQu _).marg,
            mass_zero (Qu (v 0)) (R (v 0)) (hQu _).marg, ht]; simp
        rw [this]
        exact extremal_of_opt (η 1) P lam R hlam hlam1 hR hdec hopt (v 0) hl
      | succ k =>
        have hk : k < L := by omega
        rw [wt_prepend] at hv
        have hl : lam (v 0) ≠ 0 := by intro h; rw [h, zero_mul] at hv; exact lt_irrefl _ hv
        have hw : 0 < wt (Qu (v 0)) (k + 1) (Fin.tail v) := by
          rcases eq_or_lt_of_le (wt_nonneg _ (hQu (v 0)).nonneg (k + 1) (Fin.tail v)) with h | h
          · rw [← h, mul_zero] at hv; exact absurd hv (lt_irrefl _)
          · exact h
        rw [cl_prepend lam Qu (k + 1) v hl]
        exact (hQu (v 0)).extremal k hk _ hw

/-- **Lemma 4(b): telescoping budget.** `Σ_j η_j I(AB; W_j | W_{j-1}) ≤ I(A;B)` (nats). -/
theorem filt_telescope (L : ℕ) (η : ℕ → ℝ) (P : α × β → ℝ) (hP : IsLaw P)
    (Q : (α × β) × (Fin L → Fin (NP α β + 1)) → ℝ) (hF : IsFilt L η P Q) :
    ∑ j ∈ Finset.range L, η (j + 1) * (avg Q j Hn - avg Q (j + 1) Hn) ≤ MI P := by
  have hstep : ∀ m ≤ L, ∑ j ∈ Finset.range m, η (j + 1) * (avg Q j Hn - avg Q (j + 1) Hn)
      ≤ avg Q 0 MI - avg Q m MI := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      rw [Finset.sum_range_succ]
      have := hF.budget m (by omega)
      have := ihm (by omega)
      linarith
  have h := hstep L le_rfl
  rw [avg_zero Q P hP hF.marg] at h
  have hnn : 0 ≤ avg Q L MI := by
    unfold avg
    refine Finset.sum_nonneg fun v _ => ?_
    rcases eq_or_lt_of_le (wt_nonneg Q hF.nonneg L v) with h0 | h0
    · rw [← h0, zero_mul]
    · exact mul_nonneg h0.le (MI_nonneg _ (cl_isLaw Q hF.nonneg L v h0))
  linarith

/-- **Lemma 4(c) for the filtration.** Every cell of `W_j` (`j ≥ 1`) of positive weight induces,
on each coordinate pair, a law satisfying the cell inequality with `η_j`. -/
theorem filt_cell (L : ℕ) (η : ℕ → ℝ) (hη : ∀ j, 0 ≤ η j) (P : α × β → ℝ)
    (Q : (α × β) × (Fin L → Fin (NP α β + 1)) → ℝ) (hF : IsFilt L η P Q) (j : ℕ) (hj : j < L)
    (v : Fin L → Fin (NP α β + 1)) (hv : 0 < wt Q (j + 1) v) (cA : α → Bool) (cB : β → Bool) :
    CellIneq (η (j + 1)) (push (fun x => (cA x.1, cB x.2)) (cl Q (j + 1) v)) :=
  cell_of_extremal _ (hη _) _ (cl_isLaw Q hF.nonneg _ v hv) (hF.extremal j hj v hv) cA cB

end Construction

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
