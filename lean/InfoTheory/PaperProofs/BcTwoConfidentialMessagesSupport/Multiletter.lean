import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Operational
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Product
import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.CitedInputs

/-!
The block form of the capacity region. The converse is proved. Achievability is the published
inner bound of Liu et al. (Theorem 4) applied to block channels; it enters as the named hypothesis
`LMSYInnerBound`.
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge Filter Topology

variable {X Y Z Y₁ Y₂ T S₁ S₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁] [Fintype Y₂]
  [Fintype T] [Fintype S₁] [Fintype S₂]

/-- Normalized inner regions of all block channels. -/
def MultiInner (A : DMC X Y) (B : DMC X Z) : Set (ℝ × ℝ) :=
  {R | ∃ n : ℕ, 0 < n ∧ ((n : ℝ) * R.1, (n : ℝ) * R.2) ∈ InnerH (A.power n) (B.power n)}

/-! ### Converse -/

/-- Rate loss of a code with error level `ε` when the output alphabets have log-sizes at most `L`. -/
def loss (L ε : ℝ) : ℝ := ε + 2 * (binaryEntropy ε + 2 * ε * (L + 1))

lemma loss_tendsto (L : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ loss L ε < δ := by
  have hc : ContinuousOn (loss L) (Set.Icc 0 1) := by
    unfold loss
    exact continuousOn_id.add (continuousOn_const.mul (binaryEntropy_continuousOn.add
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)))
  have h0 : loss L 0 = 0 := by simp [loss, binaryEntropy, negPLogP, log2]
  have ht := hc 0 (by simp)
  rw [ContinuousWithinAt, h0] at ht
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp (ht (Iio_mem_nhds hδ))
  have hr' : (0 : ℝ) < r := hr
  obtain ⟨e, he0, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e < r ∧ e ≤ 1 / 2 := by
    refine ⟨min (r / 2) (1 / 2), lt_min (by linarith) (by norm_num), ?_, min_le_right _ _⟩
    have := min_le_left (r / 2) (1 / 2 : ℝ)
    linarith
  refine ⟨e, he0, he2, ?_⟩
  have hm : e ∈ Metric.ball (0 : ℝ) r ∩ Set.Icc 0 1 := by
    refine Set.mem_inter ?_ (Set.mem_Icc.mpr ⟨he0.le, by linarith⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he0]; exact he1
  exact h hm

lemma log2_card_pow (S : Type) [Fintype S] (n : ℕ) :
    log2 (Fintype.card (Fin n → S)) = n * log2 (Fintype.card S) := by
  unfold log2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

lemma nonempty_out [Nonempty X] (A : DMC X Y) : Nonempty Y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_contra h
  rw [not_nonempty_iff] at h
  simpa using A.sum_one x

/-- **Converse.** An achievable pair, reduced by any `δ > 0`, is a normalized block inner point. -/
theorem converse_block [Nonempty X] {W : BroadcastChannel X Y₁ Y₂} {R : ℝ × ℝ}
    (h : Achievable W R) {δ : ℝ} (hδ : 0 < δ) :
    (max 0 (R.1 - δ), max 0 (R.2 - δ)) ∈ MultiInner (marg1 W) (marg2 W) := by
  obtain ⟨_, _, h⟩ := h
  haveI := nonempty_out (marg1 W)
  haveI := nonempty_out (marg2 W)
  set L := max (log2 (Fintype.card Y₁)) (log2 (Fintype.card Y₂))
  obtain ⟨ε, e0, e1, e2⟩ := loss_tendsto L hδ
  obtain ⟨n, hn, M₁, M₂, h₁, h₂, c, _, _, p1, p2, q1, q2⟩ := h ε e0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have f1 := fano_uniform (codeLaw (blockBC W n) h₁ h₂ c) (fun t => t.1.1) (fun t => t.2.1) h₁
    (Hf_msg1 _ h₁ h₂ c) c.dec₁ p1 e1
  have f2 := fano_uniform (codeLaw (blockBC W n) h₁ h₂ c) (fun t => t.1.2) (fun t => t.2.2) h₂
    (Hf_msg2 _ h₁ h₂ c) c.dec₂ p2 e1
  rw [log2_card_pow] at f1 f2
  have b0 : 0 ≤ binaryEntropy ε := InfoTheory.Known.binaryEntropy_nonneg e0.le (by linarith)
  have grow : ∀ l, l ≤ L → binaryEntropy ε + 2 * ε * (n * l + 1) ≤
      n * (binaryEntropy ε + 2 * ε * (L + 1)) := by
    intro l hl
    have a1 : binaryEntropy ε ≤ n * binaryEntropy ε := le_mul_of_one_le_left b0 hn1
    have a2 : n * l + 1 ≤ n * (L + 1) := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 2 * ε)
    nlinarith
  have g1 := f1.trans (grow _ (le_max_left _ _))
  have g2 := f2.trans (grow _ (le_max_right _ _))
  obtain ⟨r1, r2⟩ := rate_code (blockBC W n) h₁ h₂ c
  have hm : ∀ a b, 0 ≤ codeTab c a b := fun a b x => mul_nonneg (by positivity) (c.enc.nonneg _ _)
  obtain ⟨m', hm', t', k1, k2⟩ := exists_clip (marg1 (blockBC W n)) (marg2 (blockBC W n)) hm
  have hdel : n * loss L ε ≤ n * δ := mul_le_mul_of_nonneg_left e2.le (by linarith)
  unfold loss at hdel
  have tm : tmass (codeTab c) = 1 := by
    have := (codeAux h₁ h₂ c).sum_one
    simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton] at this
    exact this
  refine ⟨n, hn, ?_⟩
  rw [← marg1_blockBC, ← marg2_blockBC]
  refine ⟨by positivity, by positivity, Unit, Fin M₁, Fin M₂, inferInstance, inferInstance,
    inferInstance, fun _ => m', fun _ => hm', by simp [t', tm], ?_, ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    refine le_trans ?_ k1
    rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ n), mul_zero]
    exact max_le_max le_rfl (by linarith)
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    refine le_trans ?_ k2
    rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ n), mul_zero]
    exact max_le_max le_rfl (by linarith)

lemma mem_closure_of_clip {S : Set (ℝ × ℝ)} {R : ℝ × ℝ} (h1 : 0 ≤ R.1) (h2 : 0 ≤ R.2)
    (h : ∀ δ : ℝ, 0 < δ → (max 0 (R.1 - δ), max 0 (R.2 - δ)) ∈ S) : R ∈ closure S := by
  have hc : Continuous fun δ : ℝ => (max 0 (R.1 - δ), max 0 (R.2 - δ)) := by fun_prop
  have h0 : (max 0 (R.1 - 0), max 0 (R.2 - 0)) = R := by
    simp [max_eq_right h1, max_eq_right h2]
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [h0] at ht
  exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => h δ hδ)

theorem capacity_subset_multi [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    secrecyCapacity W ⊆ closure (MultiInner (marg1 W) (marg2 W)) :=
  closure_minimal (fun _ hR => mem_closure_of_clip hR.1 hR.2.1 fun _ hδ => converse_block hR hδ)
    isClosed_closure

/-! ### Relabelling codes -/

lemma goodCode_equiv {T' S₁' S₂' : Type} [Fintype T'] [Fintype S₁'] [Fintype S₂']
    {C : BroadcastChannel T S₁ S₂} {C' : BroadcastChannel T' S₁' S₂'} (e : T ≃ T') (f : S₁ ≃ S₁')
    (g : S₂ ≃ S₂') (h : ∀ x s, C'.trans (e x) (f s.1, g s.2) = C.trans x s) {ρ₁ ρ₂ ε η : ℝ}
    (hC : GoodCode C ρ₁ ρ₂ ε η) : GoodCode C' ρ₁ ρ₂ ε η := by
  classical
  obtain ⟨M₁, M₂, h₁, h₂, c, k1, k2, p1, p2, q1, q2⟩ := hC
  let c' : Code T' S₁' S₂' M₁ M₂ :=
    { enc := { trans := fun m x => c.enc.trans m (e.symm x)
               nonneg := fun m x => c.enc.nonneg _ _
               sum_one := fun m => by rw [e.symm.sum_comp (fun x => c.enc.trans m x)]
                                      exact c.enc.sum_one m }
      dec₁ := fun s => c.dec₁ (f.symm s)
      dec₂ := fun s => c.dec₂ (g.symm s) }
  have hl : codeLaw C' h₁ h₂ c' = (codeLaw C h₁ h₂ c).map (fun t => (t.1, (f t.2.1, g t.2.2))) := by
    refine ProbDist_ext fun ⟨m, s⟩ => ?_
    have hr : ((codeLaw C h₁ h₂ c).map (fun t => (t.1, (f t.2.1, g t.2.2)))).pmf (m, s) =
        (codeLaw C h₁ h₂ c).pmf (m, (f.symm s.1, g.symm s.2)) := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (m, (f.symm s.1, g.symm s.2))]
      · simp
      · rintro ⟨m', s'⟩ _ hne
        rw [if_neg]
        intro he
        apply hne
        simp only [Prod.ext_iff] at he ⊢
        refine ⟨he.1, ?_, ?_⟩
        · rw [← he.2.1]; simp
        · rw [← he.2.2]; simp
      · simp
    rw [hr]
    simp only [codeLaw, c']
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h x (f.symm s.1, g.symm s.2)]
    simp
  have err : ∀ {A B B' : Type} [Fintype A] [Fintype B] [Fintype B'] (J : ProbDist (A × B))
      (r : B ≃ B') (d : B → A), estErrorProb (J.map fun t => (t.1, r t.2)) (fun s => d (r.symm s)) =
      estErrorProb J d := by
    intro A B B' _ _ _ J r d
    unfold estErrorProb
    rw [← ((Equiv.refl A).prodCongr r).sum_comp]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
    have hv : (J.map fun t => (t.1, r t.2)).pmf (a, r b) = J.pmf (a, b) := by
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · rintro ⟨a', b'⟩ _ hne
        rw [if_neg]
        intro he
        apply hne
        simpa [Prod.ext_iff] using he
      · simp
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.symm_apply_apply,
      hv]
  refine ⟨M₁, M₂, h₁, h₂, c', k1, k2, ?_, ?_, ?_, ?_⟩
  · have := err ((codeLaw C h₁ h₂ c).map fun t => (t.1.1, t.2.1)) f c.dec₁
    rw [map_comp_eq] at this
    unfold errProb₁; rw [hl, map_comp_eq]
    exact this.trans_le p1
  · have := err ((codeLaw C h₁ h₂ c).map fun t => (t.1.2, t.2.2)) g c.dec₂
    rw [map_comp_eq] at this
    unfold errProb₂; rw [hl, map_comp_eq]
    exact this.trans_le p2
  · have : equiv₁ C' h₁ h₂ c' = equiv₁ C h₁ h₂ c := by
      unfold equiv₁
      rw [hl, condEntropy_map, condEntropy_map, Hf_map, Hf_map]
      congr 1 <;> exact Hf_congr _ _ _ (by intro s t; simp)
    rw [this]; exact q1
  · have : equiv₂ C' h₁ h₂ c' = equiv₂ C h₁ h₂ c := by
      unfold equiv₂
      rw [hl, condEntropy_map, condEntropy_map, Hf_map, Hf_map]
      congr 1 <;> exact Hf_congr _ _ _ (by intro s t; simp)
    rw [this]; exact q2

/-- Sequences of blocks are long blocks. -/
def flat (S : Type) (k n : ℕ) : (Fin k → Fin n → S) ≃ (Fin (k * n) → S) :=
  (Equiv.curry (Fin k) (Fin n) S).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl S))

lemma block_block (W : BroadcastChannel X Y₁ Y₂) (k n : ℕ) (x : Fin k → Fin n → X)
    (s : (Fin k → Fin n → Y₁) × (Fin k → Fin n → Y₂)) :
    (blockBC W (k * n)).trans (flat X k n x) (flat Y₁ k n s.1, flat Y₂ k n s.2) =
      (blockBC (blockBC W n) k).trans x s := by
  simp only [blockBC, flat]
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [Equiv.arrowCongr]

/-- An achievable pair of the block channel gives an achievable pair of the channel. -/
theorem achievable_of_block {W : BroadcastChannel X Y₁ Y₂} {n : ℕ} (hn : 0 < n) {R : ℝ × ℝ}
    (h : Achievable (blockBC W n) ((n : ℝ) * R.1, (n : ℝ) * R.2)) : Achievable W R := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨nonneg_of_mul_nonneg_right h1 hn', nonneg_of_mul_nonneg_right h2 hn', fun ε hε => ?_⟩
  obtain ⟨k, hk, hc⟩ := h ε hε
  refine ⟨k * n, Nat.mul_pos hk hn, ?_⟩
  obtain ⟨M₁, M₂, h₁, h₂, c, k1, k2, p1, p2, q1, q2⟩ :=
    goodCode_equiv (flat X k n) (flat Y₁ k n) (flat Y₂ k n) (block_block W k n) hc
  have e1 : ((k * n : ℕ) : ℝ) * R.1 = k * (n * R.1) := by push_cast; ring
  have e2 : ((k * n : ℕ) : ℝ) * R.2 = k * (n * R.2) := by push_cast; ring
  have hle : (k : ℝ) * ε ≤ ((k * n : ℕ) : ℝ) * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    exact_mod_cast Nat.le_mul_of_pos_right k hn
  rw [e1, e2]
  exact ⟨M₁, M₂, h₁, h₂, c, k1, k2, p1, p2, q1.trans hle, q2.trans hle⟩

/-! ### The published achievability theorem and the block formula -/

theorem multi_mem_capacity (hL : LMSYInnerBound) {W : BroadcastChannel X Y₁ Y₂} {R : ℝ × ℝ}
    (h : R ∈ MultiInner (marg1 W) (marg2 W)) : R ∈ secrecyCapacity W := by
  obtain ⟨n, hn, h⟩ := h
  rw [← marg1_blockBC, ← marg2_blockBC, ← lmsyInner_eq] at h
  have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : Continuous fun P : ℝ × ℝ => ((n : ℝ)⁻¹ * P.1, (n : ℝ)⁻¹ * P.2) := by fun_prop
  have k := map_mem_closure hc (hL _ _ _ _ _ h) (t := {R | Achievable W R})
    fun P hP => achievable_of_block hn (by simpa [mul_inv_cancel_left₀ h0] using hP)
  simpa [secrecyCapacity, inv_mul_cancel_left₀ h0] using k

/-- **Block formula.** The capacity region is the closure of the normalized block inner bounds. -/
theorem capacity_eq_multi (hL : LMSYInnerBound) [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    secrecyCapacity W = closure {R | ∃ n : ℕ, 0 < n ∧
      ((n : ℝ) * R.1, (n : ℝ) * R.2) ∈ lmsyInner (blockBC W n)} := by
  have e : {R : ℝ × ℝ | ∃ n : ℕ, 0 < n ∧ ((n : ℝ) * R.1, (n : ℝ) * R.2) ∈ lmsyInner (blockBC W n)} =
      MultiInner (marg1 W) (marg2 W) := by
    ext R; simp only [MultiInner, lmsyInner_eq, marg1_blockBC, marg2_blockBC]
  rw [e]
  exact Set.Subset.antisymm (capacity_subset_multi W)
    (closure_minimal (fun _ hR => multi_mem_capacity hL hR) isClosed_closure)

/-- The two reliability-secrecy criteria give the same upper bound. -/
theorem leakAchievable_achievable {W : BroadcastChannel X Y₁ Y₂} {R : ℝ × ℝ}
    (h : LeakAchievable W R) : Achievable W R := by
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, fun ε hε => ?_⟩
  obtain ⟨n, hn, M₁, M₂, h₁, h₂, c, k1, k2, p1, p2, q1, q2⟩ := h ε hε
  obtain ⟨e1, e2⟩ := equiv_of_leak (blockBC W n) h₁ h₂ c k1 k2
  exact ⟨n, hn, M₁, M₂, h₁, h₂, c, k1, k2, p1, p2, e1.trans q1, e2.trans q2⟩

/-! ### Converse to the single-letter outer region -/

/-- The normalized block inner regions lie in the single-letter outer region. -/
theorem multi_subset_outer (A : DMC X Y) (B : DMC X Z) : MultiInner A B ⊆ OuterH A B := by
  rintro R ⟨n, hn, h1, h2, U, V₁, V₂, _, _, _, m, hm, h, h3, h4⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨I, _, S, hS, hmass, hg⟩ := power_telescopes A B n
  have t := fun u => D_tele (G := gam A B) (H := gam (A.power n) (B.power n)) S hg (m u)
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  let m' : U × I → V₁ → V₂ → X → ℝ := fun p a b => (n : ℝ)⁻¹ • S p.2 (m p.1 a b)
  have hS' : ∀ p : U × I, ∀ a b, 0 ≤ S p.2 (m p.1 a b) := fun p a b => hS _ _ (hm _ _ _)
  have d := fun p : U × I => D_smul (gam_hom A B) hi (m := fun a b => S p.2 (m p.1 a b)) (hS' p)
  have s0 : ∑ p, D0 (gam A B) (m' p) = (n : ℝ)⁻¹ * ∑ u, D0 (gam (A.power n) (B.power n)) (m u) := by
    simp only [m', fun p => (d p).1, ← Finset.mul_sum, Fintype.sum_prod_type, fun u => (t u).1]
  have s1 : ∑ p, D1 (gam A B) (m' p) = (n : ℝ)⁻¹ * ∑ u, D1 (gam (A.power n) (B.power n)) (m u) := by
    simp only [m', fun p => (d p).2.1, ← Finset.mul_sum, Fintype.sum_prod_type, fun u => (t u).2.1]
  have s2 : ∑ p, D2 (gam A B) (m' p) = (n : ℝ)⁻¹ * ∑ u, D2 (gam (A.power n) (B.power n)) (m u) := by
    simp only [m', fun p => (d p).2.2.1, ← Finset.mul_sum, Fintype.sum_prod_type,
      fun u => (t u).2.2.1]
  have s3 : ∑ p, D3 (gam A B) (m' p) = (n : ℝ)⁻¹ * ∑ u, D3 (gam (A.power n) (B.power n)) (m u) := by
    simp only [m', fun p => (d p).2.2.2, ← Finset.mul_sum, Fintype.sum_prod_type,
      fun u => (t u).2.2.2]
  have pA := fun u => pen_nonneg (A.power n) (hm u)
  have pB := fun u => pen_nonneg (B.power n) (hm u)
  have e1 := fun u => rate1_eq (A.power n) (B.power n) (m u)
  have e2 := fun u => rate2_eq (A.power n) (B.power n) (m u)
  have dv : ∀ {r s : ℝ}, (n : ℝ) * r ≤ s → r ≤ (n : ℝ)⁻¹ * s := fun h => by
    rw [inv_mul_eq_div, le_div_iff₀ hn']; linarith
  refine ⟨nonneg_of_mul_nonneg_right h1 hn', nonneg_of_mul_nonneg_right h2 hn', U × I, V₁, V₂,
    inferInstance, inferInstance, inferInstance, m', fun p a b => smul_nonneg hi (hS' p a b),
    ?_, ?_, ?_, ?_, ?_⟩
  · have : ∀ u, ∑ i, tmass (fun a b => S i (m u a b)) = n * tmass (m u) := by
      intro u
      unfold tmass
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => hmass _
    simp only [m', tmass_smul, ← Finset.mul_sum, Fintype.sum_prod_type, this, h]
    rw [mul_one]; exact inv_mul_cancel₀ hn'.ne'
  · rw [Finset.sum_sub_distrib, s0, s1, ← mul_sub, ← Finset.sum_sub_distrib]
    exact dv (h3.trans (Finset.sum_le_sum fun u _ => by linarith [e1 u, pB u]))
  · simp only [relax1, Finset.sum_sub_distrib, s2, s3, ← mul_sub]
    rw [← Finset.sum_sub_distrib]
    exact dv (h3.trans (Finset.sum_le_sum fun u _ => by
      have := pA u; unfold rate1 relax1; linarith))
  · simp only [relax2, Finset.sum_sub_distrib, s2, s0, ← mul_sub]
    rw [← Finset.sum_sub_distrib]
    exact dv (h4.trans (Finset.sum_le_sum fun u _ => by
      have := pA u; unfold rate2 relax2; linarith))
  · rw [Finset.sum_sub_distrib, s3, s1, ← mul_sub, ← Finset.sum_sub_distrib]
    exact dv (h4.trans (Finset.sum_le_sum fun u _ => by linarith [e2 u, pB u]))

/-- **Outer bound** (Liu et al., Theorem 3, up to closure; proved here). -/
theorem capacity_subset_outer [Nonempty X] (W : BroadcastChannel X Y₁ Y₂) :
    secrecyCapacity W ⊆ closure (lmsyOuter W) := by
  rw [lmsyOuter_eq]
  exact (capacity_subset_multi W).trans (closure_mono (multi_subset_outer _ _))

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
