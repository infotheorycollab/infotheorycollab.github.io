import InfoTheory.PaperProofs.DpAdaptiveOdometerBoundsSupport.D1Barriers

/-!
# Exact Product-Split Law — Part (a): Lower Bound, Collapse, and Sharpness (Theorem 5(a))

Formalizes Theorem 5(a) (`thm:product-split`) of the paper:
* `product_split_rr_hs_bound`: unconditional hockey-stick bound on `⊗ RR(εᵢ)` at
  `θ* = U(h₁) + log(1 / (1 - δ_bad))`.
* `product_split_lower_bound`: eq. (15) `U(h₁) ≥ OPT_{δ_good}(h₁) - log(1 / (1 - δ_bad))`
  under the KOV17/MV18 optimality of `⊗ RR(εᵢ)`.
* `product_split_collapse`: unconditional eq. (16) `U(h₁) ≥ E(h₁) - log(1 / (1 - δ_g))`.
* `product_split_collapse_sharp_witness`: the guarded `k = 1` basic-composition odometer
  `guardedBasicOdom δ_g` is `D2Valid δ_g` and attains eq. (16) with equality for every
  `k = 1` pure schedule with `ε₁ ≥ log(1 / (1 - δ_g))`.
-/

namespace InfoTheory.PaperProofs.DpAdaptiveOdometerBounds

open scoped BigOperators Classical

/-! ## Helper Lemmas for Pure-Product Adversary and Bit-Reveal Extensions -/

lemma histSupp_length (A : AdaptiveAdversary) :
    ∀ k, ∀ h ∈ histSupp A k, h.length = k := by
  intro k
  induction k with
  | zero =>
    intro h hh
    simp only [histSupp, Finset.mem_singleton] at hh
    simp [hh]
  | succ k ih =>
    intro h hh
    simp only [histSupp, Finset.mem_biUnion, Finset.mem_image] at hh
    rcases hh with ⟨w, hw, y, _, rfl⟩
    simp [ih w hw]

/-- The non-adaptive product adversary running `RR(εᵢ)` along a schedule `h₁`, and null afterward. -/
noncomputable def rrProdAdv (h₁ : Schedule) : AdaptiveAdversary where
  param h := if hh : h.length < h₁.length then h₁[h.length]'hh else Param.zero
  p h := if hh : h.length < h₁.length then rrP (h₁[h.length]'hh).eps else nullDist
  q h := if hh : h.length < h₁.length then rrQ (h₁[h.length]'hh).eps else nullDist
  isDP h := by
    split_ifs with hh
    · have hrr := rr_isDP (h₁[h.length]'hh).eps_nonneg
      exact ⟨le_trans hrr.1 (h₁[h.length]'hh).delta_nonneg,
             le_trans hrr.2 (h₁[h.length]'hh).delta_nonneg⟩
    · exact null_isDP 0 0 le_rfl le_rfl

lemma rrProdAdv_nonAdaptive (h₁ : Schedule) :
    NonAdaptiveWithSchedule (rrProdAdv h₁) h₁ := by
  intro h hh
  refine ⟨?_, ?_⟩
  · simp [rrProdAdv, hh]
  · intro h' hlen
    have hh' : h'.length < h₁.length := hlen ▸ hh
    simp only [rrProdAdv, hh, hh', ↓reduceDIte]
    have hget : h₁[h'.length]'hh' = h₁[h.length]'hh := by simp [hlen]
    rw [hget]; exact ⟨rfl, rfl⟩

/-- Two-stage adaptive adversary: runs `RR(εᵢ)` along `h₁` in Stage 1, then
independent `bitReveal(δ^{(j)})` along `ext` in Stage 2, and null afterward. -/
noncomputable def splitAdv (h₁ ext : Schedule) : AdaptiveAdversary where
  param h :=
    if hh1 : h.length < h₁.length then h₁[h.length]'hh1
    else if hh2 : h.length - h₁.length < ext.length then ext[h.length - h₁.length]'hh2
    else Param.zero
  p h :=
    if hh1 : h.length < h₁.length then rrP (h₁[h.length]'hh1).eps
    else if hh2 : h.length - h₁.length < ext.length then
      bitRevealP (ext[h.length - h₁.length]'hh2).delta
        (ext[h.length - h₁.length]'hh2).delta_nonneg
        (le_of_lt (ext[h.length - h₁.length]'hh2).delta_lt_one)
    else nullDist
  q h :=
    if hh1 : h.length < h₁.length then rrQ (h₁[h.length]'hh1).eps
    else if hh2 : h.length - h₁.length < ext.length then
      bitRevealQ (ext[h.length - h₁.length]'hh2).delta
        (ext[h.length - h₁.length]'hh2).delta_nonneg
        (le_of_lt (ext[h.length - h₁.length]'hh2).delta_lt_one)
    else nullDist
  isDP h := by
    split_ifs with hh1 hh2
    · have hrr := rr_isDP (h₁[h.length]'hh1).eps_nonneg
      exact ⟨le_trans hrr.1 (h₁[h.length]'hh1).delta_nonneg,
             le_trans hrr.2 (h₁[h.length]'hh1).delta_nonneg⟩
    · have hbr := bitReveal_isDP (ext[h.length - h₁.length]'hh2).delta_nonneg
        (le_of_lt (ext[h.length - h₁.length]'hh2).delta_lt_one)
      have hle : 1 ≤ Real.exp (ext[h.length - h₁.length]'hh2).eps :=
        Real.one_le_exp (ext[h.length - h₁.length]'hh2).eps_nonneg
      have hmono : ∀ p q : FinDist,
          hockeyStick (ext[h.length - h₁.length]'hh2).eps p q ≤ hockeyStick 0 p q := by
        intro p q
        unfold hockeyStick
        apply Finset.sum_le_sum
        intro y _
        apply max_le_max_right
        rw [Real.exp_zero, one_mul]
        have := q.nonneg y
        nlinarith
      exact ⟨le_trans (hmono _ _) hbr.1, le_trans (hmono _ _) hbr.2⟩
    · exact null_isDP 0 0 le_rfl le_rfl

lemma splitAdv_transP_prefix (h₁ ext : Schedule) :
    ∀ h : List ℕ, h.length ≤ h₁.length → transP (splitAdv h₁ ext) h = transP (rrProdAdv h₁) h := by
  intro h
  induction h with
  | nil => intro _; rfl
  | cons y h ih =>
    intro hlen
    have hlt : h.length < h₁.length := by simp at hlen; omega
    simp only [transP, ih (le_of_lt hlt)]
    simp [splitAdv, rrProdAdv, hlt]

lemma splitAdv_transQ_prefix (h₁ ext : Schedule) :
    ∀ h : List ℕ, h.length ≤ h₁.length → transQ (splitAdv h₁ ext) h = transQ (rrProdAdv h₁) h := by
  intro h
  induction h with
  | nil => intro _; rfl
  | cons y h ih =>
    intro hlen
    have hlt : h.length < h₁.length := by simp at hlen; omega
    simp only [transQ, ih (le_of_lt hlt)]
    simp [splitAdv, rrProdAdv, hlt]

lemma splitAdv_sched_prefix (h₁ ext : Schedule) :
    ∀ h : List ℕ, h.length ≤ h₁.length → sched (splitAdv h₁ ext) h = h₁.take h.length := by
  intro h
  induction h with
  | nil => intro _; simp [sched]
  | cons y h ih =>
    intro hlen
    have hlt : h.length < h₁.length := by simp at hlen; omega
    simp only [sched, List.length_cons]
    rw [ih (le_of_lt hlt)]
    simp only [splitAdv, hlt, ↓reduceDIte]
    exact List.take_concat_get' h₁ h.length hlt

lemma splitAdv_sched_full (h₁ ext : Schedule) :
    ∀ h : List ℕ, h₁.length ≤ h.length → h.length ≤ h₁.length + ext.length →
      sched (splitAdv h₁ ext) h = h₁ ++ ext.take (h.length - h₁.length) := by
  intro h
  induction h with
  | nil =>
    intro hge _
    simp only [List.length_nil] at hge
    have h0 : h₁.length = 0 := Nat.le_zero.mp hge
    have hnil : h₁ = [] := List.eq_nil_of_length_eq_zero h0
    simp [sched, hnil]
  | cons y h ih =>
    intro hge hle
    by_cases hlt : h.length < h₁.length
    · have heq : h.length + 1 = h₁.length := by simp at hge; omega
      have hlen : (y :: h).length = h₁.length := by simp [heq]
      rw [splitAdv_sched_prefix h₁ ext (y :: h) (le_of_eq hlen)]
      simp [hlen]
    · have hge' : h₁.length ≤ h.length := Nat.le_of_not_lt hlt
      have hlt2 : h.length - h₁.length < ext.length := by simp at hle; omega
      simp only [sched]
      rw [ih hge' (by simp at hle; omega)]
      simp only [splitAdv, hlt, hlt2, ↓reduceDIte, List.append_assoc]
      congr 1
      have hsub : (y :: h).length - h₁.length = (h.length - h₁.length) + 1 := by simp; omega
      rw [hsub]
      exact List.take_concat_get' ext (h.length - h₁.length) hlt2

lemma histSupp_splitAdv_eq_rrProdAdv (h₁ ext : Schedule) :
    ∀ k, k ≤ h₁.length → histSupp (splitAdv h₁ ext) k = histSupp (rrProdAdv h₁) k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hlt : k < h₁.length := by omega
    simp only [histSupp, ih (le_of_lt hlt)]
    apply Finset.biUnion_congr rfl
    intro h hh
    have hlen : h.length = k := histSupp_length (rrProdAdv h₁) k h hh
    simp [splitAdv, rrProdAdv, hlen, hlt]

lemma stoppedLeaves_eq_histSupp_of_no_stop (A : AdaptiveAdversary) (stop : StoppingRule) (k : ℕ)
    (hno : ∀ h, h.length < k → stop h = false) :
    stoppedLeaves A stop k = histSupp A k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stoppedLeaves, histSupp]
    rw [ih (fun h hh => hno h (Nat.lt_succ_of_lt hh))]
    apply Finset.biUnion_congr rfl
    intro h hh
    have hlen : h.length = k := histSupp_length A k h hh
    have hs : stop h = false := hno h (by omega)
    simp [hs]

lemma mem_stoppedLeaves_of_stop_true (A : AdaptiveAdversary) (stop : StoppingRule) (k : ℕ)
    (h : List ℕ) (hh : h ∈ stoppedLeaves A stop k) (hs : stop h = true) :
    ∀ m, h ∈ stoppedLeaves A stop (k + m) := by
  intro m
  induction m with
  | zero => simpa using hh
  | succ m ih =>
    rw [← Nat.add_assoc]
    unfold stoppedLeaves
    rw [Finset.mem_biUnion]
    exact ⟨h, ih, by simp [hs]⟩

/-- From any unstopped history `h₀` at length `h₁.length`, running `r` bit-reveal steps
yields a leaf subset `S` with `transQ = 0` and total `transP`-mass
`transP h₀ * (1 - schedSurv (ext.take r))`. -/
lemma bitReveal_reveal_mass (h₁ ext : Schedule) (stop : StoppingRule)
    (hno : ∀ h, h₁.length < h.length → stop h = false)
    (h₀ : List ℕ) (hh₀_len : h₀.length = h₁.length)
    (hh₀_mem : h₀ ∈ stoppedLeaves (splitAdv h₁ ext) stop h₁.length)
    (hstop₀ : stop h₀ = false) :
    ∀ r, r ≤ ext.length →
      (List.replicate r 2 ++ h₀) ∈ stoppedLeaves (splitAdv h₁ ext) stop (h₁.length + r) ∧
      transP (splitAdv h₁ ext) (List.replicate r 2 ++ h₀) =
        transP (splitAdv h₁ ext) h₀ * schedSurv (ext.take r) ∧
      ∃ S : Finset (List ℕ),
        S ⊆ stoppedLeaves (splitAdv h₁ ext) stop (h₁.length + r) ∧
        (List.replicate r 2 ++ h₀) ∉ S ∧
        (∀ x ∈ S, x.length = h₁.length + r ∧ transQ (splitAdv h₁ ext) x = 0 ∧
          x.drop r = h₀) ∧
        ∑ x ∈ S, transP (splitAdv h₁ ext) x =
          transP (splitAdv h₁ ext) h₀ * (1 - schedSurv (ext.take r)) := by
  let all2 : ℕ → List ℕ := fun r => List.replicate r 2 ++ h₀
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨hh₀_mem, by simp [schedSurv], ∅, Finset.empty_subset _, by simp, by simp,
      by simp [schedSurv]⟩
  | succ r ihr =>
    intro hr
    obtain ⟨hall2, hP2, S, hSsub, hall2_not, hSprop, hSsum⟩ := ihr (Nat.le_of_succ_le hr)
    have hlen_all2 : (all2 r).length = h₁.length + r := by
      simp [all2, hh₀_len]; omega
    have hnotlt_all2 : ¬ (all2 r).length < h₁.length := by omega
    have hlt_ext : (all2 r).length - h₁.length < ext.length := by omega
    have hstop_all2 : stop (all2 r) = false := by
      rcases r with _ | r'
      · simpa [all2] using hstop₀
      · exact hno _ (by omega)
    have hstop_S : ∀ x ∈ S, stop x = false := by
      intro x hx
      rcases r with _ | r'
      · have hx0 := (hSprop x hx).2.2
        simp at hx0; rw [hx0]; exact hstop₀
      · exact hno x (by have := (hSprop x hx).1; omega)
    let δr := (ext[r]'(by omega)).delta
    have hsurv_succ : schedSurv (ext.take (r + 1)) = schedSurv (ext.take r) * (1 - δr) := by
      rw [← List.take_concat_get' ext r (by omega), schedSurv_append]
      simp [schedSurv, δr]
    have hget : ext[(all2 r).length - h₁.length]'hlt_ext = ext[r]'(by omega) := by
      congr 1; omega
    have h2mem : all2 (r + 1) ∈ stoppedLeaves (splitAdv h₁ ext) stop (h₁.length + (r + 1)) := by
      rw [← Nat.add_assoc]
      unfold stoppedLeaves
      rw [Finset.mem_biUnion]
      refine ⟨all2 r, hall2, ?_⟩
      simp only [hstop_all2, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
      refine ⟨2, ?_, by simp [all2, List.replicate_succ]⟩
      simp [splitAdv, hnotlt_all2, hlt_ext, bitRevealP, FinDist.threePoint]
    have hP2_succ : transP (splitAdv h₁ ext) (all2 (r + 1)) =
        transP (splitAdv h₁ ext) h₀ * schedSurv (ext.take (r + 1)) := by
      have heq : all2 (r + 1) = 2 :: all2 r := by simp [all2, List.replicate_succ]
      rw [heq, transP, hP2, hsurv_succ]
      simp only [splitAdv, hnotlt_all2, hlt_ext, ↓reduceDIte, bitRevealP, FinDist.threePoint]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, δr, hget]
      ring
    let S_ext := S.biUnion (fun x =>
      (((splitAdv h₁ ext).p x).supp ∪ ((splitAdv h₁ ext).q x).supp).image (fun y => y :: x))
    let S' := insert (0 :: all2 r) S_ext
    have h0notmem : (0 :: all2 r) ∉ S_ext := by
      intro hmem
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨x, hxS, hximg⟩
      rw [Finset.mem_image] at hximg
      rcases hximg with ⟨y, _, hy⟩
      have hx_eq : x = all2 r := (List.cons.inj hy).2
      rw [hx_eq] at hxS
      exact hall2_not hxS
    have h2notmem : all2 (r + 1) ∉ S' := by
      intro hmem
      have heq : all2 (r + 1) = 2 :: all2 r := by simp [all2, List.replicate_succ]
      rw [heq] at hmem
      simp only [S', Finset.mem_insert, List.cons.injEq, OfNat.ofNat_ne_zero, false_and,
        false_or] at hmem
      rw [Finset.mem_biUnion] at hmem
      rcases hmem with ⟨x, hxS, hximg⟩
      rw [Finset.mem_image] at hximg
      rcases hximg with ⟨y, _, hy⟩
      have hx_eq : x = all2 r := (List.cons.inj hy).2
      rw [hx_eq] at hxS
      exact hall2_not hxS
    have hS'sub : S' ⊆ stoppedLeaves (splitAdv h₁ ext) stop (h₁.length + (r + 1)) := by
      intro z hz
      rw [← Nat.add_assoc]
      unfold stoppedLeaves
      rw [Finset.mem_biUnion]
      simp only [S', Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · refine ⟨all2 r, hall2, ?_⟩
        simp only [hstop_all2, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
        refine ⟨0, ?_, rfl⟩
        simp [splitAdv, hnotlt_all2, hlt_ext, bitRevealP, FinDist.threePoint]
      · rw [Finset.mem_biUnion] at hz
        rcases hz with ⟨x, hxS, hzimg⟩
        refine ⟨x, hSsub hxS, ?_⟩
        simp only [hstop_S x hxS, Bool.false_eq_true, ↓reduceIte]
        exact hzimg
    have hS'prop : ∀ z ∈ S', z.length = h₁.length + (r + 1) ∧
        transQ (splitAdv h₁ ext) z = 0 ∧ z.drop (r + 1) = h₀ := by
      intro z hz
      simp only [S', Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · refine ⟨by simp [hlen_all2]; omega, ?_, ?_⟩
        · simp only [transQ, splitAdv, hnotlt_all2, hlt_ext, ↓reduceDIte, bitRevealQ,
            FinDist.threePoint, ↓reduceIte, mul_zero]
        · simp [all2]
      · rw [Finset.mem_biUnion] at hz
        rcases hz with ⟨x, hxS, hzimg⟩
        rw [Finset.mem_image] at hzimg
        rcases hzimg with ⟨y, _, rfl⟩
        obtain ⟨hxlen, hxQ, hxdrop⟩ := hSprop x hxS
        refine ⟨by simp [hxlen]; omega, ?_, by simp [hxdrop]⟩
        simp [transQ, hxQ]
    have hS_ext_sum : ∑ z ∈ S_ext, transP (splitAdv h₁ ext) z =
        ∑ x ∈ S, transP (splitAdv h₁ ext) x := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
        simp only [transP, ← Finset.mul_sum]
        rw [((splitAdv h₁ ext).p x).sum_of_subset Finset.subset_union_left, mul_one]
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_image] at hz1 hz2
        rcases hz1 with ⟨y₁, _, rfl⟩
        rcases hz2 with ⟨y₂, _, h2⟩
        exact hne (List.cons.inj h2).2.symm
    have hS'sum : ∑ z ∈ S', transP (splitAdv h₁ ext) z =
        transP (splitAdv h₁ ext) h₀ * (1 - schedSurv (ext.take (r + 1))) := by
      rw [Finset.sum_insert h0notmem, hS_ext_sum, hSsum, hsurv_succ]
      have hP0 : transP (splitAdv h₁ ext) (0 :: all2 r) =
          transP (splitAdv h₁ ext) h₀ * schedSurv (ext.take r) * δr := by
        rw [transP, hP2]
        simp only [splitAdv, hnotlt_all2, hlt_ext, ↓reduceDIte, bitRevealP, FinDist.threePoint,
          ↓reduceIte, δr, hget]
      rw [hP0]; ring
    exact ⟨h2mem, hP2_succ, S', hS'sub, h2notmem, hS'prop, hS'sum⟩

/-! ## Part (a): Product-Split Lower Bound, Collapse, and Sharpness -/

/-- **Theorem 5(a) (Core Hockey-Stick Bound):** For any valid **(D2)** odometer `U` finite on
`h₁` and on `h₁ ++ ext` with `schedD ext = δ_bad`, the non-adaptive `⊗ RR(εᵢ)` product
satisfies hockey-stick divergence `≤ δ_good = (δ_g - δ_bad) / (1 - δ_bad)` at
`θ* = U(h₁) + log(1 / (1 - δ_bad))`. -/
theorem product_split_rr_hs_bound
    {δ_g δ_bad : ℝ} (_hδ_bad0 : 0 ≤ δ_bad) (hδ_bad_lt : δ_bad < δ_g) (hδ_g1 : δ_g < 1)
    {U : Odometer} (hD2 : D2Valid δ_g U)
    (h₁ ext : Schedule) (hD_ext : schedD ext = δ_bad)
    (hfin1 : U h₁ ≠ ⊤) (hfin2 : U (h₁ ++ ext) ≠ ⊤) :
    let θ_star := (U h₁).toReal + Real.log (1 / (1 - δ_bad))
    let δ_good := (δ_g - δ_bad) / (1 - δ_bad)
    ∑ h ∈ histSupp (rrProdAdv h₁) h₁.length,
      max (transP (rrProdAdv h₁) h - Real.exp θ_star * transQ (rrProdAdv h₁) h) 0 ≤ δ_good := by
  intro θ_star δ_good
  have h1m_pos : 0 < 1 - δ_bad := by linarith
  have hexp_θ : Real.exp θ_star = Real.exp (U h₁).toReal / (1 - δ_bad) := by
    simp only [θ_star, Real.exp_add, Real.exp_log (div_pos one_pos h1m_pos)]
    ring
  let A := splitAdv h₁ ext
  let stop : StoppingRule := fun h =>
    decide (h.length = h₁.length ∧ Real.exp θ_star * transQ A h < transP A h)
  let T := h₁.length + ext.length
  have hno_before : ∀ h, h.length < h₁.length → stop h = false := by
    intro h hh; simp [stop, ne_of_lt hh]
  have hno_after : ∀ h, h₁.length < h.length → stop h = false := by
    intro h hh; simp [stop, ne_of_gt hh]
  have hleaves_k : stoppedLeaves A stop h₁.length = histSupp (rrProdAdv h₁) h₁.length := by
    rw [stoppedLeaves_eq_histSupp_of_no_stop A stop h₁.length hno_before]
    exact histSupp_splitAdv_eq_rrProdAdv h₁ ext h₁.length le_rfl
  let H_high := (histSupp (rrProdAdv h₁) h₁.length).filter
    (fun h => Real.exp θ_star * transQ (rrProdAdv h₁) h < transP (rrProdAdv h₁) h)
  let H_low := (histSupp (rrProdAdv h₁) h₁.length).filter
    (fun h => ¬ (Real.exp θ_star * transQ (rrProdAdv h₁) h < transP (rrProdAdv h₁) h))
  have hstop_high : ∀ h ∈ H_high, stop h = true := by
    intro h hh
    simp only [H_high, Finset.mem_filter] at hh
    have hlen := histSupp_length (rrProdAdv h₁) h₁.length h hh.1
    simp only [stop, decide_eq_true_eq]
    exact ⟨hlen, by rw [splitAdv_transP_prefix h₁ ext h (le_of_eq hlen),
      splitAdv_transQ_prefix h₁ ext h (le_of_eq hlen)]; exact hh.2⟩
  have hstop_low : ∀ h ∈ H_low, stop h = false := by
    intro h hh
    simp only [H_low, Finset.mem_filter] at hh
    have hlen := histSupp_length (rrProdAdv h₁) h₁.length h hh.1
    simp only [stop, decide_eq_false_iff_not, not_and]
    intro _
    rw [splitAdv_transP_prefix h₁ ext h (le_of_eq hlen),
      splitAdv_transQ_prefix h₁ ext h (le_of_eq hlen)]
    exact hh.2
  have hex_S : ∀ h₀ ∈ H_low, ∃ S : Finset (List ℕ),
      S ⊆ stoppedLeaves A stop T ∧
      (∀ x ∈ S, x.length = T ∧ transQ A x = 0 ∧ x.drop ext.length = h₀) ∧
      ∑ x ∈ S, transP A x = transP A h₀ * δ_bad := by
    intro h₀ hh₀
    have hh₀_supp : h₀ ∈ histSupp (rrProdAdv h₁) h₁.length := (Finset.mem_filter.mp hh₀).1
    have hlen := histSupp_length (rrProdAdv h₁) h₁.length h₀ hh₀_supp
    have hmem_k : h₀ ∈ stoppedLeaves A stop h₁.length := hleaves_k ▸ hh₀_supp
    obtain ⟨_, _, S, hSsub, _, hSprop, hSsum⟩ :=
      bitReveal_reveal_mass h₁ ext stop hno_after h₀ hlen hmem_k (hstop_low h₀ hh₀)
        ext.length le_rfl
    refine ⟨S, hSsub, hSprop, ?_⟩
    rw [hSsum, List.take_length]
    have : 1 - schedSurv ext = δ_bad := hD_ext
    rw [this]
  choose S_fn hS_sub hS_prop hS_sum using hex_S
  let S_low := H_low.attach.biUnion (fun ⟨h₀, hh₀⟩ => S_fn h₀ hh₀)
  let S_all := H_high ∪ S_low
  have hH_high_sub : H_high ⊆ stoppedLeaves A stop T := by
    intro h hh
    have hh_supp : h ∈ histSupp (rrProdAdv h₁) h₁.length := (Finset.mem_filter.mp hh).1
    exact mem_stoppedLeaves_of_stop_true A stop h₁.length h (hleaves_k ▸ hh_supp)
      (hstop_high h hh) ext.length
  have hS_low_sub : S_low ⊆ stoppedLeaves A stop T := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨⟨h₀, hh₀⟩, _, hx⟩
    exact hS_sub h₀ hh₀ hx
  have hdisj_low : ∀ a ∈ H_low.attach, ∀ b ∈ H_low.attach, a ≠ b →
      Disjoint (S_fn a.1 a.2) (S_fn b.1 b.2) := by
    intro ⟨h₀, hh₀⟩ _ ⟨h₀', hh₀'⟩ _ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (hS_prop h₀ hh₀ x hx1).2.2
    have h2 := (hS_prop h₀' hh₀' x hx2).2.2
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hdisj_high_low : Disjoint H_high S_low := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_biUnion] at hx2
    rcases hx2 with ⟨⟨h₀, hh₀⟩, _, hx2⟩
    have hlen1 := histSupp_length (rrProdAdv h₁) h₁.length x (Finset.mem_filter.mp hx1).1
    have hlen2 := (hS_prop h₀ hh₀ x hx2).1
    by_cases hext0 : ext.length = 0
    · have hdrop := (hS_prop h₀ hh₀ x hx2).2.2
      simp [hext0] at hdrop
      subst hdrop
      exact (Finset.mem_filter.mp hh₀).2 (Finset.mem_filter.mp hx1).2
    · omega
  have hS_all_fin : ∀ x ∈ S_all, U (sched A x) ≠ ⊤ := by
    intro x hx
    simp only [S_all, Finset.mem_union] at hx
    rcases hx with hx | hx
    · have hlen := histSupp_length (rrProdAdv h₁) h₁.length x (Finset.mem_filter.mp hx).1
      rw [splitAdv_sched_prefix h₁ ext x (le_of_eq hlen), hlen, List.take_length]
      exact hfin1
    · rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨⟨h₀, hh₀⟩, _, hx⟩
      have hlen := (hS_prop h₀ hh₀ x hx).1
      rw [splitAdv_sched_full h₁ ext x (by omega) (by omega)]
      simp only [T, hlen, Nat.add_sub_cancel_left, List.take_length]
      exact hfin2
  have hbound := hD2 A stop T S_all (Finset.union_subset hH_high_sub hS_low_sub) hS_all_fin
  have hP_all : ∑ x ∈ S_all, transP A x =
      ∑ h ∈ H_high, transP (rrProdAdv h₁) h + δ_bad * ∑ h ∈ H_low, transP (rrProdAdv h₁) h := by
    rw [Finset.sum_union hdisj_high_low]
    congr 1
    · apply Finset.sum_congr rfl
      intro h hh
      exact splitAdv_transP_prefix h₁ ext h
        (le_of_eq (histSupp_length (rrProdAdv h₁) h₁.length h (Finset.mem_filter.mp hh).1))
    · rw [Finset.sum_biUnion hdisj_low]
      calc ∑ x ∈ H_low.attach, ∑ y ∈ S_fn x.1 x.2, transP A y
          = ∑ x ∈ H_low.attach, transP A x.1 * δ_bad :=
            Finset.sum_congr rfl (fun x _ => hS_sum x.1 x.2)
        _ = ∑ x ∈ H_low.attach, δ_bad * transP (rrProdAdv h₁) x.1 := by
            apply Finset.sum_congr rfl
            intro ⟨h, hh⟩ _
            change transP A h * δ_bad = δ_bad * transP (rrProdAdv h₁) h
            rw [splitAdv_transP_prefix h₁ ext h
              (le_of_eq (histSupp_length (rrProdAdv h₁) h₁.length h (Finset.mem_filter.mp hh).1)),
              mul_comm]
        _ = δ_bad * ∑ h ∈ H_low, transP (rrProdAdv h₁) h := by
            rw [← Finset.mul_sum, Finset.sum_attach]
  have hQ_all : ∑ x ∈ S_all, Real.exp (U (sched A x)).toReal * transQ A x =
      Real.exp (U h₁).toReal * ∑ h ∈ H_high, transQ (rrProdAdv h₁) h := by
    rw [Finset.sum_union hdisj_high_low]
    have hQ_low : ∑ x ∈ S_low, Real.exp (U (sched A x)).toReal * transQ A x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨⟨h₀, hh₀⟩, _, hx⟩
      rw [(hS_prop h₀ hh₀ x hx).2.1, mul_zero]
    rw [hQ_low, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    have hlen := histSupp_length (rrProdAdv h₁) h₁.length h (Finset.mem_filter.mp hh).1
    rw [splitAdv_sched_prefix h₁ ext h (le_of_eq hlen), hlen, List.take_length,
      splitAdv_transQ_prefix h₁ ext h (le_of_eq hlen)]
  rw [hP_all, hQ_all] at hbound
  have hP_total : ∑ h ∈ H_high, transP (rrProdAdv h₁) h +
      ∑ h ∈ H_low, transP (rrProdAdv h₁) h = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_histSupp_transP (rrProdAdv h₁) h₁.length
  have hHS_eq : ∑ h ∈ histSupp (rrProdAdv h₁) h₁.length,
      max (transP (rrProdAdv h₁) h - Real.exp θ_star * transQ (rrProdAdv h₁) h) 0 =
      ∑ h ∈ H_high, transP (rrProdAdv h₁) h -
      Real.exp θ_star * ∑ h ∈ H_high, transQ (rrProdAdv h₁) h := by
    rw [← Finset.sum_filter_add_sum_filter_not (histSupp (rrProdAdv h₁) h₁.length)
      (fun h => Real.exp θ_star * transQ (rrProdAdv h₁) h < transP (rrProdAdv h₁) h)]
    have hzero : ∑ h ∈ H_low,
        max (transP (rrProdAdv h₁) h - Real.exp θ_star * transQ (rrProdAdv h₁) h) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      simp only [H_low, Finset.mem_filter, not_lt] at hh
      exact max_eq_right (sub_nonpos.mpr hh.2)
    change ∑ h ∈ H_high, _ + ∑ h ∈ H_low, _ = _
    rw [hzero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    simp only [H_high, Finset.mem_filter] at hh
    exact max_eq_left (sub_nonneg.mpr (le_of_lt hh.2))
  rw [hHS_eq, le_div_iff₀ h1m_pos]
  have h1 : (∑ h ∈ H_high, transP (rrProdAdv h₁) h -
      Real.exp θ_star * ∑ h ∈ H_high, transQ (rrProdAdv h₁) h) * (1 - δ_bad) =
      (1 - δ_bad) * ∑ h ∈ H_high, transP (rrProdAdv h₁) h -
      Real.exp (U h₁).toReal * ∑ h ∈ H_high, transQ (rrProdAdv h₁) h := by
    rw [hexp_θ]
    field_simp [ne_of_gt h1m_pos]
  rw [h1]
  have hlow_eq : ∑ h ∈ H_low, transP (rrProdAdv h₁) h =
      1 - ∑ h ∈ H_high, transP (rrProdAdv h₁) h := by linarith
  rw [hlow_eq] at hbound
  linarith

/-- **Theorem 5(a) (eq. (15)):** Under the KOV17/MV18 optimality of `⊗ RR(εᵢ)` for
non-adaptive pure-DP composition, any valid **(D2)** odometer finite on `h₁` and on
`h₁ ++ ext` (`schedD ext = δ_bad`) satisfies
`U(h₁) ≥ OPT_{δ_good}(h₁) - log(1 / (1 - δ_bad))`. -/
theorem product_split_lower_bound
    {δ_g δ_bad : ℝ} (hδ_bad0 : 0 ≤ δ_bad) (hδ_bad_lt : δ_bad < δ_g) (hδ_g1 : δ_g < 1)
    {U : Odometer} (hD2 : D2Valid δ_g U)
    (h₁ ext : Schedule) (hD_ext : schedD ext = δ_bad)
    (hfin1 : U h₁ ≠ ⊤) (hfin2 : U (h₁ ++ ext) ≠ ⊤)
    (hKOV : ∀ ε : ℝ, 0 ≤ ε →
      (∑ h ∈ histSupp (rrProdAdv h₁) h₁.length,
        max (transP (rrProdAdv h₁) h - Real.exp ε * transQ (rrProdAdv h₁) h) 0 ≤
        (δ_g - δ_bad) / (1 - δ_bad)) →
      OPT ((δ_g - δ_bad) / (1 - δ_bad)) h₁ ≤ ε) :
    OPT ((δ_g - δ_bad) / (1 - δ_bad)) h₁ - Real.log (1 / (1 - δ_bad)) ≤ (U h₁).toReal := by
  have hhs := product_split_rr_hs_bound hδ_bad0 hδ_bad_lt hδ_g1 hD2 h₁ ext hD_ext hfin1 hfin2
  have h1m_pos : 0 < 1 - δ_bad := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / (1 - δ_bad)) := by
    apply Real.log_nonneg
    rw [one_le_div h1m_pos]; linarith
  have hθ_nn : 0 ≤ (U h₁).toReal + Real.log (1 / (1 - δ_bad)) :=
    add_nonneg ENNReal.toReal_nonneg hlog_nn
  linarith [hKOV _ hθ_nn hhs]

/-- All-`0` history in `⊗ RR(εᵢ)` has strictly positive `P`-mass and `Q = e^{-E(h₁)} P`. -/
lemma rrProdAdv_allZero (h₁ : Schedule) :
    List.replicate h₁.length 0 ∈ histSupp (rrProdAdv h₁) h₁.length ∧
    0 < transP (rrProdAdv h₁) (List.replicate h₁.length 0) ∧
    transQ (rrProdAdv h₁) (List.replicate h₁.length 0) =
      Real.exp (-schedE h₁) * transP (rrProdAdv h₁) (List.replicate h₁.length 0) := by
  have hpref : ∀ k, k ≤ h₁.length →
      List.replicate k 0 ∈ histSupp (rrProdAdv h₁) k ∧
      0 < transP (rrProdAdv h₁) (List.replicate k 0) ∧
      transQ (rrProdAdv h₁) (List.replicate k 0) =
        Real.exp (-schedE (h₁.take k)) * transP (rrProdAdv h₁) (List.replicate k 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [histSupp, transP, transQ, schedE]
    | succ k ih =>
      intro hk
      have hlt : k < h₁.length := by omega
      obtain ⟨hmem, hPpos, hQeq⟩ := ih (le_of_lt hlt)
      have hlen : (List.replicate k 0).length = k := List.length_replicate
      have hmem' : List.replicate (k + 1) 0 ∈ histSupp (rrProdAdv h₁) (k + 1) := by
        rw [List.replicate_succ]
        unfold histSupp
        rw [Finset.mem_biUnion]
        refine ⟨List.replicate k 0, hmem, ?_⟩
        rw [Finset.mem_image]
        refine ⟨0, ?_, rfl⟩
        simp [rrProdAdv, hlen, hlt, rrP, FinDist.binary]
      let εk := (h₁[k]'hlt).eps
      have hPstep : transP (rrProdAdv h₁) (List.replicate (k + 1) 0) =
          transP (rrProdAdv h₁) (List.replicate k 0) * (Real.exp εk / (1 + Real.exp εk)) := by
        rw [List.replicate_succ, transP]
        simp [rrProdAdv, hlen, hlt, rrP, FinDist.binary, εk]
      have hQstep : transQ (rrProdAdv h₁) (List.replicate (k + 1) 0) =
          transQ (rrProdAdv h₁) (List.replicate k 0) * (1 / (1 + Real.exp εk)) := by
        rw [List.replicate_succ, transQ]
        simp [rrProdAdv, hlen, hlt, rrQ, FinDist.binary, εk]
      have hPpos' : 0 < transP (rrProdAdv h₁) (List.replicate (k + 1) 0) := by
        rw [hPstep]
        exact mul_pos hPpos (div_pos (Real.exp_pos _) (by positivity))
      have hE_succ : schedE (h₁.take (k + 1)) = schedE (h₁.take k) + εk := by
        rw [← List.take_concat_get' h₁ k hlt, schedE_append]
        simp [schedE, εk]
      have hQeq' : transQ (rrProdAdv h₁) (List.replicate (k + 1) 0) =
          Real.exp (-schedE (h₁.take (k + 1))) *
            transP (rrProdAdv h₁) (List.replicate (k + 1) 0) := by
        rw [hQstep, hPstep, hQeq, hE_succ, neg_add, Real.exp_add]
        have hpos : 0 < 1 + Real.exp εk := by positivity
        field_simp [ne_of_gt hpos]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact ⟨hmem', hPpos', hQeq'⟩
  simpa [List.take_length] using hpref h₁.length le_rfl

/-- **Theorem 5(a) (Unconditional Collapse, eq. (16)):** If a valid **(D2)** odometer `U`
stays finite on `h₁` and on every single-round extension `h₁ ++ [(0, δ_bad)]` with
`δ_bad ∈ [0, δ_g)`, then `U(h₁) ≥ E(h₁) - log(1 / (1 - δ_g))`. -/
theorem product_split_collapse
    {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    {U : Odometer} (hD2 : D2Valid δ_g U)
    (h₁ : Schedule) (hfin1 : U h₁ ≠ ⊤)
    (hfin_ext : ∀ (δ_bad : ℝ) (h0 : 0 ≤ δ_bad) (h1 : δ_bad < δ_g),
      U (h₁ ++ [Param.zeroEps δ_bad h0 (lt_trans h1 hδ1)]) ≠ ⊤) :
    schedE h₁ - Real.log (1 / (1 - δ_g)) ≤ (U h₁).toReal := by
  by_contra hlt
  push_neg at hlt
  have h1mg_pos : 0 < 1 - δ_g := sub_pos.mpr hδ1
  obtain ⟨hmem0, hPpos0, hQeq0⟩ := rrProdAdv_allZero h₁
  let p0 := transP (rrProdAdv h₁) (List.replicate h₁.length 0)
  have hp0 : 0 < p0 := hPpos0
  let u1 := (U h₁).toReal
  have hpos_c : 0 < 1 - Real.exp (u1 + Real.log (1 / (1 - δ_g)) - schedE h₁) := by
    have : Real.exp (u1 + Real.log (1 / (1 - δ_g)) - schedE h₁) < 1 := by
      calc Real.exp (u1 + Real.log (1 / (1 - δ_g)) - schedE h₁)
          < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    linarith
  let c := 1 - Real.exp (u1 + Real.log (1 / (1 - δ_g)) - schedE h₁)
  let η := min (δ_g / 2) ((1 - δ_g) * p0 * c / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_le1 : η ≤ δ_g / 2 := min_le_left _ _
  have hη_le2 : η ≤ (1 - δ_g) * p0 * c / 2 := min_le_right _ _
  let δ_bad := δ_g - η
  have hδ_bad0 : 0 ≤ δ_bad := by linarith
  have hδ_bad_lt : δ_bad < δ_g := by linarith
  have h1mb_pos : 0 < 1 - δ_bad := by linarith
  have hD_ext : schedD [Param.zeroEps δ_bad hδ_bad0 (lt_trans hδ_bad_lt hδ1)] = δ_bad := by
    simp [schedD, schedSurv, Param.zeroEps]
  have hhs := product_split_rr_hs_bound hδ_bad0 hδ_bad_lt hδ1 hD2 h₁
    [Param.zeroEps δ_bad hδ_bad0 (lt_trans hδ_bad_lt hδ1)] hD_ext hfin1
    (hfin_ext δ_bad hδ_bad0 hδ_bad_lt)
  let θ_star := u1 + Real.log (1 / (1 - δ_bad))
  have hsingle : max (transP (rrProdAdv h₁) (List.replicate h₁.length 0) -
      Real.exp θ_star * transQ (rrProdAdv h₁) (List.replicate h₁.length 0)) 0 ≤
      (δ_g - δ_bad) / (1 - δ_bad) :=
    le_trans (Finset.single_le_sum
      (f := fun h => max (transP (rrProdAdv h₁) h - Real.exp θ_star * transQ (rrProdAdv h₁) h) 0)
      (fun _ _ => le_max_right _ _) hmem0) hhs
  have hlog_le : Real.log (1 / (1 - δ_bad)) ≤ Real.log (1 / (1 - δ_g)) := by
    apply Real.log_le_log (div_pos one_pos h1mb_pos)
    exact div_le_div_of_nonneg_left zero_le_one h1mg_pos (by linarith)
  have hexp_le : Real.exp (θ_star - schedE h₁) ≤
      Real.exp (u1 + Real.log (1 / (1 - δ_g)) - schedE h₁) :=
    Real.exp_le_exp.mpr (by linarith)
  have hterm : p0 * c ≤
      transP (rrProdAdv h₁) (List.replicate h₁.length 0) -
      Real.exp θ_star * transQ (rrProdAdv h₁) (List.replicate h₁.length 0) := by
    rw [hQeq0]
    have hcomb : Real.exp θ_star * (Real.exp (-schedE h₁) * p0) =
        Real.exp (θ_star - schedE h₁) * p0 := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    change p0 * c ≤ p0 - Real.exp θ_star * (Real.exp (-schedE h₁) * p0)
    rw [hcomb]
    have : p0 * (1 - Real.exp (u1 + Real.log (1 / (1 - δ_g)) - schedE h₁)) ≤
        p0 * (1 - Real.exp (θ_star - schedE h₁)) := by nlinarith
    linarith
  have hfrac_lt : (δ_g - δ_bad) / (1 - δ_bad) < p0 * c := by
    rw [div_lt_iff₀ h1mb_pos]
    have : δ_g - δ_bad = η := by ring
    rw [this]
    have h1 : η ≤ (1 - δ_g) * (p0 * c) / 2 := by linarith
    have h2 : (1 - δ_g) * (p0 * c) / 2 < (1 - δ_bad) * (p0 * c) := by
      have : 0 < p0 * c := mul_pos hp0 hpos_c
      nlinarith
    linarith
  linarith [le_max_left (transP (rrProdAdv h₁) (List.replicate h₁.length 0) -
    Real.exp θ_star * transQ (rrProdAdv h₁) (List.replicate h₁.length 0)) 0]

/-- Guarded `k = 1` basic-composition odometer attaining eq. (16) with equality on every
`k = 1` pure schedule with `ε₁ ≥ log(1 / (1 - δ_g))`. -/
noncomputable def guardedBasicOdom (δ_g : ℝ) : Odometer :=
  fun s =>
    if schedD s ≤ δ_g then
      match s with
      | [p] =>
        if p.delta = 0 then ENNReal.ofReal (p.eps - Real.log (1 / (1 - δ_g)))
        else ENNReal.ofReal p.eps
      | _ => ENNReal.ofReal (schedE s)
    else ⊤

/-- **Theorem 5(a) (Sharpness of eq. (16)):** `guardedBasicOdom δ_g` is a valid **(D2)**
odometer and attains `U([⟨ε₁, 0⟩]) = ε₁ - log(1 / (1 - δ_g))` for every `ε₁ ≥ log(1 / (1 - δ_g))`. -/
theorem product_split_collapse_sharp_witness
    {δ_g : ℝ} (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1) :
    D2Valid δ_g (guardedBasicOdom δ_g) ∧
    ∀ (ε₁ : ℝ) (hε : Real.log (1 / (1 - δ_g)) ≤ ε₁),
      (guardedBasicOdom δ_g [Param.pure ε₁ (le_trans
        (Real.log_nonneg ((one_le_div (sub_pos.mpr hδ1)).mpr (by linarith))) hε)]).toReal =
        ε₁ - Real.log (1 / (1 - δ_g)) := by
  have hδ0' : 0 ≤ δ_g := le_of_lt hδ0
  have h1m_pos : 0 < 1 - δ_g := sub_pos.mpr hδ1
  have hlog_nn : 0 ≤ Real.log (1 / (1 - δ_g)) :=
    Real.log_nonneg ((one_le_div h1m_pos).mpr (by linarith))
  refine ⟨?_, ?_⟩
  · intro A stop T S hsub hfin
    by_cases hδ1_zero : (A.param []).delta = 0
    · by_cases hT0 : T = 0
      · subst hT0
        have hsub0 : S ⊆ {[]} := by simpa [stoppedLeaves] using hsub
        by_cases hmem : [] ∈ S
        · have hSeq : S = {[]} := Finset.Subset.antisymm hsub0 (Finset.singleton_subset_iff.mpr hmem)
          subst hSeq
          simp [transP, transQ, sched, guardedBasicOdom, schedD_nil, hδ0', schedE_nil]
        · have hSeq : S = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx
            have hx0 : x = [] := Finset.mem_singleton.mp (hsub0 hx)
            exact hmem (hx0 ▸ hx)
          subst hSeq; simp [hδ0']
      · by_cases hstop0 : stop [] = true
        · have hleaves0 : ∀ n, stoppedLeaves A stop n = {[]} := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              unfold stoppedLeaves; rw [ih]; simp [hstop0]
          rw [hleaves0 T] at hsub
          by_cases hmem : [] ∈ S
          · have hSeq : S = {[]} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
            subst hSeq
            simp [transP, transQ, sched, guardedBasicOdom, schedD_nil, hδ0', schedE_nil]
          · have hSeq : S = ∅ := by
              ext x; simp only [Finset.notMem_empty, iff_false]
              intro hx; exact hmem ((Finset.mem_singleton.mp (hsub hx)) ▸ hx)
            subst hSeq; simp [hδ0']
        · have hTpos : 1 ≤ T := Nat.pos_of_ne_zero hT0
          obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, (Nat.sub_add_cancel hTpos).symm⟩
          have hpure1 : IsDP (A.param []).eps 0 (A.p []) (A.q []) := by
            have := A.isDP []; rwa [hδ1_zero] at this
          have hpq1 : ∀ y, (A.p []).pmf y ≤ Real.exp (A.param []).eps * (A.q []).pmf y :=
            fun y => ((isDP_zero_iff _ _ _).mp hpure1 y).1
          let supp0 := (A.p []).supp ∪ (A.q []).supp
          have hdecomp : ∀ n, stoppedLeaves A stop (n + 1) =
              supp0.biUnion (fun y₀ =>
                (stoppedLeaves (shiftAdv A [y₀]) (fun h' => stop (h' ++ [y₀])) n).image
                  (· ++ [y₀])) := by
            intro n
            induction n with
            | zero =>
              simp only [stoppedLeaves, hstop0, Bool.false_eq_true, ↓reduceIte,
                Finset.singleton_biUnion, Finset.image_singleton, List.nil_append]
              ext x
              simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton, supp0,
                Finset.mem_union]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
              · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
            | succ n ihn =>
              change (stoppedLeaves A stop (n + 1)).biUnion _ = _
              rw [ihn]
              ext z
              simp only [stoppedLeaves, Finset.mem_biUnion, Finset.mem_image]
              constructor
              · rintro ⟨w, ⟨y₀, hy₀, h', hh', rfl⟩, hz⟩
                refine ⟨y₀, hy₀, ?_⟩
                split_ifs at hz with hs
                · simp only [Finset.mem_singleton] at hz
                  subst hz
                  exact ⟨h', ⟨h', hh', by simp [hs]⟩, rfl⟩
                · simp only [Finset.mem_image] at hz
                  rcases hz with ⟨y, hy, rfl⟩
                  refine ⟨y :: h', ⟨h', hh', ?_⟩, rfl⟩
                  simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
                  exact ⟨y, hy, rfl⟩
              · rintro ⟨y₀, hy₀, z', ⟨h', hh', hz'⟩, rfl⟩
                refine ⟨h' ++ [y₀], ⟨y₀, hy₀, h', hh', rfl⟩, ?_⟩
                split_ifs at hz' with hs
                · simp only [Finset.mem_singleton] at hz'
                  subst hz'
                  simp [hs]
                · simp only [Finset.mem_image] at hz'
                  rcases hz' with ⟨y, hy, rfl⟩
                  simp only [hs, Bool.false_eq_true, ↓reduceIte, Finset.mem_image]
                  exact ⟨y, hy, rfl⟩
          let S_y : ℕ → Finset (List ℕ) := fun y₀ =>
            (stoppedLeaves (shiftAdv A [y₀]) (fun h' => stop (h' ++ [y₀])) T').filter
              (fun h' => h' ++ [y₀] ∈ S)
          have hS_eq : S = supp0.biUnion (fun y₀ => (S_y y₀).image (· ++ [y₀])) := by
            ext z
            simp only [Finset.mem_biUnion, Finset.mem_image, S_y, Finset.mem_filter]
            constructor
            · intro hz
              have hz' := hsub hz
              rw [hdecomp T', Finset.mem_biUnion] at hz'
              rcases hz' with ⟨y₀, hy₀, hz'⟩
              rw [Finset.mem_image] at hz'
              rcases hz' with ⟨h', hh', rfl⟩
              exact ⟨y₀, hy₀, h', ⟨hh', hz⟩, rfl⟩
            · rintro ⟨_, _, _, ⟨_, hz⟩, rfl⟩; exact hz
          have hdisj_y : ∀ y₁ ∈ supp0, ∀ y₂ ∈ supp0, y₁ ≠ y₂ →
              Disjoint ((S_y y₁).image (· ++ [y₁])) ((S_y y₂).image (· ++ [y₂])) := by
            intro y₁ _ y₂ _ hne
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            rw [Finset.mem_image] at hz1 hz2
            rcases hz1 with ⟨h₁, _, rfl⟩
            rcases hz2 with ⟨h₂, _, h2⟩
            have := congrArg List.getLast? h2
            simp [List.getLast?_concat] at this
            exact hne this.symm
          have hshift_transP : ∀ y₀ h',
              transP A (h' ++ [y₀]) = (A.p []).pmf y₀ * transP (shiftAdv A [y₀]) h' := by
            intro y₀ h'
            induction h' with
            | nil => simp [transP]
            | cons y h' ih =>
              simp only [List.cons_append, transP, ih, shiftAdv]; ring
          have hshift_transQ : ∀ y₀ h',
              transQ A (h' ++ [y₀]) = (A.q []).pmf y₀ * transQ (shiftAdv A [y₀]) h' := by
            intro y₀ h'
            induction h' with
            | nil => simp [transQ]
            | cons y h' ih =>
              simp only [List.cons_append, transQ, ih, shiftAdv]; ring
          have hshift_sched : ∀ y₀ h',
              sched A (h' ++ [y₀]) = A.param [] :: sched (shiftAdv A [y₀]) h' := by
            intro y₀ h'
            induction h' with
            | nil => simp [sched]
            | cons y h' ih =>
              simp only [List.cons_append, sched, ih, shiftAdv]
          have hbranch : ∀ y₀ ∈ supp0,
              ∑ z ∈ (S_y y₀).image (· ++ [y₀]),
                (transP A z - Real.exp (guardedBasicOdom δ_g (sched A z)).toReal * transQ A z) ≤
              δ_g * (A.p []).pmf y₀ := by
            intro y₀ _
            rw [Finset.sum_image (fun a _ b _ hab => List.append_inj_left' hab rfl)]
            by_cases hstop1 : stop [y₀] = true ∨ T' = 0
            · have hleaves1 : stoppedLeaves (shiftAdv A [y₀]) (fun h' => stop (h' ++ [y₀])) T' = {[]} := by
                rcases hstop1 with hstop1 | rfl
                · have hgen : ∀ n, stoppedLeaves (shiftAdv A [y₀]) (fun h' => stop (h' ++ [y₀])) n = {[]} := by
                    intro n
                    induction n with
                    | zero => rfl
                    | succ n ih => unfold stoppedLeaves; rw [ih]; simp [hstop1]
                  exact hgen T'
                · rfl
              have hSy_sub : S_y y₀ ⊆ {[]} := by
                intro h' hh'; rw [← hleaves1]; exact (Finset.mem_filter.mp hh').1
              by_cases hmem : [] ∈ S_y y₀
              · have hSy_eq : S_y y₀ = {[]} :=
                  Finset.Subset.antisymm hSy_sub (Finset.singleton_subset_iff.mpr hmem)
                rw [hSy_eq, Finset.sum_singleton]
                simp only [List.nil_append, transP, transQ, one_mul, sched, List.nil_append]
                have hD1 : schedD [A.param []] = 0 := by
                  simp [schedD, schedSurv, hδ1_zero]
                have hU1 : (guardedBasicOdom δ_g [A.param []]).toReal ≥
                    (A.param []).eps - Real.log (1 / (1 - δ_g)) := by
                  simp only [guardedBasicOdom, hD1, hδ0', ↓reduceIte, hδ1_zero]
                  by_cases hpos : 0 ≤ (A.param []).eps - Real.log (1 / (1 - δ_g))
                  · rw [ENNReal.toReal_ofReal hpos]
                  · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.mp hpos)), ENNReal.toReal_zero]
                    linarith
                have hexp_ge : (1 - δ_g) * Real.exp (A.param []).eps ≤
                    Real.exp (guardedBasicOdom δ_g [A.param []]).toReal := by
                  calc (1 - δ_g) * Real.exp (A.param []).eps
                      = Real.exp ((A.param []).eps - Real.log (1 / (1 - δ_g))) := by
                        rw [Real.exp_sub, Real.exp_log (div_pos one_pos h1m_pos)]; field_simp
                    _ ≤ Real.exp (guardedBasicOdom δ_g [A.param []]).toReal :=
                        Real.exp_le_exp.mpr hU1
                have hp1 := hpq1 y₀
                have hqnn := (A.q []).nonneg y₀
                nlinarith
              · have hSy_eq : S_y y₀ = ∅ := by
                  ext x; simp only [Finset.notMem_empty, iff_false]
                  intro hx; exact hmem ((Finset.mem_singleton.mp (hSy_sub hx)) ▸ hx)
                rw [hSy_eq, Finset.sum_empty]
                exact mul_nonneg hδ0' ((A.p []).nonneg y₀)
            · push_neg at hstop1
              obtain ⟨hstop_f, hT'_ne⟩ := hstop1
              have hstop_eq_f : stop [y₀] = false := by
                cases h : stop [y₀] <;> simp_all
              have hne_nil : ∀ h' ∈ S_y y₀, h' ≠ [] := by
                intro h' hh'
                have hh'_mem := (Finset.mem_filter.mp hh').1
                obtain ⟨T'', rfl⟩ : ∃ T'', T' = T'' + 1 :=
                  ⟨T' - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hT'_ne)).symm⟩
                have hnonempty : ∀ n, ∀ x ∈ stoppedLeaves (shiftAdv A [y₀])
                    (fun h => stop (h ++ [y₀])) (n + 1), x ≠ [] := by
                  intro n
                  induction n with
                  | zero =>
                    intro x hx
                    simp only [stoppedLeaves, Finset.singleton_biUnion, List.nil_append,
                      hstop_eq_f, Bool.false_eq_true, ↓reduceIte, Finset.mem_image] at hx
                    rcases hx with ⟨y, _, rfl⟩; simp
                  | succ n ihn =>
                    intro x hx
                    unfold stoppedLeaves at hx
                    rw [Finset.mem_biUnion] at hx
                    rcases hx with ⟨w, hw, hx⟩
                    split_ifs at hx
                    · simp only [Finset.mem_singleton] at hx; rw [hx]; exact ihn w hw
                    · simp only [Finset.mem_image] at hx
                      rcases hx with ⟨y, _, rfl⟩; simp
                exact hnonempty T'' h' hh'_mem
              have hU_shift : ∀ h' ∈ S_y y₀,
                  (guardedBasicOdom δ_g (sched A (h' ++ [y₀]))).toReal =
                    (A.param []).eps + schedE (sched (shiftAdv A [y₀]) h') ∧
                  schedD (sched (shiftAdv A [y₀]) h') ≤ δ_g := by
                intro h' hh'
                have hfin_h := hfin (h' ++ [y₀]) (Finset.mem_filter.mp hh').2
                rw [hshift_sched y₀ h'] at hfin_h ⊢
                have hD_eq : schedD (A.param [] :: sched (shiftAdv A [y₀]) h') =
                    schedD (sched (shiftAdv A [y₀]) h') := by
                  simp [schedD, schedSurv, hδ1_zero]
                have hDle : schedD (A.param [] :: sched (shiftAdv A [y₀]) h') ≤ δ_g := by
                  by_contra hgt
                  simp [guardedBasicOdom, hgt] at hfin_h
                refine ⟨?_, hD_eq ▸ hDle⟩
                have hsched_ne : sched (shiftAdv A [y₀]) h' ≠ [] := by
                  have hne := hne_nil h' hh'
                  cases h' with
                  | nil => exact absurd rfl hne
                  | cons y h'' => simp [sched]
                simp only [guardedBasicOdom, hDle, ↓reduceIte]
                cases hs : sched (shiftAdv A [y₀]) h' with
                | nil => exact absurd hs hsched_ne
                | cons p2 ps2 =>
                  rw [ENNReal.toReal_ofReal (schedE_nonneg _)]
                  simp [schedE]
              have hshift_bound : ∑ h' ∈ S_y y₀,
                  (transP (shiftAdv A [y₀]) h' -
                    Real.exp (schedE (sched (shiftAdv A [y₀]) h')) * transQ (shiftAdv A [y₀]) h') ≤ δ_g := by
                have hbasic := basic_slack_d2_zero hδ0 hδ1 (shiftAdv A [y₀])
                  (fun h' => stop (h' ++ [y₀])) T' (S_y y₀) (Finset.filter_subset _ _)
                  (fun h' hh' => by simp [shiftedBasicOdometer, (hU_shift h' hh').2])
                rw [Finset.sum_sub_distrib]
                convert hbasic using 2
                apply Finset.sum_congr rfl
                intro h' hh'
                simp [shiftedBasicOdometer, (hU_shift h' hh').2,
                  ENNReal.toReal_ofReal (schedE_nonneg _)]
              calc ∑ h' ∈ S_y y₀,
                    (transP A (h' ++ [y₀]) -
                      Real.exp (guardedBasicOdom δ_g (sched A (h' ++ [y₀]))).toReal *
                        transQ A (h' ++ [y₀]))
                  ≤ ∑ h' ∈ S_y y₀, (A.p []).pmf y₀ *
                      (transP (shiftAdv A [y₀]) h' -
                        Real.exp (schedE (sched (shiftAdv A [y₀]) h')) *
                          transQ (shiftAdv A [y₀]) h') := by
                    apply Finset.sum_le_sum
                    intro h' hh'
                    rw [hshift_transP y₀ h', hshift_transQ y₀ h', (hU_shift h' hh').1,
                      Real.exp_add]
                    have hp1 := hpq1 y₀
                    have hqnn := transQ_nonneg (shiftAdv A [y₀]) h'
                    have henn := Real.exp_nonneg (schedE (sched (shiftAdv A [y₀]) h'))
                    have hprod : 0 ≤ Real.exp (schedE (sched (shiftAdv A [y₀]) h')) *
                        transQ (shiftAdv A [y₀]) h' := mul_nonneg henn hqnn
                    nlinarith
                _ = (A.p []).pmf y₀ * ∑ h' ∈ S_y y₀,
                      (transP (shiftAdv A [y₀]) h' -
                        Real.exp (schedE (sched (shiftAdv A [y₀]) h')) *
                          transQ (shiftAdv A [y₀]) h') := by rw [← Finset.mul_sum]
                _ ≤ (A.p []).pmf y₀ * δ_g :=
                    mul_le_mul_of_nonneg_left hshift_bound ((A.p []).nonneg y₀)
                _ = δ_g * (A.p []).pmf y₀ := mul_comm _ _
          rw [← Finset.sum_sub_distrib, hS_eq, Finset.sum_biUnion hdisj_y]
          calc ∑ y₀ ∈ supp0, ∑ z ∈ (S_y y₀).image (· ++ [y₀]),
                (transP A z - Real.exp (guardedBasicOdom δ_g (sched A z)).toReal * transQ A z)
              ≤ ∑ y₀ ∈ supp0, δ_g * (A.p []).pmf y₀ := Finset.sum_le_sum hbranch
            _ = δ_g * ∑ y₀ ∈ supp0, (A.p []).pmf y₀ := by rw [← Finset.mul_sum]
            _ = δ_g * 1 := by rw [(A.p []).sum_of_subset Finset.subset_union_left]
            _ = δ_g := mul_one δ_g
    · have hU_eq : ∀ h ∈ S, (guardedBasicOdom δ_g (sched A h)).toReal = schedE (sched A h) ∧
          schedD (sched A h) ≤ δ_g := by
        intro h hh
        have hfin_h := hfin h hh
        have hDle : schedD (sched A h) ≤ δ_g := by
          by_contra hgt
          simp [guardedBasicOdom, hgt] at hfin_h
        refine ⟨?_, hDle⟩
        simp only [guardedBasicOdom, hDle, ↓reduceIte]
        cases hs : sched A h with
        | nil => simp [schedE_nil]
        | cons p ps =>
          cases ps with
          | nil =>
            have hp : p = A.param [] := by
              cases h with
              | nil => simp [sched] at hs
              | cons y h' =>
                have hhd : ∀ l : List ℕ, ∀ y : ℕ, (sched A (y :: l)).head? = some (A.param []) := by
                  intro l
                  induction l with
                  | nil => intro y; simp [sched]
                  | cons y' l ih =>
                    intro y
                    simp only [sched]
                    rw [List.head?_append_of_ne_nil]
                    · exact ih y'
                    · intro he; simp at he
                have := hhd h' y
                rw [hs] at this
                exact Option.some.inj this
            rw [hp]
            simp only [hδ1_zero, ↓reduceIte, schedE, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero]
            exact ENNReal.toReal_ofReal (A.param []).eps_nonneg
          | cons p2 ps2 =>
            exact ENNReal.toReal_ofReal (schedE_nonneg _)
      have hbasic := basic_slack_d2_zero hδ0 hδ1 A stop T S hsub
        (fun h hh => by simp [shiftedBasicOdometer, (hU_eq h hh).2])
      convert hbasic using 2
      apply Finset.sum_congr rfl
      intro h hh
      rw [(hU_eq h hh).1]
      simp [shiftedBasicOdometer, (hU_eq h hh).2, ENNReal.toReal_ofReal (schedE_nonneg _)]
  · intro ε₁ hε
    have hD1 : schedD [Param.pure ε₁ (le_trans hlog_nn hε)] = 0 := by
      simp [schedD, schedSurv, Param.pure]
    simp only [guardedBasicOdom, hD1, hδ0', ↓reduceIte]
    simp only [Param.pure, ↓reduceIte]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr hε)

end InfoTheory.PaperProofs.DpAdaptiveOdometerBounds
