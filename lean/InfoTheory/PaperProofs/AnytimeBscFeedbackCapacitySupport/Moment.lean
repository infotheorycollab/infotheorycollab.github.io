import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.GreedyAndTwoSlopeMgf

/-!
A finite-horizon Bellman proof of the two-slope moment estimate.
The increasing limit of truncated moments includes the tail of nontermination.
-/
namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

noncomputable section
variable {X : Type*}

/-- Conditional expectation of 2^(θ min(τ,n)), by the first channel use. -/
def truncMoment (q θ : ℝ) (stop : X → Prop) [DecidablePred stop] (good bad : X → X) :
    ℕ → X → ℝ
  | 0, _ => 1
  | n+1, x => if stop x then 1 else (2 : ℝ)^θ *
      ((1-q) * truncMoment q θ stop good bad n (good x) +
        q * truncMoment q θ stop good bad n (bad x))

def momentCoeff (s l d A : ℝ) : ℝ :=
  (2 : ℝ)^((2*s-l)*d) / (1-(2 : ℝ)^(-(1-s-l)*d)) * (2 : ℝ)^(l*A)

private lemma moment_pair {s l d A : ℝ} (hd : 0 < d) (hA : d ≤ A)
    (hl : 0 < l) (hls : l < s) (hsl : s+l < 1) :
    let c := momentCoeff s l d A
    let U := fun z : ℝ => c * (2 : ℝ)^(-s*z)
    let V := fun z : ℝ => c * (2 : ℝ)^(-(1-l)*z) + (2 : ℝ)^(l*(A+d)) * (2 : ℝ)^(-l*z)
    0 < c ∧ (∀ z, z ≤ 2*d → 1 ≤ U z) ∧ (∀ z, z ≤ A+d → 1 ≤ V z) ∧
    (∀ z, z ≤ 0 → U z ≤ V z) ∧ (∀ z, d ≤ z → z ≤ 2*d → V z ≤ U z) ∧
    (∀ z, d ≤ z → V z ≤ c) := by
  intro c U V
  let r := (2 : ℝ)^(-(1-s-l)*d)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (by linarith) hd)
  have hs := hl.trans hls
  have hc : 0 < c := mul_pos (div_pos (by positivity) (sub_pos.mpr hr1)) (by positivity)
  have hc' : (1-r)*c = (2 : ℝ)^((2*s-l)*d + l*A) := by
    rw [Real.rpow_add (by norm_num)]
    unfold c momentCoeff
    change (1-r)*(_ / (1-r) * _) = _
    field_simp [show 1-r ≠ 0 by linarith]
  have hvu (z : ℝ) (hz : d ≤ z) (hz' : z ≤ 2*d) : V z ≤ U z := by
    have h1 : c * (2 : ℝ)^(-(1-l)*z) ≤ r * U z := by
      unfold U
      rw [mul_left_comm r, show r = (2 : ℝ)^(-(1-s-l)*d) by rfl,
        ← Real.rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith)) hc.le
    have h2 : (2 : ℝ)^(l*(A+d)) * (2 : ℝ)^(-l*z) ≤ (1-r)*U z := by
      unfold U
      rw [← mul_assoc, hc', ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    unfold V
    linarith
  refine ⟨hc, ?_, ?_, ?_, hvu, ?_⟩
  · intro z hz
    have h : 1 ≤ (1-r)*U z := by
      unfold U
      rw [← mul_assoc, hc', ← Real.rpow_add (by norm_num)]
      exact Real.one_le_rpow (by norm_num) (by nlinarith)
    have hu : 0 < U z := mul_pos hc (by positivity)
    nlinarith
  · intro z hz
    unfold V
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← Real.rpow_add (by norm_num)]
    exact Real.one_le_rpow (by norm_num) (by nlinarith)
  · intro z hz
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hc.le) (by positivity)
    nlinarith
  · intro z hz
    have hv : V z ≤ V d := by
      unfold V
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) hc.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by nlinarith)) (by positivity))
    refine hv.trans ((hvu d le_rfl (by linarith)).trans ?_)
    exact mul_le_of_le_one_right hc.le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by nlinarith))

private lemma exponential_walk {q θ l d : ℝ} (h :
    (1-q) * (2 : ℝ)^(-l*d) + q * (2 : ℝ)^(l*d) = (2 : ℝ)^(-θ)) (z : ℝ) :
    (2 : ℝ)^θ * ((1-q) * (2 : ℝ)^(-l*(z+d)) + q * (2 : ℝ)^(-l*(z-d))) =
      (2 : ℝ)^(-l*z) := by
  rw [show -l*(z+d) = -l*z + -l*d by ring, show -l*(z-d) = -l*z+l*d by ring,
    Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
  calc
    _ = (2 : ℝ)^θ * ((1-q) * (2 : ℝ)^(-l*d) + q * (2 : ℝ)^(l*d)) * (2 : ℝ)^(-l*z) := by ring
    _ = _ := by rw [h, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]

theorem truncated_moment_bound {q θ s l d A : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hd : 0 < d) (hA : d ≤ A) (hl : 0 < l) (hls : l < s) (hsl : s+l < 1)
    (stop : X → Prop) [DecidablePred stop] (good bad : X → X) (z : X → ℝ)
    (hst : ∀ x, ¬stop x → z x < A)
    (hstep : ∀ x, z (good x) ≤ z x + d ∧ z (bad x) ≤ z x + d)
    (hglobal : ∀ x, (2 : ℝ)^θ * ((1-q) * (2 : ℝ)^(-s*z (good x)) +
      q * (2 : ℝ)^(-s*z (bad x))) ≤ (2 : ℝ)^(-s*z x))
    (hiso : ∀ x, 0 < z x → z (good x) = z x + d ∧ z (bad x) = z x - d)
    (hroot : ∀ t ∈ ({l,1-l} : Set ℝ),
      (1-q) * (2 : ℝ)^(-t*d) + q * (2 : ℝ)^(t*d) = (2 : ℝ)^(-θ))
    (n : ℕ) (x : X) :
    truncMoment q θ stop good bad n x ≤ momentCoeff s l d A * max 1 ((2 : ℝ)^(-s*z x)) := by
  let c := momentCoeff s l d A
  let U := fun v : ℝ => c * (2 : ℝ)^(-s*v)
  let V := fun v : ℝ => c * (2 : ℝ)^(-(1-l)*v) + (2 : ℝ)^(l*(A+d)) * (2 : ℝ)^(-l*v)
  obtain ⟨hc, hu, hv, huv, hvu, hvc⟩ := moment_pair hd hA hl hls hsl
  let F := truncMoment q θ stop good bad
  have hh : ∀ m y, (z y ≤ 2*d → F m y ≤ U (z y)) ∧
      (z y ≤ A+d → F m y ≤ V (z y)) ∧ (A ≤ z y → F m y = 1) := by
    intro m
    induction m with
    | zero => exact fun y => ⟨hu _, hv _, fun _ => rfl⟩
    | succ m ih =>
      intro y
      unfold F
      rw [truncMoment]
      split_ifs with hh
      · exact ⟨hu _, hv _, fun _ => rfl⟩
      have hlow (hy : z y ≤ d) :
          (2 : ℝ)^θ * ((1-q)* F m (good y) + q * F m (bad y)) ≤ U (z y) := by
        have hg := (ih (good y)).1 (by linarith [(hstep y).1])
        have hb := (ih (bad y)).1 (by linarith [(hstep y).2])
        refine (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1-q))
          (mul_le_mul_of_nonneg_left hb hq.le)) (by positivity : 0 ≤ (2 : ℝ)^θ)).trans ?_
        unfold U
        linarith [mul_le_mul_of_nonneg_left (hglobal y) hc.le]
      have hhigh (hy : 0 < z y) :
          (2 : ℝ)^θ * ((1-q)* F m (good y) + q * F m (bad y)) ≤ V (z y) := by
        have hg := (ih (good y)).2.1 (by linarith [(hstep y).1, hst y hh])
        have hb := (ih (bad y)).2.1 (by linarith [(hstep y).2, hst y hh])
        refine (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ 1-q))
          (mul_le_mul_of_nonneg_left hb hq.le)) (by positivity : 0 ≤ (2 : ℝ)^θ)).trans ?_
        rw [(hiso y hy).1, (hiso y hy).2]
        unfold V
        linarith [congrArg (fun a : ℝ => c*a) (exponential_walk (hroot (1-l) (by simp)) (z y)),
          congrArg (fun a : ℝ => (2 : ℝ)^(l*(A+d))*a) (exponential_walk (hroot l (by simp)) (z y))]
      refine ⟨fun hy => ?_, fun _ => ?_, fun hy => False.elim ((hst y hh).not_ge hy)⟩
      · rcases le_total (z y) d with h | h
        · exact hlow h
        · exact (hhigh (hd.trans_le h)).trans (hvu _ h hy)
      · rcases le_or_gt (z y) 0 with h | h
        · exact (hlow (h.trans hd.le)).trans (huv _ h)
        · exact hhigh h
  have hm := hh n x
  rcases le_total (z x) d with h | h
  · exact (hm.1 (by linarith)).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le)
  refine le_trans (b := c) ?_ (le_mul_of_one_le_right hc.le (le_max_left _ _))
  rcases le_total (z x) A with h' | h'
  · exact (hm.2.1 (by linarith)).trans (hvc _ h)
  change F n x ≤ c
  rw [hm.2.2 h']
  exact (hv d (by linarith)).trans (hvc d le_rfl)

/-- Positive, unnormalised posterior weights. The common Bayes normaliser
cancels from every ratio and every comparison of cut weights. -/
abbrev Weights (M : Type*) := {w : M → ℝ // ∀ i, 0 < w i}

variable {M : Type*} [Fintype M] [DecidableEq M] [Nontrivial M]

def rival (η : ℝ) (u : M) (w : Weights M) :=
  ∑ v ∈ Finset.univ.erase u, (w.val v / w.val u)^η

def packetStop (A : M → ℝ) (w : Weights M) : Prop :=
  ∃ u, A u ≤ -log2 (rival 1 u w)

/-- Bayes update by the output likelihoods, with opposite-to-same ratio a. -/
def updateWeights (cut : Weights M → M → Bool) (u : M) {a : ℝ}
    (ha : 0 < a) (w : Weights M) : Weights M :=
  ⟨fun v => w.val v * (if cut w u ≠ cut w v then a else 1) / (1+a),
   fun v => div_pos (mul_pos (w.property v) (by split_ifs <;> positivity)) (by positivity)⟩

lemma rival_pos (η : ℝ) (u : M) (w : Weights M) : 0 < rival η u w := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (div_pos (w.property i) (w.property u)) _)
    ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩

private lemma rival_subadditive {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (u : M) (w : Weights M) : (rival 1 u w)^η ≤ rival η u w := by
  unfold rival
  simp only [Real.rpow_one]
  induction Finset.univ.erase u using Finset.induction_on with
  | empty => simp [Real.zero_rpow hη.ne']
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (div_pos (w.property i) (w.property u)).le
      (Finset.sum_nonneg fun j _ => (div_pos (w.property j) (w.property u)).le) hη.le hη1).trans
      (add_le_add_right ih _)

private lemma rival_split {η : ℝ} (cut : Weights M → M → Bool)
    (hcut : ∀ w : Weights M, IsValidCut (fun i => w.val i ^ η) (cut w))
    (u : M) (w : Weights M) :
    ∃ h : ℝ, 1/2 ≤ h ∧ h ≤ 1 ∧ (rival η u w < 1 → h = 1) ∧
      ∀ {a : ℝ} (ha : 0 < a), rival η u (updateWeights cut u ha w) =
        (1-h+h*a^η) * rival η u w := by
  let t := Finset.univ.erase u
  let W := fun v => w.val v ^ η
  let T := ∑ v ∈ t, W v
  let O := ∑ v ∈ t, if cut w u ≠ cut w v then W v else 0
  have hw (i) : 0 < W i := Real.rpow_pos_of_pos (w.property _) _
  have hT : 0 < T := by
    obtain ⟨v,hv⟩ := exists_ne u
    exact Finset.sum_pos (fun i _ => hw i) ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩⟩
  have hr : rival η u w = T / W u := by
    unfold T W rival t
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Real.div_rpow (w.property i).le (w.property u).le _
  refine ⟨O / T, (le_div_iff₀ hT).mpr ?_, (div_le_one hT).mpr ?_, ?_, ?_⟩
  · have h : T / 2 ≤ O := (hcut w).1 u
    linarith
  · exact Finset.sum_le_sum fun i _ => by split_ifs <;> first | exact le_rfl | exact (hw i).le
  · intro h
    rw [hr, div_lt_one (hw u)] at h
    have ho : O = T := by
      refine Finset.sum_congr rfl fun i hi => if_pos ?_
      exact fun he => (Finset.ne_of_mem_erase hi) (((hcut w).2 u h i).mp he.symm)
    rw [ho, div_self hT.ne']
  · intro a ha
    rw [hr]
    calc
      _ = (T - O + O * a^η) / W u := by
        unfold T O
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [updateWeights, ne_eq, not_true_eq_false, ↓reduceIte, mul_one, W]
        rw [div_div_div_cancel_right₀ (by positivity : (1+a) ≠ 0)]
        split_ifs
        · rw [mul_one, sub_zero, zero_mul, add_zero, Real.div_rpow (w.property _).le (w.property _).le]
        · rw [Real.div_rpow (mul_pos (w.property _) ha).le (w.property _).le,
            Real.mul_rpow (w.property _).le ha.le, sub_self, zero_add]
      _ = _ := by field_simp [hT.ne', (hw u).ne']

private lemma pow_log₂ {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [Real.rpow_def_of_pos (by norm_num), log2, mul_div_cancel₀ _ log2_pos_denom.ne', Real.exp_log hx]

private lemma walk_eq_A {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) (t : ℝ) :
    (1-q) * (2 : ℝ)^(-t*ell_bsc q) + q * (2 : ℝ)^(t*ell_bsc q) = A_cut q t := by
  have hp : 0 < 1-q := by linarith
  rw [show -t*ell_bsc q = ell_bsc q * (-t) by ring, mul_comm t,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ell_bsc, pow_log₂ (div_pos hp hq0), Real.div_rpow hp.le hq0.le, Real.div_rpow hp.le hq0.le,
    Real.rpow_neg hp.le, Real.rpow_neg hq0.le, A_cut, Real.rpow_sub hp,
    Real.rpow_sub hq0, Real.rpow_one, Real.rpow_one]
  field_simp

open Classical in
/-- The nonnegative extended expectation is the supremum of truncated moments.
We use the order statement below so divergence cannot be mistaken for a real zero. -/
def PacketMomentLE (q θ : ℝ) (hq : 0 < q) (hq' : q < 1/2) (A : M → ℝ)
    (cut : Weights M → M → Bool) (u : M) (π : Weights M) (B : ℝ) : Prop :=
  ∀ n, truncMoment q θ (packetStop A)
    (updateWeights cut u (div_pos hq (by linarith : 0 < 1-q)))
    (updateWeights cut u (div_pos (by linarith : 0 < 1-q) hq)) n π ≤ B

/-- Theorem 3, for any half-cut rule with dominant-message isolation. -/
theorem packet_mgf {q ρ s θ : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s < 1) (hsρ : s ≤ ρ)
    (hθ : 0 < θ) (hE : θ < E_cut q ρ s)
    (A : M → ℝ) (hA : ∀ i, ell_bsc q ≤ A i)
    (cut : Weights M → M → Bool)
    (hcut : ∀ w : Weights M, IsValidCut (fun i => w.val i ^ (s/ρ)) (cut w))
    (u : M) (π : Weights M) :
    PacketMomentLE q θ hq hq' A cut u π
      (momentCoeff s (lambda2_bsc q θ) (ell_bsc q) (A u) * max 1 ((rival (s/ρ) u π)^ρ)) := by
  classical
  have hp : 0 < 1-q := by linarith
  have hd := ell_bsc_pos hq hq'
  have hη := div_pos hs hρ
  obtain ⟨hD, hls, hsl⟩ := lem_root_order_b hq hq' hρ hs hs1 hθ hE
  obtain ⟨hl, he⟩ := lambda2_spec hq hq' hθ hD
  let z := fun w : Weights M => -log2 (rival (s/ρ) u w) / (s/ρ)
  let good := updateWeights cut u (div_pos hq hp)
  let bad := updateWeights cut u (div_pos hp hq)
  have hz (w : Weights M) : (2 : ℝ)^(-s*z w) = (rival (s/ρ) u w)^ρ := by
    have heq : -s*z w = log2 (rival (s/ρ) u w) * ρ := by unfold z; field_simp
    rw [heq, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), pow_log₂ (rival_pos _ _ _)]
  have hst (w) (h : ¬packetStop A w) : z w < A u := by
    have hv := rival_subadditive hη ((div_le_one hρ).mpr hsρ) u w
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos (rival_pos _ _ _) _) hv
    rw [log2_rpow (rival_pos _ _ _)] at hlog
    have hlt : -log2 (rival 1 u w) < A u := lt_of_not_ge fun hh => h ⟨u, hh⟩
    exact (div_lt_iff₀ hη).mpr (by nlinarith)
  have hinc (w : Weights M) {a : ℝ} (ha : 0 < a)
      (heq : rival (s/ρ) u (updateWeights cut u ha w) = a^(s/ρ) * rival (s/ρ) u w) :
      z (updateWeights cut u ha w) = z w - log2 a := by
    unfold z
    rw [heq, log2_mul (by positivity) (rival_pos _ _ _).ne', log2_rpow ha]
    field_simp
    ring
  have hlog : log2 (q / (1-q)) = -ell_bsc q := by
    rw [show q / (1-q) = ((1-q)/q)⁻¹ by rw [inv_div], log2_inv]; rfl
  have hstep (w) : z (good w) ≤ z w + ell_bsc q ∧ z (bad w) ≤ z w + ell_bsc q := by
    obtain ⟨h, hlo, hhi, _, hupdate⟩ := rival_split cut hcut u w
    have h1 : (q / (1-q))^(s/ρ) ≤ 1 :=
      Real.rpow_le_one (div_pos hq hp).le ((div_le_one hp).mpr (by linarith)) hη.le
    have h2 : 1 ≤ ((1-q)/q)^(s/ρ) :=
      Real.one_le_rpow ((one_le_div hq).mpr (by linarith)) hη.le
    have hu {a : ℝ} (ha : 0 < a) (hle : (q/(1-q))^(s/ρ) ≤ a^(s/ρ)) :
        z (updateWeights cut u ha w) ≤ z w + ell_bsc q := by
      have hh : (q/(1-q))^(s/ρ) * rival (s/ρ) u w ≤ rival (s/ρ) u (updateWeights cut u ha w) := by
        rw [hupdate ha]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (rival_pos _ _ _).le
      have hh' := log2_le_log2 (mul_pos (by positivity) (rival_pos _ _ _)) hh
      rw [log2_mul (by positivity) (rival_pos _ _ _).ne', log2_rpow (div_pos hq hp), hlog] at hh'
      unfold z
      rw [div_le_iff₀ hη, add_mul, div_mul_cancel₀ _ hη.ne']
      linarith
    exact ⟨hu (div_pos hq hp) le_rfl, hu (div_pos hp hq) (h1.trans h2)⟩
  have hiso (w) (hw : 0 < z w) :
      z (good w) = z w + ell_bsc q ∧ z (bad w) = z w - ell_bsc q := by
    obtain ⟨h, _, _, hh, hu⟩ := rival_split cut hcut u w
    have hlt : rival (s/ρ) u w < 1 := by
      by_contra! hle
      have hn := log2_le_log2 one_pos hle
      rw [log2_one] at hn
      exact hw.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) hη.le)
    rw [hh hlt] at hu
    simp only [sub_self, zero_add, one_mul] at hu
    exact ⟨by unfold good; rw [hinc w (div_pos hq hp) (hu _), hlog, sub_neg_eq_add],
      hinc w (div_pos hp hq) (hu _)⟩
  have hglob (w) : (2 : ℝ)^θ * ((1-q) * (2 : ℝ)^(-s*z (good w)) +
      q * (2 : ℝ)^(-s*z (bad w))) ≤ (2 : ℝ)^(-s*z w) := by
    obtain ⟨h, hlo, hhi, _, hu⟩ := rival_split cut hcut u w
    have hn {a : ℝ} (ha : 0 < a) : 0 ≤ 1-h+h*a^(s/ρ) :=
      add_nonneg (sub_nonneg.mpr hhi) (mul_nonneg (by linarith) (by positivity))
    unfold good bad
    rw [hz, hz, hz, hu, hu, Real.mul_rpow (hn (div_pos hq hp)) (rival_pos _ _ _).le,
      Real.mul_rpow (hn (div_pos hp hq)) (rival_pos _ _ _).le,
      ← mul_assoc, ← mul_assoc q, ← add_mul, ← mul_assoc]
    apply mul_le_of_le_one_left (Real.rpow_nonneg (rival_pos _ _ _).le _)
    have hcon := (g_contraction_le hq hq' hρ hs hs1 hlo hhi).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hE.le))
    refine (mul_le_mul_of_nonneg_left hcon (by positivity : 0 ≤ (2 : ℝ)^θ)).trans ?_
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have hroot : ∀ t ∈ ({lambda2_bsc q θ,1-lambda2_bsc q θ} : Set ℝ),
      (1-q) * (2 : ℝ)^(-t*ell_bsc q) + q * (2 : ℝ)^(t*ell_bsc q) = (2 : ℝ)^(-θ) := by
    intro t ht
    rw [walk_eq_A hq hq']
    rw [Set.mem_insert_iff] at ht
    rcases ht with rfl | ht
    · exact he
    · rw [Set.mem_singleton_iff.mp ht, A_cut_symm, he]
  intro n
  rw [← hz]
  exact truncated_moment_bound hq (by linarith) hd (hA u) hl.1 hls hsl
    (packetStop A) good bad z hst hstep hglob hiso hroot n π


/-- Cached implementation of the sorted greedy scan. Each step counts one
comparison and one real addition. The weights are already in descending order. -/
structure GreedyScan (n : ℕ) where
  side : Fin n → Bool
  left : ℝ
  right : ℝ
  ops : ℕ

def scanGreedy : (n : ℕ) → (Fin n → ℝ) → GreedyScan n
  | 0, _ => ⟨Fin.elim0, 0, 0, 0⟩
  | n+1, w =>
    let a := scanGreedy n (Fin.init w)
    if a.left ≤ a.right then
      ⟨Fin.snoc a.side false, a.left + w (Fin.last n), a.right, a.ops + 2⟩
    else
      ⟨Fin.snoc a.side true, a.left, a.right + w (Fin.last n), a.ops + 2⟩

theorem scanGreedy_spec (n : ℕ) (w : Fin n → ℝ) :
    (scanGreedy n w).side = greedyAssign n w ∧
    (scanGreedy n w).ops = 2*n ∧
    (scanGreedy n w).left = ∑ i, (if greedyAssign n w i = false then w i else 0) ∧
    (scanGreedy n w).right = ∑ i, (if greedyAssign n w i = true then w i else 0) := by
  induction n with
  | zero => simp [scanGreedy, greedyAssign]
  | succ n ih =>
    obtain ⟨ha, ho, hl, hr⟩ := ih (Fin.init w)
    rw [scanGreedy, greedyAssign, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [ha, ho, hl, hr, Fin.init, Fin.snoc_last, Fin.snoc_castSucc]
    split_ifs <;> simp_all only [Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, add_zero, and_true, true_and, mul_add, mul_one]

end
end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
