import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.TypeProt

/-! Theorem 1, Part 2, for a fixed joint type: the output stage, the composition of the `m` steps,
and the per-type success bound
`P[success] ≥ (1/2) (3 (k+1)^c)^{-m} 2^{-k max{L, U - r}}` with `⌊k r⌋` bits. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

/-! ### Rates `r_t` (generic, for any auxiliary sequence) -/

section Rates

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {μ : ProbDist (𝒳 × 𝒴)} (A : AuxSeq μ)

/-- `Δ = U - L = ∑_t |a_t - b_t|`. -/
def AuxSeq.gap : ℝ := ∑ t, |A.a t - A.b t|

/-- The common fraction `min(r, Δ)/Δ`. -/
def AuxSeq.lam (r : ℝ) : ℝ := if A.gap = 0 then 0 else min r A.gap / A.gap

/-- The rate of step `t`: `r_t = λ |a_t - b_t|`. -/
def AuxSeq.rt (r : ℝ) (t : Fin A.m) : ℝ := A.lam r * |A.a t - A.b t|

lemma AuxSeq.gap_nonneg : 0 ≤ A.gap := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma AuxSeq.lam_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ A.lam r := by
  unfold AuxSeq.lam; split_ifs
  · exact le_rfl
  · exact div_nonneg (le_min hr A.gap_nonneg) A.gap_nonneg

lemma AuxSeq.lam_le_one (r : ℝ) : A.lam r ≤ 1 := by
  unfold AuxSeq.lam; split_ifs with h
  · norm_num
  · rw [div_le_one (lt_of_le_of_ne A.gap_nonneg (Ne.symm h))]; exact min_le_right _ _

lemma AuxSeq.rt_nonneg {r : ℝ} (hr : 0 ≤ r) (t : Fin A.m) : 0 ≤ A.rt r t :=
  mul_nonneg (A.lam_nonneg hr) (abs_nonneg _)

lemma AuxSeq.rt_le {r : ℝ} (hr : 0 ≤ r) (t : Fin A.m) : A.rt r t ≤ |A.a t - A.b t| := by
  unfold AuxSeq.rt
  have := A.lam_le_one r
  nlinarith [abs_nonneg (A.a t - A.b t), A.lam_nonneg hr]

lemma AuxSeq.sum_rt {r : ℝ} (hr : 0 ≤ r) : ∑ t, A.rt r t = min r A.gap := by
  unfold AuxSeq.rt
  rw [← Finset.mul_sum]
  change A.lam r * A.gap = _
  unfold AuxSeq.lam
  split_ifs with h
  · rw [h, zero_mul, min_eq_right hr]
  · field_simp

lemma AuxSeq.sum_floor_le (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ t, ⌊(k : ℝ) * A.rt r t⌋₊ ≤ ⌊(k : ℝ) * r⌋₊ := by
  apply Nat.le_floor
  push_cast
  calc ∑ t, (⌊(k : ℝ) * A.rt r t⌋₊ : ℝ) ≤ ∑ t, (k : ℝ) * A.rt r t :=
        Finset.sum_le_sum fun t _ =>
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (A.rt_nonneg hr t))
    _ = k * min r A.gap := by rw [← Finset.mul_sum, A.sum_rt hr]
    _ ≤ k * r := mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)

lemma AuxSeq.exponent_eq (f : 𝒳 → 𝒴 → Bool) (c : OutConv) {r : ℝ} (hr : 0 ≤ r) :
    A.h f c + ∑ t, (max (A.a t) (A.b t) - A.rt r t) = max (A.L f c) (A.U f c - r) := by
  have hgap : A.U f c - A.L f c = A.gap := by
    unfold AuxSeq.U AuxSeq.L AuxSeq.gap
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => max_sub_min_eq_abs' _ _
  rw [Finset.sum_sub_distrib, A.sum_rt hr]
  have hU : A.h f c + ∑ t, max (A.a t) (A.b t) = A.U f c := rfl
  rcases le_total r A.gap with h | h
  · rw [min_eq_left h]
    rw [max_eq_right (by linarith)]
    linarith
  · rw [min_eq_right h, max_eq_left (by linarith)]
    linarith

end Rates

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
variable {k : ℕ} [NeZero k] {m : ℕ} {β : Type} [Fintype β] [DecidableEq β]

lemma prod_rpow_two {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, (2 : ℝ) ^ g i = (2 : ℝ) ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Real.rpow_add (by norm_num)]

section Tau

variable (f : 𝒳 → 𝒴 → Bool) (τ : Fin k → 𝒳 × 𝒴 × (Fin m → β))

/-! ### Output stage -/

/-- Alice's conditional type class of `F^k`. -/
def outA (x : Fin k → 𝒳) (s : Fin k → Fin m → Option β) : Finset (Fin k → Bool) :=
  shell (fun i => (x i, s i)) (fun i => (((τ i).1, opt (τ i).2.2), f (τ i).1 (τ i).2.1))

/-- Bob's conditional type class of `F^k`. -/
def outB (y : Fin k → 𝒴) (s : Fin k → Fin m → Option β) : Finset (Fin k → Bool) :=
  shell (fun i => (y i, s i)) (fun i => (((τ i).2.1, opt (τ i).2.2), f (τ i).1 (τ i).2.1))

/-- Output stage: each player outputs the first element of its class under a public uniform
ordering of `{0,1}^k`. -/
def outStage :
    SProt ((Fin k → 𝒳) × (Fin k → Fin m → Option β)) ((Fin k → 𝒴) × (Fin k → Fin m → Option β))
      (Fin k → Bool) where
  σ := Ord' (Fin k → Bool)
  law := ProbDist.uniform
  tree := fun π => DTree.leaf (fun xs => firstIn π (outA f τ xs.1 xs.2) (fun _ => false))
    (fun ys => firstIn π (outB f τ ys.1 ys.2) (fun _ => false))

lemma Ms_m (i : Fin k) : Ms τ m i = opt (τ i).2.2 := mk_m _

lemma good_m {x : Fin k → 𝒳} {y : Fin k → 𝒴} {s} (hs : Good τ m x y s) :
    cnt (fun i => ((x i, y i), s i)) = cnt (fun i => (((τ i).1, (τ i).2.1), opt (τ i).2.2)) := by
  unfold Good at hs
  simp only [mk_m, Ms_m] at hs
  exact hs

lemma fk_mem_outA {x y s} (hs : Good τ m x y s) : fk f x y ∈ outA f τ x s := by
  rw [outA, mem_shell]
  exact cnt_map_eq (good_m τ hs) (fun p => ((p.1.1, p.2), f p.1.1 p.1.2))

lemma fk_mem_outB {x y s} (hs : Good τ m x y s) : fk f x y ∈ outB f τ y s := by
  rw [outB, mem_shell]
  exact cnt_map_eq (good_m τ hs) (fun p => ((p.1.2, p.2), f p.1.1 p.1.2))

lemma hY_eq : shellEnt k (fun i => (((τ i).2.1, opt (τ i).2.2), f (τ i).1 (τ i).2.1)) =
    (tauSeq τ).hY f := by
  have e1 : (tauSeq τ).hY f = condEntropy ((unif k).map fun i =>
      (f (τ i).1 (τ i).2.1, ((τ i).2.1, (τ i).2.2))) := rfl
  have e2 : shellEnt k (fun i => (((τ i).2.1, opt (τ i).2.2), f (τ i).1 (τ i).2.1)) =
      condEntropy ((unif k).map fun i => (f (τ i).1 (τ i).2.1, ((τ i).2.1, opt (τ i).2.2))) := rfl
  rw [e1, e2, condEntropy_map, condEntropy_map]
  have h1 := ent_comp_injective (unif k) (fun i => (f (τ i).1 (τ i).2.1, ((τ i).2.1, (τ i).2.2)))
    (fun p : Bool × 𝒴 × (Fin m → β) => (p.1, (p.2.1, opt p.2.2)))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (opt_injective h.2.2)))
  have h2 := ent_comp_injective (unif k) (fun i => ((τ i).2.1, (τ i).2.2))
    (fun p : 𝒴 × (Fin m → β) => (p.1, opt p.2))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (opt_injective h.2))
  beta_reduce at h1 h2 ⊢
  linarith

lemma hX_eq : shellEnt k (fun i => (((τ i).1, opt (τ i).2.2), f (τ i).1 (τ i).2.1)) =
    (tauSeq τ).hX f := by
  have e1 : (tauSeq τ).hX f = condEntropy ((unif k).map fun i =>
      (f (τ i).1 (τ i).2.1, ((τ i).1, (τ i).2.2))) := rfl
  have e2 : shellEnt k (fun i => (((τ i).1, opt (τ i).2.2), f (τ i).1 (τ i).2.1)) =
      condEntropy ((unif k).map fun i => (f (τ i).1 (τ i).2.1, ((τ i).1, opt (τ i).2.2))) := rfl
  rw [e1, e2, condEntropy_map, condEntropy_map]
  have h1 := ent_comp_injective (unif k) (fun i => (f (τ i).1 (τ i).2.1, ((τ i).1, (τ i).2.2)))
    (fun p : Bool × 𝒳 × (Fin m → β) => (p.1, (p.2.1, opt p.2.2)))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (opt_injective h.2.2)))
  have h2 := ent_comp_injective (unif k) (fun i => ((τ i).1, (τ i).2.2))
    (fun p : 𝒳 × (Fin m → β) => (p.1, opt p.2))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (opt_injective h.2))
  beta_reduce at h1 h2 ⊢
  linarith

lemma two_rpow_le_of_card {n : ℕ} {H kk : ℝ} (hn : 0 < n) (h : (n : ℝ) ≤ 2 ^ (kk * H)) :
    (2 : ℝ) ^ (-(kk * H)) ≤ 1 / n := by
  rw [Real.rpow_neg (by norm_num), one_div]
  exact inv_anti₀ (by exact_mod_cast hn) h

/-- The output stage succeeds with probability at least `(1/2) 2^{-k h}`. -/
lemma out_prob (hck : CKShellBound) (c : OutConv) (x : Fin k → 𝒳) (y : Fin k → 𝒴) (s)
    (hs : Good τ m x y s) :
    1 / 2 * (2 : ℝ) ^ (-((k : ℝ) * (tauSeq τ).h f c)) ≤
      (outStage f τ).prob (x, s) (y, s) (fun p => SProt.SuccOut c p (fk f x y)) := by
  classical
  have hBpre : cnt (fun i => ((τ i).2.1, opt (τ i).2.2)) = cnt (fun i => (y i, s i)) :=
    (cnt_map_eq (good_m τ hs) (fun p => (p.1.2, p.2))).symm
  have hApre : cnt (fun i => ((τ i).1, opt (τ i).2.2)) = cnt (fun i => (x i, s i)) :=
    (cnt_map_eq (good_m τ hs) (fun p => (p.1.1, p.2))).symm
  have hB := (hck _ _ k (fun i => (y i, s i))
    (fun i => (((τ i).2.1, opt (τ i).2.2), f (τ i).1 (τ i).2.1)) hBpre).2
  have hA := (hck _ _ k (fun i => (x i, s i))
    (fun i => (((τ i).1, opt (τ i).2.2), f (τ i).1 (τ i).2.1)) hApre).2
  rw [hY_eq] at hB
  rw [hX_eq] at hA
  change ((outB f τ y s).card : ℝ) ≤ _ at hB
  change ((outA f τ x s).card : ℝ) ≤ _ at hA
  have hmB := fk_mem_outB f τ hs
  have hmA := fk_mem_outA f τ hs
  have hB0 : 0 < (outB f τ y s).card := Finset.card_pos.mpr ⟨_, hmB⟩
  have hA0 : 0 < (outA f τ x s).card := Finset.card_pos.mpr ⟨_, hmA⟩
  unfold outStage
  rw [SProt.prob_uniform]
  have hNP : (0 : ℝ) < Fintype.card (Ord' (Fin k → Bool)) := by exact_mod_cast Fintype.card_pos
  cases c with
  | bobOnly =>
    have hsub : (Finset.univ.filter fun π : Ord' (Fin k → Bool) =>
        firstIn π (outB f τ y s) (fun _ => false) = fk f x y) ⊆ Finset.univ.filter fun π =>
          SProt.SuccOut .bobOnly ((DTree.leaf (fun xs => firstIn π (outA f τ xs.1 xs.2) (fun _ => false))
            (fun ys => firstIn π (outB f τ ys.1 ys.2) (fun _ => false))).run (x, s) (y, s)) (fk f x y) := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact hπ
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)
    rw [prob_first _ hmB] at h1
    have h2 := two_rpow_le_of_card hB0 hB
    change 1 / 2 * (2 : ℝ) ^ (-((k : ℝ) * (tauSeq τ).hY f)) ≤ _
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 hNP.le)
    rw [div_right_comm, div_self hNP.ne']
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k : ℝ) * (tauSeq τ).hY f)) := by positivity
    linarith
  | bothLocal =>
    have hU : fk f x y ∈ outA f τ x s ∪ outB f τ y s := Finset.mem_union_left _ hmA
    have hsub : (Finset.univ.filter fun π : Ord' (Fin k → Bool) =>
        firstIn π (outA f τ x s ∪ outB f τ y s) (fun _ => false) = fk f x y) ⊆
          Finset.univ.filter fun π =>
          SProt.SuccOut .bothLocal ((DTree.leaf (fun xs => firstIn π (outA f τ xs.1 xs.2) (fun _ => false))
            (fun ys => firstIn π (outB f τ ys.1 ys.2) (fun _ => false))).run (x, s) (y, s)) (fk f x y) := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact ⟨firstIn_of_sub π _ hmA Finset.subset_union_left hπ,
        firstIn_of_sub π _ hmB Finset.subset_union_right hπ⟩
    have h1 := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)
    rw [prob_first _ hU] at h1
    change 1 / 2 * (2 : ℝ) ^ (-((k : ℝ) * max ((tauSeq τ).hY f) ((tauSeq τ).hX f))) ≤ _
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 hNP.le)
    rw [div_right_comm, div_self hNP.ne']
    have hUc : ((outA f τ x s ∪ outB f τ y s).card : ℝ) ≤
        2 * (2 : ℝ) ^ ((k : ℝ) * max ((tauSeq τ).hY f) ((tauSeq τ).hX f)) := by
      have := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_union_le (outA f τ x s) (outB f τ y s))
      push_cast at this
      have e1 : (2 : ℝ) ^ ((k : ℝ) * (tauSeq τ).hX f) ≤
          (2 : ℝ) ^ ((k : ℝ) * max ((tauSeq τ).hY f) ((tauSeq τ).hX f)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
      have e2 : (2 : ℝ) ^ ((k : ℝ) * (tauSeq τ).hY f) ≤
          (2 : ℝ) ^ ((k : ℝ) * max ((tauSeq τ).hY f) ((tauSeq τ).hX f)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
      linarith
    have hU0 : (0 : ℝ) < (outA f τ x s ∪ outB f τ y s).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hU⟩
    rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) hU0 hUc

/-! ### Composition of the steps -/

/-- The empty initial state. -/
def initP : SProt (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Fin m → Option β) :=
  ⟨Unit, ProbDist.uniform, fun _ => DTree.leaf (fun _ _ _ => none) (fun _ _ _ => none)⟩

/-- The first `t` steps. -/
def stage (spk : Fin m → Bool) (ℓ : Fin m → ℕ) :
    ℕ → SProt (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Fin m → Option β)
  | 0 => initP
  | t + 1 => if h : t < m then (stage spk ℓ t).seq (rnd τ (spk ⟨t, h⟩) (ℓ ⟨t, h⟩) ⟨t, h⟩)
      else stage spk ℓ t

/-- `ℓ` extended by `0`. -/
def extN (ℓ : Fin m → ℕ) (u : ℕ) : ℕ := if h : u < m then ℓ ⟨u, h⟩ else 0

lemma stage_depth (spk : Fin m → Bool) (ℓ : Fin m → ℕ) (t : ℕ) :
    (stage τ spk ℓ t).DepthLe (∑ u ∈ Finset.range t, extN ℓ u) := by
  induction t with
  | zero => intro i; simp [stage, initP, DTree.depth]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    by_cases h : t < m
    · simp only [stage, dif_pos h, extN]
      exact SProt.depthLe_seq ih (rnd_depth τ _ _ _)
    · simp only [stage, dif_neg h, extN, add_zero]
      exact ih

lemma stage_prob (spk : Fin m → Bool) (ℓ : Fin m → ℕ) (q : Fin m → ℝ) (hq0 : ∀ u, 0 ≤ q u)
    (x : Fin k → 𝒳) (y : Fin k → 𝒴)
    (hin : cnt (fun i => (x i, y i)) = cnt (fun i => ((τ i).1, (τ i).2.1)))
    (hq : ∀ u : Fin m, ∀ s, Good τ u x y s →
      q u ≤ (rnd τ (spk u) (ℓ u) u).prob (x, s) (y, s) (GoodPair τ ((u : ℕ) + 1) x y)) :
    ∀ t ≤ m, ∏ u ∈ Finset.range t, (if h : u < m then q ⟨u, h⟩ else 1) ≤
      (stage τ spk ℓ t).prob x y (GoodPair τ t x y) := by
  intro t
  induction t with
  | zero =>
    intro _
    classical
    simp only [Finset.range_zero, Finset.prod_empty, stage, initP, SProt.prob]
    have hg : GoodPair τ 0 x y ((DTree.leaf (fun _ _ _ => none) (fun _ _ _ => none) :
        DTree (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Fin m → Option β)).run x y) := by
      refine ⟨rfl, ?_⟩
      unfold Good Ms
      simp only [DTree.run, mk_zero]
      exact cnt_map_eq hin (fun p => (p, fun _ => none))
    simp only [hg, if_true, ProbDist.uniform, Finset.univ_unique, Finset.sum_singleton,
      Fintype.card_unique, Nat.cast_one, div_one, le_refl]
    simp
    exact Finset.univ_nonempty
  | succ t ih =>
    intro ht
    have h : t < m := by omega
    rw [Finset.prod_range_succ, dif_pos h]
    simp only [stage, dif_pos h]
    refine SProt.prob_seq_ge _ _ x y (GoodPair τ t x y) _ (hq0 _) (ih (by omega)) ?_
    rintro ⟨s1, s2⟩ ⟨he, hg⟩
    simp only at he hg ⊢
    subst he
    exact hq ⟨t, h⟩ s1 hg

/-- The full protocol for the joint type `τ`. -/
def typeProtocol (spk : Fin m → Bool) (ℓ : Fin m → ℕ) :
    SProt (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool) :=
  (stage τ spk ℓ m).seq (outStage f τ)

/-- The polynomial constant of the cited bound for the joint class. -/
def cG (𝒳 𝒴 : Type) [Fintype 𝒳] [Fintype 𝒴] (m : ℕ) (β : Type) [Fintype β] : ℕ :=
  Fintype.card ((𝒳 × 𝒴) × (Fin m → Option β)) * Fintype.card β

/-- **Per-type achievability.** For the joint type `τ` and rate `r ≥ 0` there is a protocol with
`⌊k r⌋` bits that succeeds with probability at least
`(1/2) (3 (k+1)^c)^{-m} 2^{-k max{L, U - r}}` on every input whose joint type is the
`(𝒳 × 𝒴)`-marginal of `τ`. -/
theorem typeProt_exists (hck : CKShellBound) (c : OutConv) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p : SProt (Fin k → 𝒳) (Fin k → 𝒴) (Fin k → Bool), p.DepthLe ⌊(k : ℝ) * r⌋₊ ∧
      ∀ x y, cnt (fun i => (x i, y i)) = cnt (fun i => ((τ i).1, (τ i).2.1)) →
        1 / 2 * (1 / (3 * ((k : ℝ) + 1) ^ cG 𝒳 𝒴 m β)) ^ m *
            (2 : ℝ) ^ (-((k : ℝ) * max ((tauSeq τ).L f c) ((tauSeq τ).U f c - r))) ≤
          p.prob x y (fun s => SProt.SuccOut c s (fk f x y)) := by
  classical
  set A := tauSeq τ with hAdef
  set K : ℝ := ((k : ℝ) + 1) ^ cG 𝒳 𝒴 m β with hK
  have hK0 : 0 < K := by positivity
  let spk : Fin m → Bool := fun u => decide (A.b u ≤ A.a u)
  let ℓ : Fin m → ℕ := fun u => ⌊(k : ℝ) * A.rt r u⌋₊
  let q : Fin m → ℝ := fun u => 1 / (3 * K) * (2 : ℝ) ^ (-((k : ℝ) * (max (A.a u) (A.b u) - A.rt r u)))
  have hq0 : ∀ u, 0 ≤ q u := fun u => by positivity
  refine ⟨typeProtocol f τ spk ℓ, ?_, fun x y hin => ?_⟩
  · -- depth
    have h1 := SProt.depthLe_seq (stage_depth τ spk ℓ m)
      (show (outStage f τ).DepthLe 0 from fun _ => le_rfl)
    refine h1.mono ?_
    rw [add_zero, Finset.sum_range (extN ℓ)]
    have : ∀ u : Fin m, extN ℓ u = ℓ u := fun u => by simp [extN, u.2]
    simp_rw [this]
    exact A.sum_floor_le k hr
  -- one step
  have hstep : ∀ u : Fin m, ∀ s, Good τ u x y s →
      q u ≤ (rnd τ (spk u) (ℓ u) u).prob (x, s) (y, s) (GoodPair τ ((u : ℕ) + 1) x y) := by
    intro u s hs
    have hpG : cnt (fun i => ((((τ i).1, (τ i).2.1), Ms τ u i), (τ i).2.2 u).1) =
        cnt (fun i => ((x i, y i), mk u (s i))) := hs.symm
    have hpA : cnt (fun i => ((((τ i).1, Ms τ u i), (τ i).2.2 u)).1) =
        cnt (fun i => (x i, mk u (s i))) :=
      (cnt_map_eq hs (fun p => (p.1.1, p.2))).symm
    have hpB : cnt (fun i => ((((τ i).2.1, Ms τ u i), (τ i).2.2 u)).1) =
        cnt (fun i => (y i, mk u (s i))) :=
      (cnt_map_eq hs (fun p => (p.1.2, p.2))).symm
    have hG := (hck _ _ k (fun i => ((x i, y i), mk u (s i)))
      (fun i => ((((τ i).1, (τ i).2.1), Ms τ u i), (τ i).2.2 u)) hpG).1
    have hA := (hck _ _ k (fun i => (x i, mk u (s i)))
      (fun i => ((((τ i).1, Ms τ u i), (τ i).2.2 u))) hpA).2
    have hB := (hck _ _ k (fun i => (y i, mk u (s i)))
      (fun i => ((((τ i).2.1, Ms τ u i), (τ i).2.2 u))) hpB).2
    change (2 : ℝ) ^ ((k : ℝ) * HG τ u) ≤ K * (clsG τ u x y s).card at hG
    change ((clsA τ u x s).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * HA τ u) at hA
    change ((clsB τ u y s).card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * HB τ u) at hB
    have ha : A.a u = HB τ u - HG τ u := a_eq τ u
    have hb : A.b u = HA τ u - HG τ u := b_eq τ u
    have hGne : (clsG τ u x y s).Nonempty := by
      rw [← Finset.card_pos]
      by_contra h0
      push_neg at h0
      have : (clsG τ u x y s).card = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero] at hG
      exact absurd hG (not_le.mpr (by positivity))
    have hA0 : (0 : ℝ) < (clsA τ u x s).card := by
      exact_mod_cast (hGne.mono (setG_sub_A τ u x y s)).card_pos
    have hB0 : (0 : ℝ) < (clsB τ u y s).card := by
      exact_mod_cast (hGne.mono (setG_sub_B τ u x y s)).card_pos
    have hl : (k : ℝ) * A.rt r u - 1 ≤ (ℓ u : ℝ) := (Nat.sub_one_lt_floor _).le
    have hrt := A.rt_le hr u
    by_cases hab : A.b u ≤ A.a u
    · have hs' : spk u = true := decide_eq_true hab
      rw [hs']
      refine le_trans ?_ (rnd_prob_A τ (ℓ u) u x y s hGne)
      have hmax : max (A.a u) (A.b u) = A.a u := max_eq_left hab
      show 1 / (3 * K) * (2 : ℝ) ^ (-((k : ℝ) * (max (A.a u) (A.b u) - A.rt r u))) ≤ _
      rw [hmax]
      refine step_arith (HGv := HG τ u) (a := A.a u) (b := A.b u) hK0 (Nat.cast_nonneg k) ?_ hl hA0 hB0.le ?_ ?_ hG
      · rw [abs_of_nonneg (by linarith)] at hrt; linarith
      · convert hA using 3; linarith
      · convert hB using 3; linarith
    · push_neg at hab
      have hs' : spk u = false := decide_eq_false (not_le.mpr hab)
      rw [hs']
      refine le_trans ?_ (rnd_prob_B τ (ℓ u) u x y s hGne)
      have hmax : max (A.a u) (A.b u) = A.b u := max_eq_right hab.le
      show 1 / (3 * K) * (2 : ℝ) ^ (-((k : ℝ) * (max (A.a u) (A.b u) - A.rt r u))) ≤ _
      rw [hmax]
      refine step_arith (HGv := HG τ u) (a := A.b u) (b := A.a u) hK0 (Nat.cast_nonneg k) ?_ hl
        hB0 hA0.le ?_ ?_ hG
      · rw [abs_of_neg (by linarith)] at hrt; linarith
      · convert hB using 3; linarith
      · convert hA using 3; linarith
  -- compose
  have hst := stage_prob τ spk ℓ q hq0 x y hin hstep m le_rfl
  have hfin := SProt.prob_seq_ge (stage τ spk ℓ m) (outStage f τ) x y (GoodPair τ m x y)
    (fun s => SProt.SuccOut c s (fk f x y))
    (p2 := 1 / 2 * (2 : ℝ) ^ (-((k : ℝ) * (tauSeq τ).h f c))) (by positivity) hst
    (fun p hp => by
      obtain ⟨he, hg⟩ := hp
      rw [← he]
      exact out_prob f τ hck c x y p.1 hg)
  refine le_trans (le_of_eq ?_) hfin
  rw [Finset.prod_range (fun u => if h : u < m then q ⟨u, h⟩ else 1)]
  have hqq : ∀ u : Fin m, (if h : (u : ℕ) < m then q ⟨u, h⟩ else 1) = q u := fun u => by
    simp [u.2]
  simp_rw [hqq]
  simp only [q]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_rpow_two]
  have hexp : A.h f c + ∑ t : Fin m, (max (A.a t) (A.b t) - A.rt r t) =
      max (A.L f c) (A.U f c - r) := A.exponent_eq f c hr
  rw [← hexp]
  have hh : (tauSeq τ).h f c = A.h f c := rfl
  have e : ∀ S H : ℝ, (2 : ℝ) ^ (-((k : ℝ) * (H + S))) =
      (2 : ℝ) ^ (-((k : ℝ) * S)) * (2 : ℝ) ^ (-((k : ℝ) * H)) := fun S H => by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e, Finset.sum_neg_distrib, ← Finset.mul_sum, hh]
  ring

end Tau

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
