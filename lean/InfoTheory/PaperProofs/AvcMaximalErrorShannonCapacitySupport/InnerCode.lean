import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Tail
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.ListTree
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.DualCert
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.TypeCap
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Letters

/-!
# Inner codes: pairwise separated words with small lists

For every rate `R < min(J_W(P), A(G_W, P))` and every number of levels `B` there are, for
arbitrarily long slices, `K^B` codewords (`K = ⌈2^{mR}⌉`) of length `B m` such that any two are
separated at a coordinate where the row hulls are disjoint, every received word is compatible
with at most `8KB(1 + Bm log|Y|)` of them, and the transmitted word is missed with small
probability for every state sequence.
-/

open scoped BigOperators
open Classical Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

lemma sum_prod_mul_single {B : ℕ} {O : Type*} [Fintype O] (p : Fin B → O → ℝ)
    (hp : ∀ t, ∑ o, p t o = 1) (g : O → ℝ) (t : Fin B) :
    ∑ y : Fin B → O, (∏ t', p t' (y t')) * g (y t) = ∑ o, p t o * g o := by
  calc ∑ y : Fin B → O, (∏ t', p t' (y t')) * g (y t)
      = ∑ y : Fin B → O, ∏ t', (p t' (y t') * if t' = t then g (y t') else 1) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ t fun t' => g (y t')]
        simp
    _ = ∏ t', ∑ o, (p t' o * if t' = t then g o else 1) := by rw [Fintype.prod_sum]
    _ = ∑ o, (p t o * if t = t then g o else 1) := by
        refine Finset.prod_eq_single t (fun t' _ h => ?_) (fun h => absurd (Finset.mem_univ t) h)
        simp [h, hp]
    _ = _ := by simp

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- Failure of one slice test for the transmitted slice. -/
lemma slice_omission (W : AVC S X Y) {b : X → Y → ℝ} {h : X → ℝ} {Λ τ A : ℝ} (hΛ : 0 < Λ)
    (hb : ∀ x y, |Real.log (b x y)| ≤ Λ) (hτ : 0 < τ) (hτΛ : τ ≤ 4 * Λ)
    (hh : ∀ s x, h x ≤ ∑ y, (W s).trans x y * Real.log (b x y)) {m : ℕ} (c : Fin m → X)
    (hA : A ≤ ∑ i, h (c i)) (s : Fin m → S) :
    ∑ y, outLaw W c s y * (if A - τ * m ≤ ∑ i, Real.log (b (c i) (y i)) then 0 else 1) ≤
      Real.exp (-(τ ^ 2 * m / (16 * Λ ^ 2))) := by
  have ht := prod_tail (fun i y => (W (s i)).trans (c i) y) (fun i y => Real.log (b (c i) y))
    (fun i y => (W (s i)).nonneg _ _) (fun i => (W (s i)).sum_one _) hΛ (fun i y => hb _ _) hτ hτΛ
    (hA.trans (Finset.sum_le_sum fun i _ => hh (s i) (c i)))
  rw [Fintype.card_fin] at ht
  refine (Finset.sum_le_sum fun y _ => ?_).trans ht
  have h0 := outLaw_nonneg W c s y
  by_cases h1 : A - τ * m ≤ ∑ i, Real.log (b (c i) (y i))
  · rw [if_pos h1, mul_zero]
    split_ifs
    exacts [h0, le_rfl]
  · rw [if_neg h1, mul_one, if_pos (not_le.mp h1).le]
    exact le_rfl

set_option maxHeartbeats 800000 in
theorem inner_code [Nonempty S] [Nonempty Y] (W : AVC S X Y) (P : ProbDist X) {R : ℝ}
    (hR0 : 0 ≤ R) (hRJ : R < rowConvexInfo W P) (hRA : R < typeCapacity (hullGraph W) P)
    {B : ℕ} (hB : 0 < B) {δ : ℝ} (hδ : 0 < δ) (m₀ : ℕ) :
    ∃ (m : ℕ) (_ : 0 < m) (C : (Fin B → Fin ⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊) → Fin B → Fin m → X)
      (T : (Fin B → Fin m → Y) → Finset (Fin B → Fin ⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊)),
      m₀ ≤ m ∧
      (∀ y, ((T y).card : ℝ) ≤ 8 * (⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊ : ℝ) * B *
        (1 + B * m * Real.log (Fintype.card Y))) ∧
      (∀ l (s : Fin B → Fin m → S),
        ∑ y, (if l ∉ T y then ∏ t, outLaw W (C l t) (s t) (y t) else 0) ≤ δ) ∧
      ∀ l l', l ≠ l' → ∃ t i, C l t i ≠ C l' t i ∧ ¬ (hullGraph W).Adj (C l t i) (C l' t i) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set γ := (rowConvexInfo W P - R) / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  obtain ⟨b, h, hb0, hb1, hh, hPh⟩ := exists_score_letter W P hγ0
  set τ := γ * Real.log 2 with hτ
  have hτ0 : 0 < τ := mul_pos hγ0 hl
  set Λ := ∑ x, |h x| + ∑ x, ∑ y, |Real.log (b x y)| + τ with hΛ
  have hsh : 0 ≤ ∑ x, |h x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsb : 0 ≤ ∑ x, ∑ y, |Real.log (b x y)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hΛ0 : 0 < Λ := by rw [hΛ]; linarith
  have hΛτ : τ ≤ 4 * Λ := by linarith
  have hhΛ : ∀ x, |h x| ≤ Λ := fun x => by
    have := Finset.single_le_sum (fun x _ => abs_nonneg (h x)) (Finset.mem_univ x)
    linarith
  have hbΛ : ∀ x y, |Real.log (b x y)| ≤ Λ := fun x y => by
    have h1 := Finset.single_le_sum (fun y _ => abs_nonneg (Real.log (b x y))) (Finset.mem_univ y)
    have h2 := Finset.single_le_sum (f := fun x => ∑ y, |Real.log (b x y)|)
      (fun x _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    linarith
  have hbexp : ∀ x y, b x y ≤ Real.exp Λ := fun x y => by
    rw [← Real.log_le_iff_le_exp (hb0 x y)]; exact (abs_le.mp (hbΛ x y)).2
  set δ₀ := τ / (Λ + Real.exp Λ) with hδ₀
  have hden : 0 < Λ + Real.exp Λ := by positivity
  have hδ₀0 : 0 < δ₀ := div_pos hτ0 hden
  have hδ₀eq : δ₀ * Λ + δ₀ * Real.exp Λ = τ := by rw [← mul_add, hδ₀]; field_simp
  -- large slices
  have hbig1 := eventually_poly_le_exp 2 (Fintype.card X) hτ0
  have hbig2 := eventually_poly_le_exp (B / δ) 0 (κ := τ ^ 2 / (16 * Λ ^ 2)) (by positivity)
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (hbig1.and hbig2)
  obtain ⟨m, hm, w, P', hmm, hPP, htype, hsep⟩ :=
    exists_slice_words (hullGraph W) P hR0 hRA hδ₀0 (max m₀ m₁)
  obtain ⟨hpoly, htail⟩ := hm₁ m ((le_max_right _ _).trans hmm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let K : ℕ := ⌈(2 : ℝ) ^ ((m : ℝ) * R)⌉₊
  have hKpos : 0 < K := Nat.ceil_pos.mpr (by positivity)
  haveI : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
  have hKle : (K : ℝ) ≤ 2 * Real.exp (m * R * Real.log 2) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R))).le
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * R) := Real.one_le_rpow one_le_two (by positivity)
    have h3 : (2 : ℝ) ^ ((m : ℝ) * R) = Real.exp (m * R * Real.log 2) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
    rw [← h3]; linarith
  set A := (m : ℝ) * ((rowConvexInfo W P - γ) * Real.log 2 - δ₀ * Λ) with hA
  let D : (Fin m → Y) → (Fin m → X) → Prop := fun y c =>
    A - τ * m ≤ ∑ i, Real.log (b (c i) (y i))
  have hPdiff : ∀ (g : X → ℝ) (M : ℝ), (∀ x, |g x| ≤ M) →
      |∑ x, P'.pmf x * g x - ∑ x, P.pmf x * g x| ≤ δ₀ * M := by
    intro g M hg
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ x, |P'.pmf x * g x - P.pmf x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, |P'.pmf x - P.pmf x| * M := Finset.sum_le_sum fun x _ => by
          rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
          · have := P.sum_one; simp at this
          · exact mul_le_mul_of_nonneg_right hPP ((abs_nonneg _).trans (hg x))
  -- hit probability
  have hhit : ∀ a y, ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => D y (w a ∘ σ)).card : ℝ) *
      Fintype.card (Fin K) ≤ Fintype.card (Equiv.Perm (Fin m)) := by
    intro a y
    have hpass := card_perm_pass_le hm (w a) b (fun x y => (hb0 x y).le) y
      (t := Real.exp (A - τ * m))
    have hfil : (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => D y (w a ∘ σ)) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          Real.exp (A - τ * m) ≤ ∏ i, b ((w a ∘ σ) i) (y i) := by
      refine Finset.filter_congr fun σ _ => ?_
      rw [← Real.le_log_iff_exp_le (Finset.prod_pos fun i _ => hb0 _ _),
        Real.log_prod fun i _ => (hb0 _ _).ne']
    rw [← hfil, htype a] at hpass
    have hprod : ∏ i, ∑ x, P'.pmf x * b x (y i) ≤ Real.exp (m * (δ₀ * Real.exp Λ)) := by
      rw [Real.exp_nat_mul]
      calc _ ≤ ∏ _i : Fin m, Real.exp (δ₀ * Real.exp Λ) := by
            refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ =>
              mul_nonneg (P'.nonneg x) (hb0 _ _).le) fun i _ => ?_
            have h1 := (abs_le.mp (hPdiff (fun x => b x (y i)) (Real.exp Λ) fun x => by
              rw [abs_of_pos (hb0 _ _)]; exact hbexp _ _)).2
            rw [hb1] at h1
            linarith [Real.add_one_le_exp (δ₀ * Real.exp Λ)]
        _ = _ := by simp
    set N := ((Finset.univ.filter fun σ : Equiv.Perm (Fin m) => D y (w a ∘ σ)).card : ℝ)
    have hperm : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin m)) := Nat.cast_nonneg _
    have hthr : (K : ℝ) * (((m : ℝ) + 1) ^ Fintype.card X * Real.exp (m * (δ₀ * Real.exp Λ))) ≤
        Real.exp (A - τ * m) := by
      calc _ ≤ (2 * Real.exp (m * R * Real.log 2)) *
            (((m : ℝ) + 1) ^ Fintype.card X * Real.exp (m * (δ₀ * Real.exp Λ))) := by gcongr
        _ = (2 * ((m : ℝ) + 1) ^ Fintype.card X) *
            (Real.exp (m * R * Real.log 2) * Real.exp (m * (δ₀ * Real.exp Λ))) := by ring
        _ ≤ Real.exp (τ * m) *
            (Real.exp (m * R * Real.log 2) * Real.exp (m * (δ₀ * Real.exp Λ))) := by gcongr
        _ = Real.exp (A - τ * m) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            have hJ : rowConvexInfo W P = R + 4 * γ := by rw [hγ]; ring
            have : δ₀ * Real.exp Λ = τ - δ₀ * Λ := by linarith
            rw [hA, hJ, this, hτ]; ring
    rw [Fintype.card_fin]
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (A - τ * m))
    calc N * K * Real.exp (A - τ * m) = K * (N * Real.exp (A - τ * m)) := by ring
      _ ≤ K * (Fintype.card (Equiv.Perm (Fin m)) * (((m : ℝ) + 1) ^ Fintype.card X *
            Real.exp (m * (δ₀ * Real.exp Λ)))) := by
          refine mul_le_mul_of_nonneg_left (hpass.trans ?_) (Nat.cast_nonneg _)
          gcongr
      _ = Fintype.card (Equiv.Perm (Fin m)) * (K * (((m : ℝ) + 1) ^ Fintype.card X *
            Real.exp (m * (δ₀ * Real.exp Λ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hthr hperm
  obtain ⟨C, hC1, hC2, hC3⟩ := tree_code w D hhit hB
  obtain ⟨T, hT⟩ : ∃ T : (Fin B → Fin m → Y) → Finset (Fin B → Fin K),
      ∀ y l, l ∈ T y ↔ ∀ t, D (y t) (C l t) :=
    ⟨fun y => Finset.univ.filter fun l => ∀ t, D (y t) (C l t), fun y l => by simp⟩
  refine ⟨m, hm, C, T, (le_max_left _ _).trans hmm, fun y => ?_, fun l s => ?_, fun l l' hne => ?_⟩
  · have h1 := hC3 y
    rw [Fintype.card_fin] at h1
    refine le_trans (le_of_eq ?_) h1
    have hTy : T y = Finset.univ.filter fun l => ∀ t, D (y t) (C l t) := by
      ext l; rw [hT, Finset.mem_filter]; simp
    rw [hTy]
    unfold hits
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hall : ∀ t, D (y t) (C l t)
    · simp [hall]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨t, ht⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm
  · -- omission
    have hslice : ∀ t, ∑ o, outLaw W (C l t) (s t) o * (if D o (C l t) then 0 else 1) ≤ δ / B := by
      intro t
      obtain ⟨a, σ, hσ⟩ := hC1 l t
      have hty : empiricalType hm (C l t) = P' := by
        rw [hσ, empiricalType_comp_perm, htype]
      have hmean : A ≤ ∑ i, h (C l t i) := by
        rw [sum_letters_eq hm, hty, hA]
        refine mul_le_mul_of_nonneg_left ?_ hm'.le
        have := (abs_le.mp (hPdiff h Λ hhΛ)).1
        linarith
      refine (slice_omission W hΛ0 hbΛ hτ0 hΛτ hh (C l t) hmean (s t)).trans ?_
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      rw [pow_zero, mul_one] at htail
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      refine htail.trans (le_of_eq ?_)
      congr 1; ring
    have hpt : ∀ y : Fin B → Fin m → Y,
        (if l ∉ T y then ∏ t, outLaw W (C l t) (s t) (y t) else 0) ≤
          ∑ t, (∏ t', outLaw W (C l t') (s t') (y t')) *
            (if D (y t) (C l t) then 0 else 1) := by
      intro y
      have h0 : 0 ≤ ∏ t', outLaw W (C l t') (s t') (y t') :=
        Finset.prod_nonneg fun _ _ => outLaw_nonneg _ _ _ _
      have hn : ∀ t ∈ Finset.univ, 0 ≤ (∏ t', outLaw W (C l t') (s t') (y t')) *
          (if D (y t) (C l t) then (0 : ℝ) else 1) := fun t _ =>
        mul_nonneg h0 (by split_ifs <;> norm_num)
      by_cases hall : ∀ t, D (y t) (C l t)
      · rw [if_neg (not_not.mpr ((hT y l).mpr hall))]; exact Finset.sum_nonneg hn
      · rw [if_pos (fun hin => hall ((hT y l).mp hin))]
        push Not at hall
        obtain ⟨t, ht⟩ := hall
        have := Finset.single_le_sum hn (Finset.mem_univ t)
        rwa [if_neg ht, mul_one] at this
    refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
    calc ∑ y : Fin B → Fin m → Y, ∑ t, (∏ t', outLaw W (C l t') (s t') (y t')) *
            (if D (y t) (C l t) then (0 : ℝ) else 1)
      _ = ∑ t, ∑ o, outLaw W (C l t) (s t) o * (if D o (C l t) then 0 else 1) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          exact sum_prod_mul_single (fun t o => outLaw W (C l t) (s t) o)
            (fun t => outLaw_sum W _ _) (fun o => if D o (C l t) then 0 else 1) t
      _ ≤ ∑ _t : Fin B, δ / B := Finset.sum_le_sum fun t _ => hslice t
      _ = δ := by
          have hB' : (B : ℝ) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · obtain ⟨t, a, a', σ, haa, e1, e2⟩ := hC2 l l' hne
    obtain ⟨i, hi1, hi2⟩ := hsep a a' haa
    refine ⟨t, σ.symm i, ?_, ?_⟩ <;> rw [e1, e2] <;> simpa using ‹_›

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
