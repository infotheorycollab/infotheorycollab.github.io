import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerCommon

/-! Endpoints, sharp coefficient, equality and the block-mixture reformulation. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

theorem projection_bound (P : ProbDist Ω) (m : Ω → A) (u : Ω → Word G n)
    (L : Latin G) (x y : Ω → Word G n) (p : StateLaw) (a : State)
    (h : ∀ s i j, obs L x y s i = obs L x y s j → ∀ k, s k = a → u i k = u j k) :
    equivocation P m L x y p ≤ given P m u + (1 - p.pmf a) * (n * log2 (Fintype.card G)) := by
  let t := fun s : Word State n => Finset.univ.filter (fun k => s k = a)
  have b := random_subset_unconditional P u (iidDist p n) t (p.pmf a) (by
    intro i
    unfold t
    rw [cover p (fun z => z = a)]
    simp)
  have g : ∀ s, given P m (obs L x y s) + H P (pick u (t s)) ≤ H P (pair m u) := by
    intro s
    have c := given_le P m (y := obs L x y s) (z := pick u (t s))
      (fun i j e => (pick_eq ..).mpr fun k hk => h s i j e k (Finset.mem_filter.mp hk).2)
    have d : H P (pair m (pick u (t s))) ≤ H P (pair m u) := by
      apply H_le
      simp only [pair, Prod.mk.injEq, pick_eq]
      exact fun _ _ e => ⟨e.1, by rw [e.2]; simp⟩
    unfold given at c ⊢
    linarith
  have j := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (g s) ((iidDist p n).nonneg s)
  simp only [mul_add, Finset.sum_add_distrib, average_const] at j
  have hu : p.pmf a ≤ 1 := by
    rw [← p.sum_one]
    exact Finset.single_le_sum (fun i _ => p.nonneg i) (Finset.mem_univ a)
  unfold equivocation given
  unfold given at j
  linarith only [j, b, mul_le_mul_of_nonneg_left (H_word P u) (sub_nonneg.mpr hu)]

theorem endpoints (L : Latin G) (p : StateLaw) (he : p.pmf 1 = 1/2 ∨ p.pmf 2 = 1/2) :
    Balanced L p 1 := by
  intro Ω A _ _ n hn P m x y
  rcases he with h | h
  · have b := projection_bound P m x L x y p 1 (fun s _ _ e i hi => by
      simpa [obs,view,hi] using congrFun e i)
    rw [h] at b
    linarith only [b, given_nonneg P m y]
  · have b := projection_bound P m y L x y p 2 (fun s _ _ e i hi => by
      simpa [obs,view,hi] using congrFun e i)
    rw [h] at b
    linarith only [b, given_nonneg P m x]

theorem sharp (L : Latin G) (p : StateLaw) (κ : ℝ) (h : Balanced L p κ)
    (hq : 1 < Fintype.card G) : 1/2 ≤ κ := by
  by_contra! he
  have hp : 0 < 1 - 2 * κ := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((1/2) / (1 - 2 * κ))
  have h' := (div_lt_iff₀ hp).mp hk
  let P : ProbDist (Word G k) := ProbDist.uniform
  let x : Word G k → Word G 1 := fun _ _ => Classical.arbitrary G
  have a : ∀ f : Word G k → Word G 1, (∀ i j, f i = f j) →
      given P id f = k * log2 (Fintype.card G) := by
    intro f hf
    have b : H P f = H P (fun _ => ()) := H_eq P (by simpa using hf)
    rw [given,b,H_unit,sub_zero]
    exact uniform_word k (fun _ _ e => congrArg Prod.fst e)
  have b := h (n := 1) one_pos P id x x
  have c : ∀ s, given P id (obs L x x s) = k * log2 (Fintype.card G) :=
    fun s => a _ (fun _ _ => rfl)
  simp only [equivocation, c, average_const, a x (fun _ _ => rfl), Nat.cast_one] at b
  have g : 0 < log2 (Fintype.card G) :=
    div_pos (Real.log_pos (by exact_mod_cast hq)) (Real.log_pos (by norm_num))
  linarith only [b, mul_lt_mul_of_pos_right h' g]

def info (P : ProbDist Ω) (m : Ω → A) (x : Ω → B) := H P m - given P m x

theorem mixture_iff (L : Latin G) (p : StateLaw) :
    Balanced L p (1/2) ↔
      ∀ {Ω A : Type} [Fintype Ω] [Fintype A] {n : ℕ}, 0 < n →
        ∀ (P : ProbDist Ω) (m : Ω → A) (x y : Ω → Word G n),
          (1/2) * info P m x + (1/2) * info P m y -
            (∑ s, (iidDist p n).pmf s * info P m (obs L x y s)) ≤
            (n : ℝ) / 2 * log2 (Fintype.card G) := by
  constructor
  · intro h Ω A _ _ n hn P m x y
    have b := h hn P m x y
    simp only [info, mul_sub, Finset.sum_sub_distrib, average_const]
    unfold equivocation at b
    linarith
  · intro h Ω A _ _ n hn P m x y
    have b := h hn P m x y
    simp only [info, mul_sub, Finset.sum_sub_distrib, average_const] at b
    unfold equivocation
    linarith

run_cmd do
  for result in #[``projection_bound, ``endpoints, ``sharp, ``mixture_iff] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
