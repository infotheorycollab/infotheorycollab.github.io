import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerCapacity

/-! A common message on a constant-sum Latin transversal. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

def mate (L : Latin G) (c a : G) := ((L.row a).surjective c).choose

theorem mate_spec (L : Latin G) (c a : G) : L.op a (mate L c a) = c :=
  ((L.row a).surjective c).choose_spec

theorem mate_injective (L : Latin G) (c : G) : Function.Injective (mate L c) := by
  intro a b e
  apply (L.col (mate L c b)).injective
  change L.op a _ = L.op b _
  rw [mate_spec L c b, ← e, mate_spec]

theorem uniform_word (n : ℕ) {f : Word G n → A} (hf : Function.Injective f) :
    H ProbDist.uniform f = n * log2 (Fintype.card G) := by
  rw [H, shannonEntropy_map_injective _ hf, Known.shannonEntropy_uniform,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc]
  rfl

theorem pick_bound (P : ProbDist Ω) (x : Ω → Word G n) (s : Finset (Fin n)) :
    H P (pick x s) ≤ s.card * log2 (Fintype.card G) := by
  have h := shannonEntropy_le_log2_card (P.map (pick x s))
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, log2, Real.log_pow, mul_div_assoc] at h
  exact h

theorem mean_size (p : StateLaw) (r : State → Prop) [DecidablePred r] (n : ℕ) :
    (∑ s, (iidDist p n).pmf s * ((Finset.univ.filter fun i => r (s i)).card : ℝ)) =
      n * ∑ a, if r a then p.pmf a else 0 := by
  simp_rw [← Finset.sum_boole, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [show ∀ i : Fin n, (∑ s, if r (s i) then (iidDist p n).pmf s else 0) =
    ∑ a, if r a then p.pmf a else 0 from fun i => by simpa using cover p r i]
  simp [Finset.mul_sum, mul_ite]

theorem common_witness (L : Latin G) (p : StateLaw) (n : ℕ) (c : G) :
    let P : ProbDist (Word G n) := ProbDist.uniform
    let y : Word G n → Word G n := fun a => mate L c ∘ a
    given P id id = 0 ∧ given P id y = 0 ∧
    equivocation P id L id y p = (1 - p.pmf 1 - p.pmf 2) * (n * log2 (Fintype.card G)) := by
  intro P y
  have iy : Function.Injective y := fun _ _ e => funext fun i => mate_injective L c (congrFun e i)
  have ix : Function.Injective (@id (Word G n)) := Function.injective_id
  have j : ∀ f : Word G n → Word G n, H P (pair id f) = n * log2 (Fintype.card G) :=
    fun f => uniform_word n (fun _ _ e => congrArg Prod.fst e)
  have k : H P (total L id y) = 0 := by
    rw [← H_unit P]
    apply H_eq
    intro a b
    simp [funext_iff, total, y, mate_spec]
  refine ⟨sub_eq_zero.mpr ((j id).trans (uniform_word n ix).symm),
    sub_eq_zero.mpr ((j y).trans (uniform_word n iy).symm), ?_⟩
  have u := entropy_lower P L id y p
  rw [j, k, mul_zero, add_zero] at u
  have v : ∀ s : Word State n, H P (obs L id y s) ≤
      (directSet s).card * log2 (Fintype.card G) := by
    intro s
    apply le_trans _ (pick_bound P id (directSet s))
    apply H_le
    intro a b e
    funext i
    have d : s i = 1 ∨ s i = 2 → a i = b i :=
      fun f => (pick_eq id _ _ _).mp e i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f⟩)
    by_cases h : s i = 1 ∨ s i = 2
    · simp [obs,y,d h]
    · simp [obs, view, y, (not_or.mp h).1, (not_or.mp h).2, mate_spec]
  have a := Finset.sum_le_sum (s := Finset.univ) fun s _ =>
    mul_le_mul_of_nonneg_left (v s) ((iidDist p n).nonneg s)
  have b : (∑ s, (iidDist p n).pmf s * ((directSet s).card : ℝ)) =
      n * (p.pmf 1 + p.pmf 2) := by
    simpa [directSet, State, Fin.sum_univ_succ] using mean_size p (fun s => s = 1 ∨ s = 2) n
  simp only [← mul_assoc, ← Finset.sum_mul, b] at a
  simp only [equivocation, given, j, mul_sub, Finset.sum_sub_distrib, average_const]
  linarith

theorem common_rate (L : Latin G) (p : StateLaw) :
    (1 - p.pmf 1 - p.pmf 2) * log2 (Fintype.card G) ∈ Rates L p := by
  intro ε he
  let c := Classical.arbitrary G
  refine ⟨Word G 1, Word G 1, inferInstance, inferInstance, 1, by decide, ProbDist.uniform, id,
    id, fun a => mate L c ∘ a, ?_⟩
  obtain ⟨u,v,w⟩ := common_witness L p 1 c
  rw [u,v,w]
  simp [he.le]

theorem capacity_shearer (L : Latin G) (p : StateLaw) :
    (1 - p.pmf 1 - p.pmf 2) * log2 (Fintype.card G) ≤ capacity L p ∧
    capacity L p ≤ factor p * log2 (Fintype.card G) :=
  ⟨le_csSup ⟨_, rates_shearer L p⟩ (common_rate L p),
    csSup_le ⟨_, common_rate L p⟩ (rates_shearer L p)⟩

theorem reduction (L : Latin G) (p q : StateLaw) (κ : ℝ)
    (hp0 : p.pmf 0 = 0) (hp3 : p.pmf 3 = 1/2)
    (hq0 : q.pmf 0 = 0) (hq3 : 1/2 ≤ q.pmf 3) (hs : 0 < q.pmf 1 + q.pmf 2)
    (ha : p.pmf 1 = q.pmf 1 / (2 * (q.pmf 1 + q.pmf 2))) (h : Balanced L p κ) :
    capacity L q = q.pmf 3 * log2 (Fintype.card G) := by
  have u := weights p
  have v := weights q
  have t : 2 * (q.pmf 1 + q.pmf 2) * p.pmf 1 = q.pmf 1 := by
    rw [ha, mul_div_cancel₀ _ (by positivity)]
  apply le_antisymm
  · refine csSup_le ⟨_, common_rate L q⟩ (mixing L p q κ hp3 h (2 * (q.pmf 1 + q.pmf 2))
      (by positivity) (by linarith) ?_)
    intro a
    fin_cases a <;> norm_num [forced] <;> nlinarith
  · rw [show q.pmf 3 = 1 - q.pmf 1 - q.pmf 2 by linarith]
    exact (capacity_shearer L q).1

run_cmd do
  for result in #[``mate_spec, ``mate_injective, ``uniform_word, ``pick_bound, ``mean_size, ``common_witness, ``common_rate, ``capacity_shearer, ``reduction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
