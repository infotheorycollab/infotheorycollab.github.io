import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerForce

/-! Coordinatewise mixtures of the balanced law and the pure sum law. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable [Nonempty G]

theorem good_base (L : Latin G) (p : StateLaw) (κ : ℝ) (hp : p.pmf 3 = 1/2)
    (h : Balanced L p κ) (n : ℕ) : Good L (max κ 1) (fun _ : Fin n => p) := by
  intro Ω A C _ _ _ P m x y z
  have u := given_nonneg P m (pair x z)
  have v := given_nonneg P m (pair y z)
  by_cases hn : 0 < n
  · have b := balanced_cond h hn P m x y z
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp]
    change (∑ s, (iidDist p n).pmf s * _) ≤ _
    linarith only [b, mul_le_mul_of_nonneg_right (le_max_left κ 1) (add_nonneg u v)]
  · have hn' := Nat.eq_zero_of_not_pos hn
    have g : ∀ s, given P m (pair (obs L x y s) z) ≤ given P m (pair x z) := by
      intro s
      apply given_le
      intro i j e
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨funext fun k => (Nat.not_lt_zero k.val (hn' ▸ k.isLt)).elim, e.2⟩
    refine le_trans (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (g s)
      ((productWeight (fun _ => p)).nonneg s)) ?_
    rw [average_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [show n • p.pmf 3 = 0 by rw [hn', zero_smul], zero_mul, zero_add]
    linarith only [v, mul_le_mul_of_nonneg_right (le_max_right κ 1) (add_nonneg u v)]

theorem good_forced (L : Latin G) (p : StateLaw) (κ : ℝ) (hp : p.pmf 3 = 1/2)
    (h : Balanced L p κ) (r : Fin n → StateLaw) (hr : ∀ i, r i = p ∨ r i = forced) :
    Good L (max κ 1) r := by
  induction n with
  | zero =>
    rw [show r = fun _ => p by funext i; exact Fin.elim0 i]
    exact good_base L p κ hp h _
  | succ n ih =>
    by_cases h₁ : ∀ i, r i = p
    · rw [funext h₁]
      exact good_base L p κ hp h _
    push Not at h₁
    obtain ⟨i,hi⟩ := h₁
    exact forced_step L _ (le_trans zero_le_one (le_max_right κ 1)) r i
      ((hr i).resolve_left hi) (ih _ fun j => hr _)

theorem mix_prod {ι : Type} [Fintype ι] [DecidableEq ι] (s : Finset ι) (i : ι) (h : i ∉ s)
    (a b c : ι → ℝ) (t : ℝ) (e : a i = t * b i + (1-t) * c i) :
    (∏ j, if j ∈ insert i s then a j else b j) =
      t * (∏ j, if j ∈ s then a j else b j) +
      (1-t) * (∏ j, if j ∈ s then a j else if j = i then c j else b j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => if j ∈ s then a j else b j) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => if j ∈ s then a j else if j = i then c j else b j)
        (Finset.mem_univ i)]
  have g : ∀ j ∈ Finset.univ.erase i, j ≠ i := fun _ hj => (Finset.mem_erase.mp hj).1
  simp only [Finset.mem_insert, h, ↓reduceIte, true_or, e]
  have h1 : (∏ j ∈ Finset.univ.erase i, if j = i ∨ j ∈ s then a j else b j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ s then a j else b j :=
    Finset.prod_congr rfl (fun j hj => by simp [g j hj])
  have h2 : (∏ j ∈ Finset.univ.erase i, if j ∈ s then a j else if j = i then c j else b j) =
      ∏ j ∈ Finset.univ.erase i, if j ∈ s then a j else b j :=
    Finset.prod_congr rfl (fun j hj => by simp [g j hj])
  rw [h1, h2]
  ring

theorem good_mix (L : Latin G) (p q : StateLaw) (κ : ℝ) (hp : p.pmf 3 = 1/2)
    (h : Balanced L p κ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (e : ∀ a, q.pmf a = t * p.pmf a + (1-t) * forced.pmf a)
    (s : Finset (Fin n)) (r : Fin n → StateLaw) (hr : ∀ i, r i = p ∨ r i = forced) :
    Good L (max κ 1) (fun i => if i ∈ s then q else r i) := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp only [Finset.notMem_empty, ↓reduceIte]; exact good_forced L p κ hp h r hr
  | @insert i s hi ih =>
    let b := fun j => if j = i then p else r j
    let c := fun j => if j = i then forced else r j
    have hb : Good L (max κ 1) (fun j => if j ∈ s then q else b j) := ih b (by intro j; unfold b; split; exact Or.inl rfl; exact hr j)
    have hc : Good L (max κ 1) (fun j => if j ∈ s then q else c j) := ih c (by intro j; unfold c; split; exact Or.inr rfl; exact hr j)
    let f := fun j => if j ∈ insert i s then q else r j
    let g := fun j => if j ∈ s then q else b j
    let k := fun j => if j ∈ s then q else c j
    have ew : ∀ w, (productWeight f).pmf w =
        t * (productWeight g).pmf w + (1-t) * (productWeight k).pmf w := by
      intro w
      have m := mix_prod s i hi (fun j => q.pmf (w j)) (fun j => (b j).pmf (w j))
        (fun j => forced.pmf (w j)) t (by simpa [b] using e (w i))
      have u : f = fun j => if j ∈ insert i s then q else b j := by
        funext j
        by_cases a : j = i <;> simp [f,b,a]
      have v : c = fun j => if j = i then forced else b j := by
        funext j
        by_cases a : j = i <;> simp [b,c,a]
      rw [u]
      unfold k
      rw [v]
      have pm : ∀ (d : Prop) [Decidable d] (p q : StateLaw) (a : State),
          (if d then p else q).pmf a = if d then p.pmf a else q.pmf a := by
        intro d _ p q a; split <;> rfl
      simp only [g, productWeight, pm]
      exact m
    have es : (∑ j, (f j).pmf 3) =
        t * (∑ j, (g j).pmf 3) + (1-t) * (∑ j, (k j).pmf 3) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases a : j = i
      · subst j; simpa [f,g,k,b,c,hi] using e 3
      · simp [f,g,k,b,c,a]; ring
    intro Ω A C _ _ _ P m x y z
    change (∑ w, (productWeight f).pmf w * _) ≤ (∑ j, (f j).pmf 3) * _ + _
    simp only [ew, es, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have d := mul_le_mul_of_nonneg_left (hb P m x y z) ht
    have a := mul_le_mul_of_nonneg_left (hc P m x y z) (sub_nonneg.mpr ht')
    unfold g k
    linarith only [a,d]

run_cmd do
  for result in #[``good_base, ``good_forced, ``mix_prod, ``good_mix] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
