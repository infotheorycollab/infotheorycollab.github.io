import InfoTheory.Bridge.Mathlib
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.MarkerBracket
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.RoutingRigidity

/-!
# Multinomial Entropy and Discrete Concavity

Establishes the discrete concavity of multinomial entropy `f(k) = H(Mult(k, r))` via the
Markov chain `E₁ → M_{k-1} → M_k`, exact evaluations for `k = 0, 1, 2, 3` matching
`Δ₂(r)` and `Δ₃(r)`, and the upper bound
`f(k) ≤ k H(r) - Δ₂(r) (k - 1) - Δ₃(r) (k - 2)_+`
used in the proof of Theorem 4 (`thm:sharpened-frag`).
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known

private lemma negPLogP_zero : negPLogP 0 = 0 := by simp [negPLogP]
private lemma negPLogP_one : negPLogP 1 = 0 := by simp [negPLogP, log2]

/-- Pushing a probability distribution forward by an injective map preserves Shannon entropy. -/
theorem shannonEntropy_map_injective {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (hf : Function.Injective f) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  unfold shannonEntropy
  have hzero : ∀ b : β, b ∉ Finset.univ.image f → negPLogP ((P.map f).pmf b) = 0 := by
    intro b hb
    have hpmf : (P.map f).pmf b = 0 := by
      simp only [ProbDist.map]
      apply Finset.sum_eq_zero
      intro a _
      have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
      simp [hne]
    rw [hpmf, negPLogP_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun b _ hb => hzero b hb)]
  rw [Finset.sum_image (fun a _ a' _ h => hf h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [hf.ne hne]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Product distribution of `k` i.i.d. draws from `r : ProbDist (Fin m)`. -/
noncomputable def iidDist {m : ℕ} (r : ProbDist (Fin m)) (k : ℕ) :
    ProbDist (Fin k → Fin m) where
  pmf s := ∏ t : Fin k, r.pmf (s t)
  nonneg s := Finset.prod_nonneg fun t _ => r.nonneg (s t)
  sum_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin m) => r.pmf i)]
    simp [r.sum_one]

/-- Shannon entropy of `k` i.i.d. draws from `r` equals `k * H(r)`. -/
theorem shannonEntropy_iidDist {m : ℕ} (r : ProbDist (Fin m)) (k : ℕ) :
    shannonEntropy (iidDist r k) = (k : ℝ) * shannonEntropy r := by
  induction k with
  | zero =>
    unfold shannonEntropy
    have hsub : Subsingleton (Fin 0 → Fin m) := inferInstance
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    have h1 : (iidDist r 0).pmf Fin.elim0 = 1 := by simp [iidDist]
    rw [h1, negPLogP_one]; ring
  | succ k ih =>
    let e : (Fin m × (Fin k → Fin m)) ≃ (Fin (k + 1) → Fin m) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun s => (s 0, fun t => s t.succ)
        left_inv := fun ⟨a, s⟩ => by
          ext
          · simp
          · simp
        right_inv := fun s => by
          ext t
          refine Fin.cases ?_ ?_ t
          · simp
          · intro i; simp }
    have hmap : (ProbDist.prod r (iidDist r k)).map e = iidDist r (k + 1) := by
      classical
      apply probDist_ext
      intro s
      simp only [ProbDist.map]
      rw [Finset.sum_eq_single (e.symm s)]
      · rw [e.apply_symm_apply]
        simp [ProbDist.prod, iidDist, e, Fin.prod_univ_succ]
      · intro p _ hne
        have : e p ≠ s := fun h => hne (e.injective (h.trans (e.apply_symm_apply s).symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hmap, shannonEntropy_map_equiv, shannonEntropy_prod, ih]
    push_cast; ring

/-- The finite type of `m`-category count vectors summing to `k`. -/
abbrev MultType (m k : ℕ) : Type :=
  { c : Fin m → Fin (k + 1) // ∑ i : Fin m, (c i).1 = k }

/-- Count vector of a length-`k` sequence in `Fin m`. -/
def countVec {m k : ℕ} (s : Fin k → Fin m) : MultType m k :=
  ⟨fun i => ⟨(Finset.univ.filter (fun t : Fin k => s t = i)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩,
   by
     have h : ∑ i : Fin m, (Finset.univ.filter (fun t : Fin k => s t = i)).card =
         (Finset.univ : Finset (Fin k)).card := by
       rw [← Finset.card_biUnion]
       · congr 1; ext t; simp
       · intro i _ j _ hij
         dsimp only [Function.onFun]
         rw [Finset.disjoint_left]
         intro t ht1 ht2
         simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
         exact hij (ht1.symm.trans ht2)
     simpa using h⟩

/-- Increment coordinate `e` of a count vector in `MultType m k` to obtain `MultType m (k + 1)`. -/
def addOne {m k : ℕ} (e : Fin m) (c : MultType m k) : MultType m (k + 1) :=
  ⟨fun i => if i = e then ⟨(c.1 i).1 + 1, Nat.succ_lt_succ (c.1 i).2⟩
            else ⟨(c.1 i).1, Nat.lt_succ_of_lt (c.1 i).2⟩,
   by
     have hsum : ∑ i : Fin m, (if i = e then (c.1 i).1 + 1 else (c.1 i).1) =
         (∑ i : Fin m, (c.1 i).1) + 1 := by
       have hsplit : ∀ i : Fin m,
           (if i = e then (c.1 i).1 + 1 else (c.1 i).1) = (c.1 i).1 + (if i = e then 1 else 0) := by
         intro i; split_ifs <;> omega
       simp [hsplit, Finset.sum_add_distrib]
     have hcast : ∑ i : Fin m,
         (if i = e then (⟨(c.1 i).1 + 1, Nat.succ_lt_succ (c.1 i).2⟩ : Fin (k + 2))
          else ⟨(c.1 i).1, Nat.lt_succ_of_lt (c.1 i).2⟩).1 =
         ∑ i : Fin m, (if i = e then (c.1 i).1 + 1 else (c.1 i).1) := by
       refine Finset.sum_congr rfl fun i _ => ?_
       split_ifs <;> rfl
     rw [hcast, hsum, c.2]⟩

lemma addOne_injective {m k : ℕ} (e : Fin m) : Function.Injective (addOne (k := k) e) := by
  intro c₁ c₂ h
  apply Subtype.ext
  funext i
  have hi := congr_arg (fun x : MultType m (k + 1) => (x.1 i).1) h
  dsimp [addOne] at hi
  apply Fin.ext
  by_cases hie : i = e
  · rw [if_pos hie, if_pos hie] at hi; dsimp at hi; omega
  · rw [if_neg hie, if_neg hie] at hi; exact hi

lemma addOne_comm {m k : ℕ} (e₁ e₂ : Fin m) (c : MultType m k) :
    addOne e₁ (addOne e₂ c) = addOne e₂ (addOne e₁ c) := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have hval : ∀ {k' : ℕ} (e : Fin m) (d : MultType m k'),
      ((addOne e d).1 i).1 = (d.1 i).1 + if i = e then 1 else 0 := fun e d => by
    dsimp only [addOne]; split_ifs <;> rfl
  simp only [hval]
  omega

lemma countVec_cons {m k : ℕ} (e : Fin m) (s : Fin k → Fin m) :
    countVec (Fin.cons (α := fun _ => Fin m) e s) = addOne e (countVec s) := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  dsimp [countVec, addOne]
  have hcard : (Finset.univ.filter (fun t : Fin (k + 1) =>
      Fin.cons (α := fun _ => Fin m) e s t = i)).card =
      (if e = i then 1 else 0) + (Finset.univ.filter (fun t : Fin k => s t = i)).card := by
    rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
    have hnot : (0 : Fin (k + 1)) ∉ (Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter
        (fun t : Fin (k + 1) => Fin.cons (α := fun _ => Fin m) e s t = i) := by
      simp
    have hmap : ((Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩).filter
        (fun t : Fin (k + 1) => Fin.cons (α := fun _ => Fin m) e s t = i)).card =
        (Finset.univ.filter (fun t : Fin k => s t = i)).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    by_cases hei : e = i
    · rw [if_pos (by simpa using hei), if_pos hei, Finset.card_insert_of_notMem hnot, hmap]
      omega
    · rw [if_neg (by simpa using hei), if_neg hei, hmap, zero_add]
  have hval : ((addOne e (countVec s)).1 i).1 =
      ((countVec s).1 i).1 + if i = e then 1 else 0 := by
    dsimp only [addOne]; split_ifs <;> rfl
  change (Finset.univ.filter (fun t : Fin (k + 1) =>
      Fin.cons (α := fun _ => Fin m) e s t = i)).card = ((addOne e (countVec s)).1 i).1
  rw [hcard, hval]
  dsimp only [countVec]
  by_cases hie : i = e
  · subst hie; simp only [↓reduceIte]; omega
  · simp only [hie, Ne.symm hie, ↓reduceIte, zero_add, add_zero]

/-- The multinomial distribution `Mult(k, r)` on `MultType m k`. -/
noncomputable def multDist {m : ℕ} (r : ProbDist (Fin m)) (k : ℕ) :
    ProbDist (MultType m k) :=
  (iidDist r k).map countVec

/-- The multinomial entropy `f(k) = H(Mult(k, r))`. -/
noncomputable def multEntropy {m : ℕ} (r : ProbDist (Fin m)) (k : ℕ) : ℝ :=
  shannonEntropy (multDist r k)

theorem multEntropy_zero {m : ℕ} (r : ProbDist (Fin m)) :
    multEntropy r 0 = 0 := by
  unfold multEntropy shannonEntropy
  have hsub : Subsingleton (MultType m 0) := ⟨fun a b => by
    apply Subtype.ext; funext i; exact Fin.ext (by omega)⟩
  let c0 : MultType m 0 := countVec Fin.elim0
  rw [Fintype.sum_subsingleton _ c0]
  have h1 : (multDist r 0).pmf c0 = 1 := by
    have htot := (multDist r 0).sum_one
    rwa [Fintype.sum_subsingleton _ c0] at htot
  rw [h1, negPLogP_one]

theorem multEntropy_one {m : ℕ} (r : ProbDist (Fin m)) :
    multEntropy r 1 = shannonEntropy r := by
  classical
  let f : Fin m → MultType m 1 := fun i => countVec (fun _ : Fin 1 => i)
  have hf_inj : Function.Injective f := by
    intro i j h
    have hi := congr_arg (fun c : MultType m 1 => (c.1 i).1) h
    dsimp [f, countVec] at hi
    by_contra hij
    have h1 : (Finset.univ.filter (fun _ : Fin 1 => i = i)).card = 1 := by simp
    have h0 : (Finset.univ.filter (fun _ : Fin 1 => j = i)).card = 0 := by
      simp [Ne.symm hij]
    omega
  have hmap : r.map f = multDist r 1 := by
    apply probDist_ext
    intro c
    simp only [ProbDist.map, multDist, iidDist]
    let e : Fin m ≃ (Fin 1 → Fin m) :=
      { toFun := fun i _ => i
        invFun := fun s => s 0
        left_inv := fun _ => rfl
        right_inv := fun s => by ext t; fin_cases t; rfl }
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfe : f (e.symm s) = countVec s := by
      dsimp [f, e]; congr 1; ext t; fin_cases t; rfl
    rw [hfe]
    have hprod : ∏ t : Fin 1, r.pmf (s t) = r.pmf (e.symm s) := by
      simp [e]
    rw [hprod]
  rw [multEntropy, ← hmap, shannonEntropy_map_injective r f hf_inj]

/-- Helper: `multDist r (j + 1)` as the output marginal of adding a single draw `e ~ r`
to `multDist r j`. -/
lemma multDist_succ_pmf {m : ℕ} (r : ProbDist (Fin m)) (j : ℕ) (c : MultType m (j + 1)) :
    (multDist r (j + 1)).pmf c =
      ∑ e : Fin m, r.pmf e * ((multDist r j).map (addOne e)).pmf c := by
  classical
  let ev : (Fin m × (Fin j → Fin m)) ≃ (Fin (j + 1) → Fin m) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun s => (s 0, fun t => s t.succ)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun s => by ext t; refine Fin.cases (by simp) (fun _ => by simp) t }
  simp only [multDist, ProbDist.map]
  rw [← Equiv.sum_comp ev, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hright :
      ∑ c' : MultType m j,
        (if addOne e c' = c then
          ∑ s : Fin j → Fin m, if countVec s = c' then (iidDist r j).pmf s else 0
         else 0) =
      ∑ s : Fin j → Fin m, if addOne e (countVec s) = c then (iidDist r j).pmf s else 0 := by
    calc ∑ c' : MultType m j,
          (if addOne e c' = c then
            ∑ s : Fin j → Fin m, if countVec s = c' then (iidDist r j).pmf s else 0
           else 0)
        = ∑ c' : MultType m j, ∑ s : Fin j → Fin m,
            if addOne e c' = c ∧ countVec s = c' then (iidDist r j).pmf s else 0 := by
          refine Finset.sum_congr rfl fun c' _ => ?_
          by_cases h : addOne e c' = c <;> simp [h]
      _ = ∑ s : Fin j → Fin m, ∑ c' : MultType m j,
            if addOne e c' = c ∧ countVec s = c' then (iidDist r j).pmf s else 0 :=
          Finset.sum_comm
      _ = ∑ s : Fin j → Fin m, if addOne e (countVec s) = c then (iidDist r j).pmf s else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_eq_single (countVec s)]
          · simp
          · intro c' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
  trans (r.pmf e * ∑ s : Fin j → Fin m, if addOne e (countVec s) = c then (iidDist r j).pmf s else 0)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcons : countVec (ev (e, s)) = addOne e (countVec s) := countVec_cons e s
    have hpmf : (iidDist r (j + 1)).pmf (ev (e, s)) = r.pmf e * (iidDist r j).pmf s := by
      simp [iidDist, ev, Fin.prod_univ_succ]
    rw [hcons, hpmf]
    split_ifs <;> ring
  · congr 1
    convert hright.symm

/-- **Discrete concavity of multinomial entropy**: for all `j : ℕ`,
`f(j + 2) - f(j + 1) ≤ f(j + 1) - f(j)`.
Proved via the Data Processing Inequality (`mutualInfo_channel_right_le`) on the
Markov chain `E₁ → M_{j+1} → M_{j+2}`. -/
theorem multEntropy_concave {m : ℕ} (r : ProbDist (Fin m)) (j : ℕ) :
    multEntropy r (j + 2) - multEntropy r (j + 1) ≤
      multEntropy r (j + 1) - multEntropy r j := by
  classical
  -- Channel W₁ : E₁ ↦ E₁ + M_j (so joint (E₁, M_{j+1}) has I(E₁; M_{j+1}) = f(j+1) - f(j))
  let W₁ : DMC (Fin m) (MultType m (j + 1)) :=
    { trans := fun e c => ((multDist r j).map (addOne e)).pmf c
      nonneg := fun e c => ((multDist r j).map (addOne e)).nonneg c
      sum_one := fun e => ((multDist r j).map (addOne e)).sum_one }
  -- Channel K : M_{j+1} ↦ M_{j+1} + E_{j+2} (with E_{j+2} ~ r)
  let K : DMC (MultType m (j + 1)) (MultType m (j + 2)) :=
    { trans := fun c c' => (r.map (fun e => addOne e c)).pmf c'
      nonneg := fun c c' => (r.map (fun e => addOne e c)).nonneg c'
      sum_one := fun c => (r.map (fun e => addOne e c)).sum_one }
  -- Apply DPI: I(E₁; M_{j+2}) ≤ I(E₁; M_{j+1})
  have hdpi := mutualInfo_channel_right_le (W₁.joint r) K
  -- Compute I(E₁; M_{j+1}) = f(j+1) - f(j)
  have hMI1 : mutualInfo (W₁.joint r) = multEntropy r (j + 1) - multEntropy r j := by
    change W₁.mutualInfo r = _
    rw [mutualInfo_eq_entropy_output_sub]
    have hout : (W₁.joint r).snd = multDist r (j + 1) := by
      apply probDist_ext; intro c
      simp only [ProbDist.snd, DMC.joint, W₁]
      exact (multDist_succ_pmf r j c).symm
    have hrow : ∀ e : Fin m, ∑ y : MultType m (j + 1), negPLogP (W₁.trans e y) = multEntropy r j :=
      fun e => by
        simpa [W₁, shannonEntropy, multEntropy] using
          shannonEntropy_map_injective (multDist r j) (addOne e) (addOne_injective e)
    simp_rw [hout, hrow, ← Finset.sum_mul, r.sum_one, one_mul, multEntropy]
  -- Show ((dmcLiftRight K).joint (W₁.joint r)).snd = W₂.joint r
  -- where W₂ : E₁ ↦ E₁ + M_{j+1}
  let W₂ : DMC (Fin m) (MultType m (j + 2)) :=
    { trans := fun e c => ((multDist r (j + 1)).map (addOne e)).pmf c
      nonneg := fun e c => ((multDist r (j + 1)).map (addOne e)).nonneg c
      sum_one := fun e => ((multDist r (j + 1)).map (addOne e)).sum_one }
  have hcomp : ((dmcLiftRight (α := Fin m) K).joint (W₁.joint r)).snd = W₂.joint r := by
    apply probDist_ext
    intro ⟨e, c'⟩
    simp only [ProbDist.snd, DMC.joint, dmcLiftRight]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ e' : Fin m,
        ∑ c : MultType m (j + 1),
          r.pmf e' * W₁.trans e' c * (if e' = e then K.trans c c' else 0) =
        if e' = e then ∑ c : MultType m (j + 1), r.pmf e * W₁.trans e c * K.trans c c' else 0 := by
      intro e'
      by_cases he : e' = e
      · subst he; simp
      · simp [he]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
    congr 1
    -- Need: ∑ c, W₁.trans e c * K.trans c c' = W₂.trans e c'
    dsimp only [W₁, K, W₂]
    -- Expand W₂.trans e c' = ((multDist r (j+1)).map (addOne e)).pmf c'
    simp only [ProbDist.map]
    have hstep1 :
        ∑ c : MultType m (j + 1),
          (∑ d : MultType m j, if addOne e d = c then (multDist r j).pmf d else 0) *
          (∑ e₂ : Fin m, if addOne e₂ c = c' then r.pmf e₂ else 0) =
        ∑ e₂ : Fin m, ∑ d : MultType m j,
          if addOne e (addOne e₂ d) = c' then r.pmf e₂ * (multDist r j).pmf d else 0 := by
      calc ∑ c : MultType m (j + 1),
            (∑ d : MultType m j, if addOne e d = c then (multDist r j).pmf d else 0) *
            (∑ e₂ : Fin m, if addOne e₂ c = c' then r.pmf e₂ else 0)
          = ∑ c : MultType m (j + 1), ∑ d : MultType m j,
              if addOne e d = c then
                (multDist r j).pmf d * (∑ e₂ : Fin m, if addOne e₂ c = c' then r.pmf e₂ else 0)
              else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs <;> ring
        _ = ∑ d : MultType m j, ∑ c : MultType m (j + 1),
              if addOne e d = c then
                (multDist r j).pmf d * (∑ e₂ : Fin m, if addOne e₂ c = c' then r.pmf e₂ else 0)
              else 0 := Finset.sum_comm
        _ = ∑ d : MultType m j,
              (multDist r j).pmf d * (∑ e₂ : Fin m, if addOne e₂ (addOne e d) = c' then r.pmf e₂ else 0) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_eq_single (addOne e d)]
            · simp
            · intro c _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ d : MultType m j, ∑ e₂ : Fin m,
              if addOne e (addOne e₂ d) = c' then r.pmf e₂ * (multDist r j).pmf d else 0 := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₂ _ => ?_
            rw [addOne_comm e₂ e d]
            split_ifs <;> ring
        _ = ∑ e₂ : Fin m, ∑ d : MultType m j,
              if addOne e (addOne e₂ d) = c' then r.pmf e₂ * (multDist r j).pmf d else 0 :=
            Finset.sum_comm
    have hstep2 :
        ∑ c : MultType m (j + 1),
          (if addOne e c = c' then (multDist r (j + 1)).pmf c else 0) =
        ∑ e₂ : Fin m, ∑ d : MultType m j,
          if addOne e (addOne e₂ d) = c' then r.pmf e₂ * (multDist r j).pmf d else 0 := by
      simp_rw [multDist_succ_pmf]
      calc ∑ c : MultType m (j + 1),
            (if addOne e c = c' then
              ∑ e₂ : Fin m, r.pmf e₂ *
                ((multDist r j).map (addOne e₂)).pmf c
             else 0)
          = ∑ c : MultType m (j + 1), ∑ e₂ : Fin m, ∑ d : MultType m j,
              if addOne e₂ d = c ∧ addOne e c = c' then r.pmf e₂ * (multDist r j).pmf d else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : addOne e c = c'
            · simp only [hc, and_true, ↓reduceIte, ProbDist.map]
              refine Finset.sum_congr rfl fun e₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              split_ifs <;> ring
            · simp [hc]
        _ = ∑ e₂ : Fin m, ∑ c : MultType m (j + 1), ∑ d : MultType m j,
              if addOne e₂ d = c ∧ addOne e c = c' then r.pmf e₂ * (multDist r j).pmf d else 0 :=
            Finset.sum_comm
        _ = ∑ e₂ : Fin m, ∑ d : MultType m j, ∑ c : MultType m (j + 1),
              if addOne e₂ d = c ∧ addOne e c = c' then r.pmf e₂ * (multDist r j).pmf d else 0 := by
            refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_comm
        _ = ∑ e₂ : Fin m, ∑ d : MultType m j,
              if addOne e (addOne e₂ d) = c' then r.pmf e₂ * (multDist r j).pmf d else 0 := by
            refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_eq_single (addOne e₂ d)]
            · simp
            · intro c _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    convert hstep1.trans hstep2.symm
  have hMI2 : mutualInfo (W₂.joint r) = multEntropy r (j + 2) - multEntropy r (j + 1) := by
    change W₂.mutualInfo r = _
    rw [mutualInfo_eq_entropy_output_sub]
    have hout : (W₂.joint r).snd = multDist r (j + 2) := by
      apply probDist_ext; intro c
      simp only [ProbDist.snd, DMC.joint, W₂]
      exact (multDist_succ_pmf r (j + 1) c).symm
    have hrow : ∀ e : Fin m, ∑ y : MultType m (j + 2), negPLogP (W₂.trans e y) = multEntropy r (j + 1) :=
      fun e => by
        simpa [W₂, shannonEntropy, multEntropy] using
          shannonEntropy_map_injective (multDist r (j + 1)) (addOne e) (addOne_injective e)
    simp_rw [hout, hrow, ← Finset.sum_mul, r.sum_one, one_mul, multEntropy]
  rw [hcomp, hMI2, hMI1] at hdpi
  exact hdpi

/-- Helper: `negPLogP (a * b) = b * negPLogP a + a * negPLogP b` for `a, b ≥ 0`. -/
lemma negPLogP_mul_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = b * negPLogP a + a * negPLogP b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [negPLogP_zero]
  by_cases hb0 : b = 0
  · subst hb0; simp [negPLogP_zero]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hab' : 0 < a * b := mul_pos ha' hb'
  simp only [negPLogP, log2, not_le.mpr ha', not_le.mpr hb', not_le.mpr hab', ↓reduceIte,
    Real.log_mul ha'.ne' hb'.ne']
  ring

/-- Exact formula `f(2) = 2 H(r) - Δ₂(r)`. -/
theorem multEntropy_two {m : ℕ} (r : ProbDist (Fin m)) :
    multEntropy r 2 = 2 * shannonEntropy r - Delta2 r := by
  classical
  -- Rewrite multEntropy r 2 as a sum over ordered pairs (a, b) weighted by 1 / (fiber size)
  -- Easier: use the entropy of iidDist r 2 = 2 H(r) and subtract H(S | M_2)!
  -- Specifically, for any s : Fin 2 → Fin m:
  -- if s 0 = s 1, fiber of countVec s has size 1, so (multDist r 2).pmf (countVec s) = (iidDist r 2).pmf s.
  -- if s 0 ≠ s 1, fiber of countVec s has size 2, so (multDist r 2).pmf (countVec s) = 2 * (iidDist r 2).pmf s.
  have hfiber : ∀ s : Fin 2 → Fin m,
      (multDist r 2).pmf (countVec s) =
        (if s 0 = s 1 then 1 else 2) * (iidDist r 2).pmf s := by
    intro s
    simp only [multDist, ProbDist.map]
    by_cases h01 : s 0 = s 1
    · simp only [h01, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hne
        have hcv : countVec s' ≠ countVec s := by
          intro h
          have hc := congr_arg (fun c : MultType m 2 => (c.1 (s 0)).1) h
          dsimp [countVec] at hc
          have hs : (Finset.univ.filter (fun t : Fin 2 => s t = s 0)).card = 2 := by
            have : Finset.univ.filter (fun t : Fin 2 => s t = s 0) = Finset.univ := by
              ext t; fin_cases t <;> simp [h01]
            rw [this]; simp
          rw [hs] at hc
          have hall : ∀ t : Fin 2, s' t = s 0 := by
            have hsub := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (show (Finset.univ : Finset (Fin 2)).card ≤ _ by rw [hc]; simp)
            intro t
            have ht : t ∈ Finset.univ.filter (fun t : Fin 2 => s' t = s 0) := by
              rw [hsub]; exact Finset.mem_univ t
            exact (Finset.mem_filter.mp ht).2
          apply hne; funext t; fin_cases t
          · exact hall 0
          · exact (hall 1).trans h01
        simp [hcv]
      · intro h; exact absurd (Finset.mem_univ s) h
    · simp only [h01, ↓reduceIte]
      let sSwap : Fin 2 → Fin m := fun t => if t = 0 then s 1 else s 0
      have hsSwap_ne : sSwap ≠ s := fun h => h01 (congr_fun h 0).symm
      have hsSwap_cv : countVec sSwap = countVec s := by
        apply Subtype.ext; funext i; apply Fin.ext
        dsimp [countVec, sSwap]
        by_cases hi0 : s 0 = i <;> by_cases hi1 : s 1 = i
        · exact absurd (hi0.trans hi1.symm) h01
        · have h1 : (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then s 1 else s 0) = i)) = {1} := by
            ext t; fin_cases t <;> simp [hi0, hi1]
          have h2 : (Finset.univ.filter (fun t : Fin 2 => s t = i)) = {0} := by
            ext t; fin_cases t <;> simp [hi0, hi1]
          rw [h1, h2]; simp
        · have h1 : (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then s 1 else s 0) = i)) = {0} := by
            ext t; fin_cases t <;> simp [hi0, hi1]
          have h2 : (Finset.univ.filter (fun t : Fin 2 => s t = i)) = {1} := by
            ext t; fin_cases t <;> simp [hi0, hi1]
          rw [h1, h2]; simp
        · have h1 : (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then s 1 else s 0) = i)) = ∅ := by
            ext t; fin_cases t <;> simp [hi0, hi1]
          have h2 : (Finset.univ.filter (fun t : Fin 2 => s t = i)) = ∅ := by
            ext t; fin_cases t <;> simp [hi0, hi1]
          rw [h1, h2]
      have hsSwap_pmf : (iidDist r 2).pmf sSwap = (iidDist r 2).pmf s := by
        simp [iidDist, sSwap, Fin.prod_univ_two, mul_comm]
      have honly : ∀ s' : Fin 2 → Fin m, countVec s' = countVec s → s' = s ∨ s' = sSwap := by
        intro s' h
        have h0 := congr_arg (fun c : MultType m 2 => (c.1 (s 0)).1) h
        have h1 := congr_arg (fun c : MultType m 2 => (c.1 (s 1)).1) h
        dsimp [countVec] at h0 h1
        have hcard0 : (Finset.univ.filter (fun t : Fin 2 => s t = s 0)).card = 1 := by
          have : Finset.univ.filter (fun t : Fin 2 => s t = s 0) = {0} := by
            ext t; fin_cases t <;> simp [Ne.symm h01]
          rw [this]; simp
        have hcard1 : (Finset.univ.filter (fun t : Fin 2 => s t = s 1)).card = 1 := by
          have : Finset.univ.filter (fun t : Fin 2 => s t = s 1) = {1} := by
            ext t; fin_cases t <;> simp [h01]
          rw [this]; simp
        rw [hcard0] at h0; rw [hcard1] at h1
        obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun t : Fin 2 => s' t = s 0)).card)
        obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun t : Fin 2 => s' t = s 1)).card)
        have hs'0 : s' t0 = s 0 := (Finset.mem_filter.mp ht0).2
        have hs'1 : s' t1 = s 1 := (Finset.mem_filter.mp ht1).2
        fin_cases t0 <;> fin_cases t1
        · exact absurd (hs'0.symm.trans hs'1) h01
        · left; funext t; fin_cases t <;> assumption
        · right; funext t; fin_cases t <;> simpa [sSwap]
        · exact absurd (hs'0.symm.trans hs'1) h01
      rw [← Finset.sum_subset (Finset.subset_univ ({s, sSwap} : Finset (Fin 2 → Fin m)))]
      · rw [Finset.sum_pair hsSwap_ne.symm]
        simp [hsSwap_cv, hsSwap_pmf]; ring
      · intro s' _ hs'
        have hcv : countVec s' ≠ countVec s := fun h => by
          rcases honly s' h with rfl | rfl <;> simp at hs'
        simp [hcv]
  -- Now compute multEntropy r 2 = ∑ c, negPLogP ((multDist r 2).pmf c)
  -- using ∑ c, f c = ∑ s, (if s 0 = s 1 then 1 else 1/2) * f (countVec s)
  have hsum_fiber :
      multEntropy r 2 = ∑ s : Fin 2 → Fin m,
        (if s 0 = s 1 then (1 : ℝ) else 1 / 2) * negPLogP ((multDist r 2).pmf (countVec s)) := by
    unfold multEntropy shannonEntropy
    -- Use Finset.sum_fiberwise_of_maps_to
    rw [← Finset.sum_fiberwise_of_maps_to (g := countVec) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hex : ∃ s : Fin 2 → Fin m, countVec s = c
    · obtain ⟨s, rfl⟩ := hex
      by_cases h01 : s 0 = s 1
      · have hfilt : Finset.univ.filter (fun s' : Fin 2 → Fin m => countVec s' = countVec s) = {s} := by
          ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h
            have hc := congr_arg (fun c : MultType m 2 => (c.1 (s 0)).1) h
            dsimp [countVec] at hc
            have hs : (Finset.univ.filter (fun t : Fin 2 => s t = s 0)).card = 2 := by
              have : Finset.univ.filter (fun t : Fin 2 => s t = s 0) = Finset.univ := by
                ext t; fin_cases t <;> simp [h01]
              rw [this]; simp
            rw [hs] at hc
            have hsub := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (show (Finset.univ : Finset (Fin 2)).card ≤ _ by rw [hc]; simp)
            funext t
            have ht : s' t = s 0 := by
              have hm : t ∈ Finset.univ.filter (fun t : Fin 2 => s' t = s 0) := by
                rw [hsub]; exact Finset.mem_univ t
              exact (Finset.mem_filter.mp hm).2
            fin_cases t
            · exact ht
            · exact ht.trans h01
          · rintro rfl; rfl
        rw [hfilt, Finset.sum_singleton, if_pos h01, one_mul]
      · let sSwap : Fin 2 → Fin m := fun t => if t = 0 then s 1 else s 0
        have hsSwap_ne : sSwap ≠ s := fun h => h01 (congr_fun h 0).symm
        have hfilt : Finset.univ.filter (fun s' : Fin 2 → Fin m => countVec s' = countVec s) = {s, sSwap} := by
          ext s'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro h
            have h0 := congr_arg (fun c : MultType m 2 => (c.1 (s 0)).1) h
            have h1 := congr_arg (fun c : MultType m 2 => (c.1 (s 1)).1) h
            dsimp [countVec] at h0 h1
            have hcard0 : (Finset.univ.filter (fun t : Fin 2 => s t = s 0)).card = 1 := by
              have : Finset.univ.filter (fun t : Fin 2 => s t = s 0) = {0} := by
                ext t; fin_cases t <;> simp [Ne.symm h01]
              rw [this]; simp
            have hcard1 : (Finset.univ.filter (fun t : Fin 2 => s t = s 1)).card = 1 := by
              have : Finset.univ.filter (fun t : Fin 2 => s t = s 1) = {1} := by
                ext t; fin_cases t <;> simp [h01]
              rw [this]; simp
            rw [hcard0] at h0; rw [hcard1] at h1
            obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun t : Fin 2 => s' t = s 0)).card)
            obtain ⟨t1, ht1⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun t : Fin 2 => s' t = s 1)).card)
            have hs'0 : s' t0 = s 0 := (Finset.mem_filter.mp ht0).2
            have hs'1 : s' t1 = s 1 := (Finset.mem_filter.mp ht1).2
            fin_cases t0 <;> fin_cases t1
            · exact absurd (hs'0.symm.trans hs'1) h01
            · left; funext t; fin_cases t <;> assumption
            · right; funext t; fin_cases t <;> simpa [sSwap]
            · exact absurd (hs'0.symm.trans hs'1) h01
          · rintro (rfl | rfl)
            · rfl
            · apply Subtype.ext; funext i; apply Fin.ext
              dsimp [countVec, sSwap]
              by_cases hi0 : s 0 = i <;> by_cases hi1 : s 1 = i
              · exact absurd (hi0.trans hi1.symm) h01
              · have h1 : (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then s 1 else s 0) = i)) = {1} := by
                  ext t; fin_cases t <;> simp [hi0, hi1]
                have h2 : (Finset.univ.filter (fun t : Fin 2 => s t = i)) = {0} := by
                  ext t; fin_cases t <;> simp [hi0, hi1]
                rw [h1, h2]; simp
              · have h1 : (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then s 1 else s 0) = i)) = {0} := by
                  ext t; fin_cases t <;> simp [hi0, hi1]
                have h2 : (Finset.univ.filter (fun t : Fin 2 => s t = i)) = {1} := by
                  ext t; fin_cases t <;> simp [hi0, hi1]
                rw [h1, h2]; simp
              · have h1 : (Finset.univ.filter (fun t : Fin 2 => (if t = 0 then s 1 else s 0) = i)) = ∅ := by
                  ext t; fin_cases t <;> simp [hi0, hi1]
                have h2 : (Finset.univ.filter (fun t : Fin 2 => s t = i)) = ∅ := by
                  ext t; fin_cases t <;> simp [hi0, hi1]
                rw [h1, h2]
        have hsSwap_01 : sSwap 0 ≠ sSwap 1 := fun h => h01 h.symm
        have hsSwap_cv : countVec sSwap = countVec s := by
          have : sSwap ∈ Finset.univ.filter (fun s' : Fin 2 → Fin m => countVec s' = countVec s) := by
            rw [hfilt]; simp
          exact (Finset.mem_filter.mp this).2
        rw [hfilt, Finset.sum_pair hsSwap_ne.symm, if_neg h01, if_neg hsSwap_01, hsSwap_cv]
        ring
    · push_neg at hex
      have hfilt : Finset.univ.filter (fun s' : Fin 2 → Fin m => countVec s' = c) = ∅ := by
        ext s'; simp [hex s']
      have hpmf0 : (multDist r 2).pmf c = 0 := by
        simp only [multDist, ProbDist.map]
        apply Finset.sum_eq_zero; intro s _; simp [hex s]
      rw [hfilt, Finset.sum_empty, hpmf0, negPLogP_zero]
  rw [hsum_fiber]
  -- Simplify each summand using hfiber and negPLogP_mul_eq
  have hterm : ∀ s : Fin 2 → Fin m,
      (if s 0 = s 1 then (1 : ℝ) else 1 / 2) * negPLogP ((multDist r 2).pmf (countVec s)) =
      negPLogP ((iidDist r 2).pmf s) - (if s 0 = s 1 then 0 else (iidDist r 2).pmf s) := by
    intro s
    rw [hfiber s]
    by_cases h01 : s 0 = s 1
    · simp [h01]
    · simp only [h01, ↓reduceIte]
      rw [negPLogP_mul_eq (by norm_num : (0 : ℝ) ≤ 2) ((iidDist r 2).nonneg s)]
      have h2 : negPLogP 2 = -2 := by
        simp [negPLogP, log2, div_self (Real.log_pos one_lt_two).ne']
      rw [h2]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : ∑ s : Fin 2 → Fin m, negPLogP ((iidDist r 2).pmf s) = 2 * shannonEntropy r := by
    simpa [shannonEntropy] using shannonEntropy_iidDist r 2
  have h2 : ∑ s : Fin 2 → Fin m, (if s 0 = s 1 then (0 : ℝ) else (iidDist r 2).pmf s) =
      Delta2 r := by
    unfold Delta2
    have htot := (iidDist r 2).sum_one
    have hsplit : ∑ s : Fin 2 → Fin m, (iidDist r 2).pmf s =
        (∑ s : Fin 2 → Fin m, if s 0 = s 1 then (iidDist r 2).pmf s else 0) +
        (∑ s : Fin 2 → Fin m, if s 0 = s 1 then 0 else (iidDist r 2).pmf s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    have heq : ∑ s : Fin 2 → Fin m, (if s 0 = s 1 then (iidDist r 2).pmf s else 0) =
        ∑ i : Fin m, r.pmf i ^ 2 := by
      let ev : (Fin m × Fin m) ≃ (Fin 2 → Fin m) :=
        { toFun := fun p t => if t = 0 then p.1 else p.2
          invFun := fun s => (s 0, s 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun s => by ext t; fin_cases t <;> rfl }
      rw [← Equiv.sum_comp ev, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [ev, iidDist, Fin.prod_univ_two, sq]
      · intro j _ hji; simp [ev, Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    linarith
  rw [h1, h2]

/-- Exact formula `f(3) = 3 H(r) - 2 Δ₂(r) - Δ₃(r)`. -/
theorem multEntropy_three {m : ℕ} (r : ProbDist (Fin m)) :
    multEntropy r 3 = 3 * shannonEntropy r - 2 * Delta2 r - Delta3 r := by
  classical
  -- Classify each s : Fin 3 → Fin m by fiber size k(s) ∈ {1, 3, 6}:
  -- k(s) = 1 iff s 0 = s 1 ∧ s 1 = s 2 (all equal)
  -- k(s) = 6 iff s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2 (all distinct)
  -- k(s) = 3 otherwise (two equal, one distinct)
  let fiberSize (s : Fin 3 → Fin m) : ℕ :=
    (Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s)).card
  have hfiber_pmf : ∀ s : Fin 3 → Fin m,
      (multDist r 3).pmf (countVec s) = (fiberSize s : ℝ) * (iidDist r 3).pmf s := by
    intro s
    simp only [multDist, ProbDist.map, fiberSize]
    have heq_pmf : ∀ s' : Fin 3 → Fin m, countVec s' = countVec s →
        (iidDist r 3).pmf s' = (iidDist r 3).pmf s := by
      intro s' h
      -- Product of r.pmf (s' t) = ∏ i, r.pmf i ^ (countVec s' i)
      have hprod : ∀ u : Fin 3 → Fin m,
          (iidDist r 3).pmf u = ∏ i : Fin m, r.pmf i ^ ((countVec u).1 i).1 := fun u => by
        simp only [iidDist, countVec]
        rw [← Finset.prod_fiberwise_of_maps_to (g := u) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hconst : ∏ t ∈ Finset.univ.filter (fun t : Fin 3 => u t = i), r.pmf (u t) =
            ∏ _t ∈ Finset.univ.filter (fun t : Fin 3 => u t = i), r.pmf i := by
          refine Finset.prod_congr rfl fun t ht => ?_
          rw [(Finset.mem_filter.mp ht).2]
        rw [hconst, Finset.prod_const]
      rw [hprod s', hprod s, h]
    trans (∑ s' ∈ Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s),
          (iidDist r 3).pmf s')
    · convert (Finset.sum_filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s)
        (fun s' => (iidDist r 3).pmf s')).symm
    · have hconst : ∑ s' ∈ Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s),
          (iidDist r 3).pmf s' =
          ∑ _s' ∈ Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s),
            (iidDist r 3).pmf s :=
        Finset.sum_congr rfl fun s' hs' => heq_pmf s' (Finset.mem_filter.mp hs').2
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hfiber_pos : ∀ s : Fin 3 → Fin m, 0 < fiberSize s := fun s =>
    Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩⟩
  -- Express multEntropy r 3 as ∑ s, (1 / fiberSize s) * negPLogP ((multDist r 3).pmf (countVec s))
  have hsum_fiber :
      multEntropy r 3 = ∑ s : Fin 3 → Fin m,
        ((fiberSize s : ℝ)⁻¹) * negPLogP ((multDist r 3).pmf (countVec s)) := by
    unfold multEntropy shannonEntropy
    rw [← Finset.sum_fiberwise_of_maps_to (g := countVec) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hex : ∃ s : Fin 3 → Fin m, countVec s = c
    · obtain ⟨s, rfl⟩ := hex
      have hconst : ∀ s' ∈ Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s),
          ((fiberSize s' : ℝ)⁻¹) * negPLogP ((multDist r 3).pmf (countVec s')) =
          ((fiberSize s : ℝ)⁻¹) * negPLogP ((multDist r 3).pmf (countVec s)) := by
        intro s' hs'
        have hcv : countVec s' = countVec s := (Finset.mem_filter.mp hs').2
        have hfs : fiberSize s' = fiberSize s := by simp only [fiberSize, hcv]
        rw [hcv, hfs]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hne : (fiberSize s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hfiber_pos s).ne'
      show negPLogP ((multDist r 3).pmf (countVec s)) =
        (fiberSize s : ℝ) * ((fiberSize s : ℝ)⁻¹ * negPLogP ((multDist r 3).pmf (countVec s)))
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · push_neg at hex
      have hfilt : Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = c) = ∅ := by
        ext s'; simp [hex s']
      have hpmf0 : (multDist r 3).pmf c = 0 := by
        simp only [multDist, ProbDist.map]
        apply Finset.sum_eq_zero; intro s _; simp [hex s]
      rw [hfilt, Finset.sum_empty, hpmf0, negPLogP_zero]
  -- Simplify each summand: (1 / k) * negPLogP (k * p) = negPLogP p - p * log₂ k
  have hterm : ∀ s : Fin 3 → Fin m,
      ((fiberSize s : ℝ)⁻¹) * negPLogP ((multDist r 3).pmf (countVec s)) =
      negPLogP ((iidDist r 3).pmf s) -
        (iidDist r 3).pmf s * (Real.log (fiberSize s : ℝ) / Real.log 2) := by
    intro s
    rw [hfiber_pmf s, negPLogP_mul_eq (Nat.cast_nonneg _) ((iidDist r 3).nonneg s)]
    have hpos : (0 : ℝ) < fiberSize s := Nat.cast_pos.mpr (hfiber_pos s)
    have hneg : negPLogP (fiberSize s : ℝ) = -(fiberSize s : ℝ) * (Real.log (fiberSize s : ℝ) / Real.log 2) := by
      unfold negPLogP log2
      rw [if_neg (not_le.mpr hpos)]
    rw [hneg]
    field_simp [hpos.ne']
    ring
  rw [hsum_fiber]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : ∑ s : Fin 3 → Fin m, negPLogP ((iidDist r 3).pmf s) = 3 * shannonEntropy r := by
    simpa [shannonEntropy] using shannonEntropy_iidDist r 3
  -- Now determine fiberSize s for each of the 3 pattern types!
  -- Using Perm (Fin 3): s' has the same countVec as s iff ∃ σ : Equiv.Perm (Fin 3), s' = s ∘ σ
  have hfiber_val : ∀ s : Fin 3 → Fin m,
      fiberSize s =
        if s 0 = s 1 ∧ s 1 = s 2 then 1
        else if s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2 then 6
        else 3 := by
    intro s
    -- Prove countVec s' = countVec s ↔ ∃ σ : Equiv.Perm (Fin 3), s' = s ∘ σ
    -- Even simpler: direct enumeration of the 6 permutations of Fin 3!
    let a := s 0; let b := s 1; let c := s 2
    let mk3 : Fin m → Fin m → Fin m → (Fin 3 → Fin m) := fun x y z t =>
      match t with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
    have hs_eq : s = mk3 a b c := by
      ext t; fin_cases t <;> rfl
    have hmem : ∀ s' : Fin 3 → Fin m, countVec s' = countVec s ↔
        s' ∈ ({mk3 a b c, mk3 a c b, mk3 b a c, mk3 b c a, mk3 c a b, mk3 c b a} : Finset (Fin 3 → Fin m)) := by
      intro s'
      have hcard_eq : countVec s' = countVec s ↔
          ∀ i : Fin m, (Finset.univ.filter (fun t : Fin 3 => s' t = i)).card =
                       (Finset.univ.filter (fun t : Fin 3 => s t = i)).card := by
        constructor
        · intro h i
          exact congr_arg (fun v : MultType m 3 => (v.1 i).1) h
        · intro h
          apply Subtype.ext; funext i; apply Fin.ext; exact h i
      rw [hcard_eq]
      have h3 : ∀ u : Fin 3 → Fin m, ∀ i : Fin m,
          (Finset.univ.filter (fun t : Fin 3 => u t = i)).card =
            (if u 0 = i then 1 else 0) + (if u 1 = i then 1 else 0) + (if u 2 = i then 1 else 0) := by
        intro u i
        have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
        split_ifs <;> simp
      simp_rw [h3]
      constructor
      · intro h
        -- Convert to multiset equality {s' 0, s' 1, s' 2} = {a, b, c}
        have hms : ({s' 0, s' 1, s' 2} : Multiset (Fin m)) = {a, b, c} := by
          ext i
          have hc_eq : ∀ x y z : Fin m,
              Multiset.count i ({x, y, z} : Multiset (Fin m)) =
              (if x = i then 1 else 0) + (if y = i then 1 else 0) + (if z = i then 1 else 0) := by
            intro x y z
            simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
              beq_iff_eq]
            split_ifs <;> omega
          rw [hc_eq, hc_eq]
          exact h i
        have hmk : ∀ x y z, s' 0 = x → s' 1 = y → s' 2 = z → s' = mk3 x y z := by
          intro x y z hx hy hz; funext t; fin_cases t <;> assumption
        have h2eq : ∀ x₁ x₂ y₁ y₂ : Fin m, ({x₁, x₂} : Multiset (Fin m)) = {y₁, y₂} →
            (x₁ = y₁ ∧ x₂ = y₂) ∨ (x₁ = y₂ ∧ x₂ = y₁) := by
          intro x₁ x₂ y₁ y₂ hpair
          have hmem1 : x₁ ∈ ({y₁, y₂} : Multiset (Fin m)) := by
            rw [← hpair]; exact Multiset.mem_cons_self x₁ {x₂}
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem1
          rcases hmem1 with rfl | rfl
          · left; exact ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right x₁).mp hpair)⟩
          · right
            rw [Multiset.pair_comm y₁ x₁] at hpair
            exact ⟨rfl, Multiset.singleton_inj.mp ((Multiset.cons_inj_right x₁).mp hpair)⟩
        have hmem0 : s' 0 ∈ ({a, b, c} : Multiset (Fin m)) := by
          rw [← hms]; exact Multiset.mem_cons_self (s' 0) {s' 1, s' 2}
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem0
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmem0 with h0a | h0b | h0c
        · rw [h0a] at hms
          have hrest : ({s' 1, s' 2} : Multiset (Fin m)) = {b, c} :=
            (Multiset.cons_inj_right a).mp hms
          rcases h2eq _ _ _ _ hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact hmk _ _ _ h0a h1 h2
          · right; left; exact hmk _ _ _ h0a h1 h2
        · rw [h0b] at hms
          have hswap : ({a, b, c} : Multiset (Fin m)) = {b, a, c} := by
            simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap a b {c}
          rw [hswap] at hms
          have hrest : ({s' 1, s' 2} : Multiset (Fin m)) = {a, c} :=
            (Multiset.cons_inj_right b).mp hms
          rcases h2eq _ _ _ _ hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; right; left; exact hmk _ _ _ h0b h1 h2
          · right; right; right; left; exact hmk _ _ _ h0b h1 h2
        · rw [h0c] at hms
          have hswap : ({a, b, c} : Multiset (Fin m)) = {c, a, b} := by
            simp only [Multiset.insert_eq_cons]
            calc a ::ₘ b ::ₘ {c} = a ::ₘ c ::ₘ {b} := congr_arg (a ::ₘ ·) (Multiset.pair_comm b c)
              _ = c ::ₘ a ::ₘ {b} := Multiset.cons_swap a c {b}
          rw [hswap] at hms
          have hrest : ({s' 1, s' 2} : Multiset (Fin m)) = {a, b} :=
            (Multiset.cons_inj_right c).mp hms
          rcases h2eq _ _ _ _ hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; right; right; right; left; exact hmk _ _ _ h0c h1 h2
          · right; right; right; right; right; exact hmk _ _ _ h0c h1 h2
      · intro hmem' i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [mk3, a, b, c]; try omega)
    have hfilt_eq : Finset.univ.filter (fun s' : Fin 3 → Fin m => countVec s' = countVec s) =
        {mk3 a b c, mk3 a c b, mk3 b a c, mk3 b c a, mk3 c a b, mk3 c b a} := by
      ext s'; simp [hmem]
    dsimp only [fiberSize]
    rw [hfilt_eq]
    have hmk_eq : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : Fin m,
        mk3 x₁ y₁ z₁ = mk3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
      intro x₁ y₁ z₁ x₂ y₂ z₂
      constructor
      · intro h
        exact ⟨congr_fun h 0, congr_fun h 1, congr_fun h 2⟩
      · rintro ⟨rfl, rfl, rfl⟩; rfl
    have hcard_fn : ∀ x y z : Fin m,
        ({mk3 x y z, mk3 x z y, mk3 y x z, mk3 y z x, mk3 z x y, mk3 z y x} : Finset _).card =
        if x = y ∧ y = z then 1
        else if x ≠ y ∧ y ≠ z ∧ x ≠ z then 6
        else 3 := by
      intro x y z
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z
      · subst hxy; subst hyz; simp
      · exact absurd (hxy.trans hyz) hxz
      · exact absurd (hxy.symm.trans hxz) hyz
      · subst hxy
        have h1 : mk3 x x z ≠ mk3 x z x := fun h => hxz ((hmk_eq _ _ _ _ _ _).mp h).2.1
        have h2 : mk3 x x z ≠ mk3 z x x := fun h => hxz ((hmk_eq _ _ _ _ _ _).mp h).1
        have h3 : mk3 x z x ≠ mk3 z x x := fun h => hxz ((hmk_eq _ _ _ _ _ _).mp h).1
        have hset : ({mk3 x x z, mk3 x z x, mk3 x x z, mk3 x z x, mk3 z x x, mk3 z x x} : Finset _) =
            {mk3 x x z, mk3 x z x, mk3 z x x} := by ext w; simp
        rw [hset]
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
        simp [hxz]
      · exact absurd (hxz.trans hyz.symm) hxy
      · subst hyz
        have h1 : mk3 x y y ≠ mk3 y x y := fun h => hxy ((hmk_eq _ _ _ _ _ _).mp h).1
        have h2 : mk3 x y y ≠ mk3 y y x := fun h => hxy ((hmk_eq _ _ _ _ _ _).mp h).1
        have h3 : mk3 y x y ≠ mk3 y y x := fun h => hxy ((hmk_eq _ _ _ _ _ _).mp h).2.1
        have hset : ({mk3 x y y, mk3 x y y, mk3 y x y, mk3 y y x, mk3 y x y, mk3 y y x} : Finset _) =
            {mk3 x y y, mk3 y x y, mk3 y y x} := by ext w; simp
        rw [hset]
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
        simp [hxy]
      · subst hxz
        have h1 : mk3 x y x ≠ mk3 x x y := fun h => hxy ((hmk_eq _ _ _ _ _ _).mp h).2.1.symm
        have h2 : mk3 x y x ≠ mk3 y x x := fun h => hxy ((hmk_eq _ _ _ _ _ _).mp h).1
        have h3 : mk3 x x y ≠ mk3 y x x := fun h => hxy ((hmk_eq _ _ _ _ _ _).mp h).1
        have hset : ({mk3 x y x, mk3 x x y, mk3 y x x, mk3 y x x, mk3 x x y, mk3 x y x} : Finset _) =
            {mk3 x y x, mk3 x x y, mk3 y x x} := by ext w; simp; tauto
        rw [hset]
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
        simp [hxy]
      · simp only [hxy, hyz, hxz, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        rw [Finset.card_insert_of_notMem (by simp [hmk_eq, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]),
          Finset.card_insert_of_notMem (by simp [hmk_eq, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]),
          Finset.card_insert_of_notMem (by simp [hmk_eq, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]),
          Finset.card_insert_of_notMem (by simp [hmk_eq, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]),
          Finset.card_insert_of_notMem (by simp [hmk_eq, hxy, hyz, hxz, Ne.symm hxy, Ne.symm hyz, Ne.symm hxz]),
          Finset.card_singleton]
    exact hcard_fn a b c
  -- Now evaluate ∑ s, (iidDist r 3).pmf s * log₂ (fiberSize s)
  have hlog6 : Real.log 6 / Real.log 2 = 1 + Real.log 3 / Real.log 2 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num), add_div,
      div_self (Real.log_pos one_lt_two).ne']
  -- Partition Fin 3 → Fin m into all-equal (P_eq), all-distinct (P_dist), two-equal (P_two)
  set P_eq : ℝ := ∑ s : Fin 3 → Fin m, if s 0 = s 1 ∧ s 1 = s 2 then (iidDist r 3).pmf s else 0
  set P_dist : ℝ := ∑ s : Fin 3 → Fin m,
    if s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2 then (iidDist r 3).pmf s else 0
  set P_two : ℝ := ∑ s : Fin 3 → Fin m,
    if ¬(s 0 = s 1 ∧ s 1 = s 2) ∧ ¬(s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2) then (iidDist r 3).pmf s else 0
  have hsum_log :
      ∑ s : Fin 3 → Fin m, (iidDist r 3).pmf s * (Real.log (fiberSize s : ℝ) / Real.log 2) =
      P_two * (Real.log 3 / Real.log 2) + P_dist * (1 + Real.log 3 / Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hfiber_val s]
    by_cases h_eq : s 0 = s 1 ∧ s 1 = s 2
    · have hnd : ¬(s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2) := fun h => h.1 h_eq.1
      simp [h_eq, hnd]
    · by_cases h_dist : s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2
      · simp [h_eq, h_dist, hlog6]
      · simp [h_eq, h_dist]
  -- Compute P_eq = S₃, P_two = 3(S₂ - S₃), P_dist = 1 - 3 S₂ + 2 S₃
  let ev3 : (Fin m × Fin m × Fin m) ≃ (Fin 3 → Fin m) :=
    { toFun := fun ⟨x, y, z⟩ t => match t with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
      invFun := fun s => (s 0, s 1, s 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun s => by funext t; fin_cases t <;> rfl }
  have hev3_pmf : ∀ x y z : Fin m, (iidDist r 3).pmf (ev3 (x, y, z)) = r.pmf x * r.pmf y * r.pmf z := by
    intro x y z
    simp only [iidDist, Fin.prod_univ_three, ev3, Equiv.coe_fn_mk]
  have hP_eq : P_eq = ∑ i : Fin m, r.pmf i ^ 3 := by
    dsimp [P_eq]
    rw [← Equiv.sum_comp ev3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [hev3_pmf]; dsimp only [ev3]; rw [if_pos ⟨rfl, rfl⟩]; ring
      · intro k _ hki; dsimp only [ev3]; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hji
      apply Finset.sum_eq_zero; intro k _; dsimp only [ev3]; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hP_two : P_two = 3 * ((∑ i : Fin m, r.pmf i ^ 2) - (∑ i : Fin m, r.pmf i ^ 3)) := by
    -- Split P_two into three disjoint cases: (0=1≠2), (0=2≠1), (1=2≠0)
    have hsplit : ∀ s : Fin 3 → Fin m,
        (if ¬(s 0 = s 1 ∧ s 1 = s 2) ∧ ¬(s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2) then (iidDist r 3).pmf s else 0) =
        (if s 0 = s 1 ∧ s 1 ≠ s 2 then (iidDist r 3).pmf s else 0) +
        (if s 0 = s 2 ∧ s 0 ≠ s 1 then (iidDist r 3).pmf s else 0) +
        (if s 1 = s 2 ∧ s 0 ≠ s 1 then (iidDist r 3).pmf s else 0) := by
      intro s
      by_cases h01 : s 0 = s 1 <;> by_cases h12 : s 1 = s 2 <;> by_cases h02 : s 0 = s 2 <;>
        simp_all
    dsimp [P_two]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpair : ∀ (x y z : Fin m → ℝ),
        (∑ i : Fin m, ∑ j : Fin m, if i ≠ j then r.pmf i ^ 2 * r.pmf j else 0) =
        (∑ i : Fin m, r.pmf i ^ 2) - (∑ i : Fin m, r.pmf i ^ 3) := fun _ _ _ => by
      have hinner : ∀ i : Fin m,
          (∑ j : Fin m, if i ≠ j then r.pmf i ^ 2 * r.pmf j else 0) =
          r.pmf i ^ 2 - r.pmf i ^ 3 := fun i => by
        have htot : ∑ j : Fin m, r.pmf i ^ 2 * r.pmf j = r.pmf i ^ 2 := by
          rw [← Finset.mul_sum, r.sum_one, mul_one]
        have hspl : ∑ j : Fin m, r.pmf i ^ 2 * r.pmf j =
            (∑ j : Fin m, if i = j then r.pmf i ^ 2 * r.pmf j else 0) +
            (∑ j : Fin m, if i ≠ j then r.pmf i ^ 2 * r.pmf j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
        have heq : (∑ j : Fin m, if i = j then r.pmf i ^ 2 * r.pmf j else 0) = r.pmf i ^ 3 := by
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro h; exact absurd (Finset.mem_univ i) h
        linarith
      simp_rw [hinner, Finset.sum_sub_distrib]
    have hA : (∑ s : Fin 3 → Fin m, if s 0 = s 1 ∧ s 1 ≠ s 2 then (iidDist r 3).pmf s else 0) =
        (∑ i : Fin m, r.pmf i ^ 2) - (∑ i : Fin m, r.pmf i ^ 3) := by
      rw [← Equiv.sum_comp ev3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1' : ∀ i : Fin m,
          (∑ j : Fin m, ∑ k : Fin m,
            if ev3 (i, j, k) 0 = ev3 (i, j, k) 1 ∧ ev3 (i, j, k) 1 ≠ ev3 (i, j, k) 2
            then (iidDist r 3).pmf (ev3 (i, j, k)) else 0) =
          ∑ k : Fin m, if i ≠ k then r.pmf i ^ 2 * r.pmf k else 0 := fun i => by
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hik : i ≠ k
          · rw [hev3_pmf]; dsimp only [ev3]; rw [if_pos ⟨rfl, hik⟩, if_pos hik]; ring
          · dsimp only [ev3]; simp [hik]
        · intro j _ hji; apply Finset.sum_eq_zero; intro k _; dsimp only [ev3]; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [h1']
      exact hpair r.pmf r.pmf r.pmf
    have hB : (∑ s : Fin 3 → Fin m, if s 0 = s 2 ∧ s 0 ≠ s 1 then (iidDist r 3).pmf s else 0) =
        (∑ i : Fin m, r.pmf i ^ 2) - (∑ i : Fin m, r.pmf i ^ 3) := by
      rw [← Equiv.sum_comp ev3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h1' : ∀ i : Fin m,
          (∑ j : Fin m, ∑ k : Fin m,
            if ev3 (i, j, k) 0 = ev3 (i, j, k) 2 ∧ ev3 (i, j, k) 0 ≠ ev3 (i, j, k) 1
            then (iidDist r 3).pmf (ev3 (i, j, k)) else 0) =
          ∑ j : Fin m, if i ≠ j then r.pmf i ^ 2 * r.pmf j else 0 := fun i => by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single i]
        · by_cases hij : i ≠ j
          · rw [hev3_pmf]; dsimp only [ev3]; rw [if_pos ⟨rfl, hij⟩, if_pos hij]; ring
          · dsimp only [ev3]; simp [hij]
        · intro k _ hki; dsimp only [ev3]; simp [Ne.symm hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [h1']
      exact hpair r.pmf r.pmf r.pmf
    have hC : (∑ s : Fin 3 → Fin m, if s 1 = s 2 ∧ s 0 ≠ s 1 then (iidDist r 3).pmf s else 0) =
        (∑ i : Fin m, r.pmf i ^ 2) - (∑ i : Fin m, r.pmf i ^ 3) := by
      rw [← Equiv.sum_comp ev3, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have h1' : ∀ j : Fin m,
          (∑ i : Fin m, ∑ k : Fin m,
            if ev3 (i, j, k) 1 = ev3 (i, j, k) 2 ∧ ev3 (i, j, k) 0 ≠ ev3 (i, j, k) 1
            then (iidDist r 3).pmf (ev3 (i, j, k)) else 0) =
          ∑ i : Fin m, if j ≠ i then r.pmf j ^ 2 * r.pmf i else 0 := fun j => by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · by_cases hji : j ≠ i
          · rw [hev3_pmf]; dsimp only [ev3]; rw [if_pos ⟨rfl, Ne.symm hji⟩, if_pos hji]; ring
          · push_neg at hji; subst hji; dsimp only [ev3]; simp
        · intro k _ hkj; dsimp only [ev3]; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [h1']
      exact hpair r.pmf r.pmf r.pmf
    rw [hA, hB, hC]; ring
  have hP_sum : P_eq + P_dist + P_two = 1 := by
    have htot := (iidDist r 3).sum_one
    dsimp [P_eq, P_dist, P_two]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [← htot]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h_eq : s 0 = s 1 ∧ s 1 = s 2
    · simp [h_eq]
    · by_cases h_dist : s 0 ≠ s 1 ∧ s 1 ≠ s 2 ∧ s 0 ≠ s 2
      · simp [h_eq, h_dist]
      · simp [h_eq, h_dist]
  rw [h1, hsum_log]
  unfold Delta2 Delta3 log2
  have hP_dist : P_dist = 1 - 3 * (∑ i : Fin m, r.pmf i ^ 2) + 2 * (∑ i : Fin m, r.pmf i ^ 3) := by
    linarith
  rw [hP_two, hP_dist]
  ring

/-- **Multinomial entropy upper bound (eq. (500))**: for all `k : ℕ`,
`f(k) ≤ k H(r) - Δ₂(r) (k - 1) - Δ₃(r) (k - 2)_+`. -/
theorem multEntropy_le {m : ℕ} (r : ProbDist (Fin m)) (k : ℕ) :
    multEntropy r k ≤
      (k : ℝ) * shannonEntropy r - Delta2 r * ((k - 1 : ℕ) : ℝ) -
        Delta3 r * ((k - 2 : ℕ) : ℝ) := by
  -- First show by induction that for all k ≥ 3, f(k) - f(k-1) ≤ f(3) - f(2)
  have hstep : ∀ n : ℕ, multEntropy r (n + 3) - multEntropy r (n + 2) ≤
      multEntropy r 3 - multEntropy r 2 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hc := multEntropy_concave r (n + 2)
      linarith
  have hdiff32 : multEntropy r 3 - multEntropy r 2 =
      shannonEntropy r - Delta2 r - Delta3 r := by
    rw [multEntropy_three, multEntropy_two]; ring
  match k with
  | 0 =>
    simp [multEntropy_zero]
  | 1 =>
    simp [multEntropy_one]
  | 2 =>
    rw [multEntropy_two]
    norm_num
  | n + 3 =>
    induction n with
    | zero =>
      rw [multEntropy_three]
      norm_num; ring_nf; exact le_rfl
    | succ n ih =>
      have hs := hstep (n + 1)
      rw [hdiff32] at hs
      have hsub1 : ((n + 1 + 3 - 1 : ℕ) : ℝ) = ((n + 3 - 1 : ℕ) : ℝ) + 1 := by
        have : n + 1 + 3 - 1 = (n + 3 - 1) + 1 := by omega
        rw [this]; push_cast; ring
      have hsub2 : ((n + 1 + 3 - 2 : ℕ) : ℝ) = ((n + 3 - 2 : ℕ) : ℝ) + 1 := by
        have : n + 1 + 3 - 2 = (n + 3 - 2) + 1 := by omega
        rw [this]; push_cast; ring
      have hcast : ((n + 1 + 3 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, hsub1, hsub2]
      linarith

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
