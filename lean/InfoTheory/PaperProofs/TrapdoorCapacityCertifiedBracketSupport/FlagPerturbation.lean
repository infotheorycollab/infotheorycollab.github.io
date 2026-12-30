import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.StationaryProcess
import InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracketSupport.ZeroRun

/-!
# Sparse Flag Perturbation, Divergence Bound, and Full Support (Theorem 1(c), Part 1)

This module formalizes the sparse `Bern(p)` flag-perturbation argument of Section III
(proof of Theorem 1(c), equations `(eq:flag_finite)` and `(eq:div_bound)`).
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket

/-! ### 1. Information-Theoretic Helpers for Flag Perturbations -/

private lemma map_comp_eq' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : β → γ) (P : ProbDist α) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  unfold ProbDist.map; dsimp only
  trans (∑ b : β, ∑ a : α, if g b = c then if f a = b then P.pmf a else 0 else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : g b = c
    · simp only [h, ↓reduceIte]
    · simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp only [↓reduceIte, Function.comp_apply]
    · intro b _ hne; split_ifs with h1 h2
      · exact absurd h2.symm hne
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma shannonEntropy_map_injective' {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (P : ProbDist α) :
    shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map; dsimp only
  have hterm : ∀ b : β, negPLogP (∑ a : α, if f a = b then P.pmf a else 0) =
      ∑ a : α, if f a = b then negPLogP (P.pmf a) else 0 := by
    intro b
    by_cases hex : ∃ a : α, f a = b
    · obtain ⟨a₀, rfl⟩ := hex
      rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
      · simp
      · intro a _ hne; simp [hf.ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ hne; simp [hf.ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push_neg at hex
      simp [hex, negPLogP]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For a joint distribution `P : ProbDist (α × β)`, `I(A; B) = H(A) - H(A | B)`. -/
lemma mutualInfo_eq_sub_condEntropy {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    mutualInfo P = shannonEntropy P.fst - condEntropy P := by
  unfold mutualInfo condEntropy; ring

/-- Data processing for mutual information under a deterministic map on the second variable:
`I(A; f(B)) ≤ I(A; B)`. -/
lemma mutualInfo_map_snd_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    mutualInfo (P.map (fun ab => (ab.1, f ab.2))) ≤ mutualInfo P := by
  let Q : ProbDist (α × β × γ) := P.map (fun ab => (ab.1, ab.2, f ab.2))
  have hcm : 0 ≤ condMutualInfo Q := InfoTheory.Bridge.condMutualInfo_nonneg Q
  unfold condMutualInfo at hcm
  dsimp only at hcm
  have hH_Q : shannonEntropy Q = shannonEntropy P :=
    shannonEntropy_map_injective' (fun a b h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1) P
  have hQ_yz : Q.map (fun t => (t.2.1, t.2.2)) = P.snd.map (fun b => (b, f b)) := by
    rw [show Q = P.map (fun ab => (ab.1, ab.2, f ab.2)) from rfl, map_comp_eq']
    classical
    apply probDist_ext; intro bg
    unfold ProbDist.map ProbDist.snd; dsimp only
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (b, f b) = bg
    · simp only [Function.comp_apply, hb, ↓reduceIte]
    · simp [Function.comp_apply, hb]
  have hH_yz : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = shannonEntropy P.snd := by
    rw [hQ_yz]
    exact shannonEntropy_map_injective' (fun b₁ b₂ h => (Prod.mk.inj h).1) P.snd
  have hQ_xz : Q.map (fun t => (t.1, t.2.2)) = P.map (fun ab => (ab.1, f ab.2)) := by
    rw [show Q = P.map (fun ab => (ab.1, ab.2, f ab.2)) from rfl, map_comp_eq']; rfl
  have hQ_z : Q.map (fun t => t.2.2) = (P.map (fun ab => (ab.1, f ab.2))).snd := by
    rw [show Q = P.map (fun ab => (ab.1, ab.2, f ab.2)) from rfl, map_comp_eq']
    classical
    apply probDist_ext; intro g
    unfold ProbDist.map ProbDist.snd; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x.1]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfst : (P.map (fun ab => (ab.1, f ab.2))).fst = P.fst := by
    classical
    apply probDist_ext; intro a
    unfold ProbDist.fst ProbDist.map; dsimp only
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single (f b)]
      · simp
      · intro g _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ hne
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro g _
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hH_Q, hH_yz, hQ_xz, hQ_z] at hcm
  unfold mutualInfo
  rw [hfst]
  linarith

/-- Binary distribution `Bern(p)^{\otimes N}` on `Fin N → Bool`. -/
noncomputable def bernVecDist (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbDist (Fin N → Bool) where
  pmf := fun e => ∏ j : Fin N, if e j then p else 1 - p
  nonneg := fun e => Finset.prod_nonneg fun j _ => by cases e j <;> simp <;> linarith
  sum_one := by
    induction N with
    | zero => simp
    | succ N ih =>
      let e : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) :=
        { toFun := fun ⟨b, r⟩ => Fin.cons b r
          invFun := fun v => (v 0, Fin.tail v)
          left_inv := fun ⟨b, r⟩ => by simp
          right_inv := fun v => Fin.cons_self_tail v }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hsplit : ∀ (b : Bool) (r : Fin N → Bool),
          (∏ j : Fin (N + 1), if (Fin.cons b r : Fin (N + 1) → Bool) j then p else 1 - p) =
          (if b then p else 1 - p) * ∏ j : Fin N, if r j then p else 1 - p := by
        intro b r; rw [Fin.prod_univ_succ]; simp
      simp_rw [e, Equiv.coe_fn_mk, hsplit, ← Finset.mul_sum, ih, mul_one, Fintype.sum_bool]
      simp

/-- The marginal of `bernVecDist N p` on coordinate `j` is `Bern(p)`. -/
lemma bernVecDist_marginal {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin N) :
    (bernVecDist N p hp0 hp1).map (fun e => e j) = ProbDist.bernoulli p hp0 hp1 := by
  classical
  apply probDist_ext; intro b
  unfold ProbDist.map ProbDist.bernoulli bernVecDist; dsimp only
  let eSplit : (Fin N → Bool) ≃ (Bool × ({i : Fin N // i ≠ j} → Bool)) :=
    { toFun := fun v => (v j, fun i => v i.1)
      invFun := fun ⟨bj, rest⟩ i => if h : i = j then bj else rest ⟨i, h⟩
      left_inv := fun v => by funext i; by_cases h : i = j <;> simp [h]
      right_inv := fun ⟨bj, rest⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨i, hi⟩; simp [hi] }
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [eSplit, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
    have hprod : ∀ rest : {i : Fin N // i ≠ j} → Bool,
        (∏ i : Fin N, if (if h : i = j then b else rest ⟨i, h⟩) then p else 1 - p) =
        (if b then p else 1 - p) *
          ∏ i : {i : Fin N // i ≠ j}, if rest i then p else 1 - p := by
      intro rest
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceDIte]
      congr 1
      refine Finset.prod_bij (fun (i : Fin N) (hi : i ∈ Finset.univ.erase j) =>
          (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin N // i ≠ j}))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
      · intro i hi; simp [(Finset.mem_erase.mp hi).1]
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum1 : (∑ rest : {i : Fin N // i ≠ j} → Bool,
        ∏ i : {i : Fin N // i ≠ j}, if rest i then p else 1 - p) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : {i : Fin N // i ≠ j}) (x : Bool) => if x then p else 1 - p)]
      apply Finset.prod_eq_one; intro _ _; simp
    rw [hsum1, mul_one]
  · intro b' _ hne
    apply Finset.sum_eq_zero; intro rest _
    simp [eSplit, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entropy of `bernVecDist N p` equals `N * binaryEntropy p`. -/
lemma shannonEntropy_bernVecDist (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shannonEntropy (bernVecDist N p hp0 hp1) = (N : ℝ) * binaryEntropy p := by
  induction N with
  | zero =>
    unfold shannonEntropy bernVecDist; simp [negPLogP, log2]
  | succ N ih =>
    let e : (Bool × (Fin N → Bool)) ≃ (Fin (N + 1) → Bool) :=
      { toFun := fun ⟨b, r⟩ => Fin.cons b r
        invFun := fun v => (v 0, Fin.tail v)
        left_inv := fun ⟨b, r⟩ => by simp
        right_inv := fun v => Fin.cons_self_tail v }
    have hprod : bernVecDist (N + 1) p hp0 hp1 =
        ((ProbDist.bernoulli p hp0 hp1).prod (bernVecDist N p hp0 hp1)).map e := by
      classical
      apply probDist_ext; intro v
      unfold ProbDist.map ProbDist.prod ProbDist.bernoulli bernVecDist; dsimp only
      rw [Finset.sum_eq_single (e.symm v)]
      · have hev : e (e.symm v) = v := e.apply_symm_apply v
        rw [if_pos hev, Fin.prod_univ_succ]; rfl
      · intro x _ hne
        have : e x ≠ v := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, shannonEntropy_map_injective' e.injective, InfoTheory.Bridge.shannonEntropy_prod, ih]
    have hbern : shannonEntropy (ProbDist.bernoulli p hp0 hp1) = binaryEntropy p := by
      unfold shannonEntropy ProbDist.bernoulli binaryEntropy; rw [Fintype.sum_bool]; simp
    rw [hbern]; push_cast; ring

/-- Subadditivity of conditional entropy: `H(E_1, ..., E_N | Y) ≤ ∑_j H(E_j | Y)`. -/
lemma condEntropy_vec_le_sum {N : ℕ} {β : Type*} [Fintype β]
    (P : ProbDist ((Fin N → Bool) × β)) :
    condEntropy P ≤ ∑ j : Fin N, condEntropy (P.map (fun eb => (eb.1 j, eb.2))) := by
  induction N with
  | zero =>
    unfold condEntropy; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hH : shannonEntropy P = shannonEntropy P.snd := by
      have he : P = P.snd.map (fun b => ((fun i : Fin 0 => i.elim0 : Fin 0 → Bool), b)) := by
        classical
        apply probDist_ext; intro ⟨e, b⟩
        unfold ProbDist.map ProbDist.snd; dsimp only
        rw [Finset.sum_eq_single b]
        · have he0 : (fun i : Fin 0 => i.elim0) = e := funext fun i => i.elim0
          simp only [he0, ↓reduceIte]
          rw [Finset.sum_eq_single e]
          · intro e' _ hne; exact absurd (funext fun i => i.elim0) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [he]
      exact shannonEntropy_map_injective'
        (f := fun b : β => ((fun i : Fin 0 => i.elim0 : Fin 0 → Bool), b))
        (fun b₁ b₂ h => (Prod.mk.inj h).2) P.snd
    linarith
  | succ N ih =>
    let P_tail : ProbDist ((Fin N → Bool) × β) := P.map (fun eb => (Fin.tail eb.1, eb.2))
    let P_head : ProbDist (Bool × β) := P.map (fun eb => (eb.1 0, eb.2))
    let Q : ProbDist (Bool × (Fin N → Bool) × β) := P.map (fun eb => (eb.1 0, Fin.tail eb.1, eb.2))
    have hcm : 0 ≤ condMutualInfo Q := InfoTheory.Bridge.condMutualInfo_nonneg Q
    unfold condMutualInfo at hcm
    dsimp only at hcm
    have hQ_H : shannonEntropy Q = shannonEntropy P := by
      apply shannonEntropy_map_injective' _ P
      intro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by rw [← Fin.cons_self_tail e₁, ← Fin.cons_self_tail e₂, h.1, h.2.1]) h.2.2
    have hQ_xz : Q.map (fun t => (t.1, t.2.2)) = P_head := by
      rw [show Q = P.map (fun eb => (eb.1 0, Fin.tail eb.1, eb.2)) from rfl, map_comp_eq']; rfl
    have hQ_yz : Q.map (fun t => (t.2.1, t.2.2)) = P_tail := by
      rw [show Q = P.map (fun eb => (eb.1 0, Fin.tail eb.1, eb.2)) from rfl, map_comp_eq']; rfl
    have hQ_z : Q.map (fun t => t.2.2) = P.snd := by
      rw [show Q = P.map (fun eb => (eb.1 0, Fin.tail eb.1, eb.2)) from rfl, map_comp_eq']
      classical
      apply probDist_ext; intro b
      unfold ProbDist.map ProbDist.snd; dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPhead_snd : P_head.snd = P.snd := by
      rw [← hQ_xz, ← hQ_z]
      classical
      apply probDist_ext; intro b
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.1]
      · simp
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hPtail_snd : P_tail.snd = P.snd := by
      rw [← hQ_yz, ← hQ_z]
      classical
      apply probDist_ext; intro b
      unfold ProbDist.snd ProbDist.map; dsimp only
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.2.1]
      · simp [Prod.ext_iff]
      · intro x _ hne; simp [Prod.ext_iff, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hQ_H, hQ_xz, hQ_yz, hQ_z] at hcm
    have hsub : condEntropy P ≤ condEntropy P_head + condEntropy P_tail := by
      unfold condEntropy; rw [hPhead_snd, hPtail_snd]; linarith
    have hih := ih P_tail
    have htail_j : ∀ j : Fin N, P_tail.map (fun tb => (tb.1 j, tb.2)) =
        P.map (fun eb => (eb.1 j.succ, eb.2)) := by
      intro j
      rw [show P_tail = P.map (fun eb => (Fin.tail eb.1, eb.2)) from rfl, map_comp_eq']
      rfl
    simp_rw [htail_j] at hih
    rw [Fin.sum_univ_succ]
    linarith

/-- Superadditivity of mutual information when `E ~ Bern(p)^{\otimes N}`:
`I(E; Y) ≥ ∑_j I(E_j; Y_j)` for any per-cell projections `f_j : β → γ`. -/
lemma mutualInfo_bernVec_superadd {N : ℕ} {β γ : Type*} [Fintype β] [Fintype γ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : ProbDist ((Fin N → Bool) × β)) (hE : P.fst = bernVecDist N p hp0 hp1)
    (f : Fin N → β → γ) :
    ∑ j : Fin N, mutualInfo (P.map (fun eb => (eb.1 j, f j eb.2))) ≤ mutualInfo P := by
  have h1 : ∀ j : Fin N,
      mutualInfo (P.map (fun eb => (eb.1 j, f j eb.2))) ≤
        mutualInfo (P.map (fun eb => (eb.1 j, eb.2))) := by
    intro j
    have hcomp : P.map (fun eb => (eb.1 j, f j eb.2)) =
        (P.map (fun eb => (eb.1 j, eb.2))).map (fun ab => (ab.1, f j ab.2)) := by
      rw [map_comp_eq']; rfl
    rw [hcomp]
    exact mutualInfo_map_snd_le _ _
  calc ∑ j : Fin N, mutualInfo (P.map (fun eb => (eb.1 j, f j eb.2)))
      ≤ ∑ j : Fin N, mutualInfo (P.map (fun eb => (eb.1 j, eb.2))) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ j : Fin N, (shannonEntropy (P.map (fun eb => (eb.1 j, eb.2))).fst -
          condEntropy (P.map (fun eb => (eb.1 j, eb.2)))) := by
        refine Finset.sum_congr rfl fun j _ => mutualInfo_eq_sub_condEntropy _
    _ = (∑ j : Fin N, binaryEntropy p) -
          ∑ j : Fin N, condEntropy (P.map (fun eb => (eb.1 j, eb.2))) := by
        rw [Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfst_j : (P.map (fun eb => (eb.1 j, eb.2))).fst = ProbDist.bernoulli p hp0 hp1 := by
          rw [← bernVecDist_marginal hp0 hp1 j, ← hE]
          classical
          apply probDist_ext; intro b
          unfold ProbDist.fst ProbDist.map; dsimp only
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : e j = b
          · simp only [he, ↓reduceIte]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single y]
            · simp [he]
            · intro y' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [he, ↓reduceIte]
            apply Finset.sum_eq_zero; intro y _
            apply Finset.sum_eq_zero; intro y' _
            simp [he]
        rw [hfst_j]
        unfold shannonEntropy ProbDist.bernoulli binaryEntropy; rw [Fintype.sum_bool]; simp
    _ ≤ shannonEntropy P.fst - condEntropy P := by
        rw [hE, shannonEntropy_bernVecDist, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith [condEntropy_vec_le_sum P]
    _ = mutualInfo P := (mutualInfo_eq_sub_condEntropy P).symm

/-- For a binary mixture `M = p V₁ + (1 - p) V₀`, `I(B; Y) ≥ p * D(V₁ ‖ M)`. -/
lemma binary_mixture_MI_ge_kl {α : Type*} [Fintype α]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (V₁ V₀ : ProbDist α) :
    let M : ProbDist α :=
      { pmf := fun a => p * V₁.pmf a + (1 - p) * V₀.pmf a
        nonneg := fun a => add_nonneg (mul_nonneg (le_of_lt hp0) (V₁.nonneg a))
          (mul_nonneg (by linarith) (V₀.nonneg a))
        sum_one := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, V₁.sum_one, V₀.sum_one]; ring }
    let P_BY : ProbDist (Bool × α) :=
      { pmf := fun ⟨b, a⟩ => if b then p * V₁.pmf a else (1 - p) * V₀.pmf a
        nonneg := fun ⟨b, a⟩ => by
          cases b <;> dsimp only
          · exact mul_nonneg (by linarith) (V₀.nonneg a)
          · exact mul_nonneg (le_of_lt hp0) (V₁.nonneg a)
        sum_one := by
          rw [Fintype.sum_prod_type, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum, V₁.sum_one, V₀.sum_one]; ring }
    p * klDivergence V₁ M ≤ mutualInfo P_BY := by
  intro M P_BY
  have hfst : P_BY.fst = ProbDist.bernoulli p (le_of_lt hp0) (le_of_lt hp1) := by
    apply probDist_ext; intro b
    unfold P_BY ProbDist.fst ProbDist.bernoulli; cases b <;> dsimp only <;>
      simp [← Finset.mul_sum, V₀.sum_one, V₁.sum_one]
  have hsnd : P_BY.snd = M := by
    apply probDist_ext; intro a
    unfold P_BY M ProbDist.snd; dsimp only; rw [Fintype.sum_bool]; simp
  have hMI_eq : mutualInfo P_BY = p * klDivergence V₁ M + (1 - p) * klDivergence V₀ M := by
    unfold mutualInfo shannonEntropy klDivergence
    rw [hfst, hsnd, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp only [P_BY, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hLHS : (negPLogP p + negPLogP (1 - p)) + (∑ a : α, negPLogP (M.pmf a)) -
        ((∑ a : α, negPLogP (p * V₁.pmf a)) + (∑ a : α, negPLogP ((1 - p) * V₀.pmf a))) =
        ∑ a : α, (p * (if V₁.pmf a ≤ 0 then 0 else V₁.pmf a * log2 (V₁.pmf a / M.pmf a)) +
          (1 - p) * (if V₀.pmf a ≤ 0 then 0 else V₀.pmf a * log2 (V₀.pmf a / M.pmf a))) := by
      have hterm : ∀ a : α,
          negPLogP (M.pmf a) - negPLogP (p * V₁.pmf a) - negPLogP ((1 - p) * V₀.pmf a) +
            V₁.pmf a * negPLogP p + V₀.pmf a * negPLogP (1 - p) =
          p * (if V₁.pmf a ≤ 0 then 0 else V₁.pmf a * log2 (V₁.pmf a / M.pmf a)) +
          (1 - p) * (if V₀.pmf a ≤ 0 then 0 else V₀.pmf a * log2 (V₀.pmf a / M.pmf a)) := by
        intro a
        have h1mp : 0 < 1 - p := by linarith
        by_cases h1 : V₁.pmf a ≤ 0 <;> by_cases h0 : V₀.pmf a ≤ 0
        · have hv1 : V₁.pmf a = 0 := le_antisymm h1 (V₁.nonneg a)
          have hv0 : V₀.pmf a = 0 := le_antisymm h0 (V₀.nonneg a)
          have hm : M.pmf a = 0 := by simp [M, hv1, hv0]
          simp [hv1, hv0, hm, negPLogP]
        · have hv1 : V₁.pmf a = 0 := le_antisymm h1 (V₁.nonneg a)
          have hv0 : 0 < V₀.pmf a := lt_of_not_ge h0
          have hm : M.pmf a = (1 - p) * V₀.pmf a := by simp [M, hv1]
          have hm_pos : 0 < M.pmf a := by rw [hm]; positivity
          simp only [hv1, le_refl, ↓reduceIte, h0, zero_mul, add_zero, mul_zero]
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hm_pos), if_pos (le_refl (0 : ℝ)),
            if_neg (not_le.mpr (mul_pos h1mp hv0)), if_neg (not_le.mpr h1mp), hm]
          rw [div_mul_eq_div_div, div_right_comm, div_self (ne_of_gt hv0), one_div, Real.log_inv]
          field_simp [hlog2]; ring
        · have hv1 : 0 < V₁.pmf a := lt_of_not_ge h1
          have hv0 : V₀.pmf a = 0 := le_antisymm h0 (V₀.nonneg a)
          have hm : M.pmf a = p * V₁.pmf a := by simp [M, hv0]
          have hm_pos : 0 < M.pmf a := by rw [hm]; positivity
          simp only [hv0, le_refl, ↓reduceIte, h1, zero_mul, add_zero, mul_zero]
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hm_pos), if_neg (not_le.mpr (mul_pos hp0 hv1)),
            if_pos (le_refl (0 : ℝ)), if_neg (not_le.mpr hp0), hm]
          rw [div_mul_eq_div_div, div_right_comm, div_self (ne_of_gt hv1), one_div, Real.log_inv]
          field_simp [hlog2]; ring
        · have hv1 : 0 < V₁.pmf a := lt_of_not_ge h1
          have hv0 : 0 < V₀.pmf a := lt_of_not_ge h0
          have hm_pos : 0 < M.pmf a := add_pos (mul_pos hp0 hv1) (mul_pos h1mp hv0)
          simp only [h1, h0, ↓reduceIte]
          unfold negPLogP log2
          rw [if_neg (not_le.mpr hm_pos), if_neg (not_le.mpr (mul_pos hp0 hv1)),
            if_neg (not_le.mpr (mul_pos h1mp hv0)), if_neg (not_le.mpr hp0), if_neg (not_le.mpr h1mp)]
          rw [Real.log_mul (ne_of_gt hp0) (ne_of_gt hv1), Real.log_mul (ne_of_gt h1mp) (ne_of_gt hv0),
            Real.log_div (ne_of_gt hv1) (ne_of_gt hm_pos), Real.log_div (ne_of_gt hv0) (ne_of_gt hm_pos)]
          have hm_def : M.pmf a = p * V₁.pmf a + (1 - p) * V₀.pmf a := rfl
          rw [hm_def]
          field_simp [hlog2]; ring
      rw [← Finset.sum_congr rfl fun a _ => hterm a]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, V₁.sum_one, V₀.sum_one, one_mul]
      ring
    rw [Finset.sum_add_distrib] at hLHS ⊢
    exact hLHS
  rw [hMI_eq]
  have hAbs0 : AbsCont V₀ M := fun a hm => by
    have h1 : 0 ≤ p * V₁.pmf a := mul_nonneg (le_of_lt hp0) (V₁.nonneg a)
    have h2 : 0 ≤ (1 - p) * V₀.pmf a := mul_nonneg (by linarith) (V₀.nonneg a)
    have : (1 - p) * V₀.pmf a = 0 := by
      have : p * V₁.pmf a + (1 - p) * V₀.pmf a = 0 := hm
      linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have hKL0 : 0 ≤ klDivergence V₀ M := InfoTheory.Bridge.klDivergence_nonneg V₀ M hAbs0
  nlinarith

/-! ### 2. Lower Semicontinuity of KL Divergence on a Finite Alphabet -/

private lemma klDivergence_lsc_absCont {α : Type*} [Fintype α]
    (V U : ProbDist α) (B : ℝ)
    (hseq : ∀ ε > 0, ∃ V₁ M : ProbDist α,
      AbsCont V₁ M ∧ klDivergence V₁ M ≤ B + ε ∧
      (∀ a : α, |V₁.pmf a - V.pmf a| ≤ ε) ∧ (∀ a : α, |M.pmf a - U.pmf a| ≤ ε)) :
    AbsCont V U := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro a hUa
  by_contra hVa
  have hVa_pos : 0 < V.pmf a := lt_of_le_of_ne (V.nonneg a) (Ne.symm hVa)
  set c := V.pmf a / 2 with hc_def
  have hc_pos : 0 < c := by positivity
  let M_exp := Real.exp (-(Real.log 2 * (|B| + 3 + 2 / Real.log 2) / c))
  have hM_pos : 0 < M_exp := Real.exp_pos _
  let ε := min (min (c / 2) 1) (c * M_exp / 2)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨V₁, M, hAbs1, hKL1, hV1, hM1⟩ := hseq ε hε_pos
  have hV1a : c ≤ V₁.pmf a := by
    have hsub := (abs_sub_le_iff.mp (hV1 a)).2
    have hεc : ε ≤ c / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hMa_le : M.pmf a ≤ ε := by
    have := (abs_sub_le_iff.mp (hM1 a)).1
    rw [hUa, sub_zero] at this; exact this
  have hMa_pos : 0 < M.pmf a := by
    by_contra h0
    have hM0 : M.pmf a = 0 := le_antisymm (not_lt.mp h0) (M.nonneg a)
    have := hAbs1 a hM0; linarith
  have hterm_ge : ∀ b : α,
      (if V₁.pmf b ≤ 0 then 0 else V₁.pmf b * log2 (V₁.pmf b / M.pmf b)) ≥
        (V₁.pmf b - M.pmf b) / Real.log 2 := by
    intro b
    by_cases hb : V₁.pmf b ≤ 0
    · rw [if_pos hb]
      have hv0 : V₁.pmf b = 0 := le_antisymm hb (V₁.nonneg b)
      rw [hv0, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (M.nonneg b)) (le_of_lt hlog2_pos)
    · rw [if_neg hb]
      have hvb : 0 < V₁.pmf b := lt_of_not_ge hb
      have hmb : 0 < M.pmf b := by
        by_contra h0; have := hAbs1 b (le_antisymm (not_lt.mp h0) (M.nonneg b)); linarith
      have hlog := Real.log_le_sub_one_of_pos (div_pos hmb hvb)
      rw [Real.log_div (ne_of_gt hmb) (ne_of_gt hvb)] at hlog
      unfold log2
      rw [Real.log_div (ne_of_gt hvb) (ne_of_gt hmb)]
      have h1 : V₁.pmf b - M.pmf b ≤ V₁.pmf b * (Real.log (V₁.pmf b) - Real.log (M.pmf b)) := by
        have hm := mul_le_mul_of_nonneg_left hlog (le_of_lt hvb)
        have hcancel : V₁.pmf b * (M.pmf b / V₁.pmf b - 1) = M.pmf b - V₁.pmf b := by
          field_simp [ne_of_gt hvb]
        linarith
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hlog2_pos)
  have hKL_lb : V₁.pmf a * log2 (V₁.pmf a / M.pmf a) - 2 / Real.log 2 ≤ klDivergence V₁ M := by
    unfold klDivergence
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [if_neg (not_le.mpr (lt_of_lt_of_le hc_pos hV1a))]
    have hrest : ∑ b ∈ Finset.univ.erase a,
        (if V₁.pmf b ≤ 0 then 0 else V₁.pmf b * log2 (V₁.pmf b / M.pmf b)) ≥
        -2 / Real.log 2 := by
      calc ∑ b ∈ Finset.univ.erase a, (if V₁.pmf b ≤ 0 then 0 else V₁.pmf b * log2 (V₁.pmf b / M.pmf b))
          ≥ ∑ b ∈ Finset.univ.erase a, (V₁.pmf b - M.pmf b) / Real.log 2 :=
            Finset.sum_le_sum fun b _ => hterm_ge b
        _ = ((∑ b ∈ Finset.univ.erase a, V₁.pmf b) - ∑ b ∈ Finset.univ.erase a, M.pmf b) / Real.log 2 := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib]
        _ ≥ -2 / Real.log 2 := by
            have h1 : 0 ≤ ∑ b ∈ Finset.univ.erase a, V₁.pmf b :=
              Finset.sum_nonneg fun b _ => V₁.nonneg b
            have h2 : ∑ b ∈ Finset.univ.erase a, M.pmf b ≤ 1 := by
              calc ∑ b ∈ Finset.univ.erase a, M.pmf b
                  ≤ ∑ b : α, M.pmf b := Finset.sum_le_univ_sum_of_nonneg M.nonneg
                _ = 1 := M.sum_one
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos)
    have hneg : -2 / Real.log 2 = -(2 / Real.log 2) := by ring
    linarith
  have hratio : 1 / M_exp < V₁.pmf a / M.pmf a := by
    have hε_le : ε ≤ c * M_exp / 2 := min_le_right _ _
    calc 1 / M_exp < 2 / M_exp := div_lt_div_of_pos_right (by norm_num) hM_pos
      _ = c / (c * M_exp / 2) := by field_simp [ne_of_gt hc_pos, ne_of_gt hM_pos]
      _ ≤ c / ε := div_le_div_of_nonneg_left (le_of_lt hc_pos) hε_pos hε_le
      _ ≤ V₁.pmf a / M.pmf a := by
          calc c / ε ≤ V₁.pmf a / ε := div_le_div_of_nonneg_right hV1a (le_of_lt hε_pos)
            _ ≤ V₁.pmf a / M.pmf a := div_le_div_of_nonneg_left (le_of_lt (lt_of_lt_of_le hc_pos hV1a)) hMa_pos hMa_le
  have hlog_gt : (|B| + 3 + 2 / Real.log 2) / c < log2 (V₁.pmf a / M.pmf a) := by
    unfold log2
    have hlt := Real.log_lt_log (by positivity) hratio
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg] at hlt
    exact (lt_div_iff₀ hlog2_pos).mpr (by
      have : Real.log 2 * ((|B| + 3 + 2 / Real.log 2) / c) =
          Real.log 2 * (|B| + 3 + 2 / Real.log 2) / c := by ring
      linarith)
  have hprod_gt : |B| + 3 + 2 / Real.log 2 < V₁.pmf a * log2 (V₁.pmf a / M.pmf a) := by
    have hlog_pos : 0 < log2 (V₁.pmf a / M.pmf a) := lt_trans (by positivity) hlog_gt
    calc |B| + 3 + 2 / Real.log 2
        = c * ((|B| + 3 + 2 / Real.log 2) / c) := by field_simp [ne_of_gt hc_pos]
      _ < c * log2 (V₁.pmf a / M.pmf a) := mul_lt_mul_of_pos_left hlog_gt hc_pos
      _ ≤ V₁.pmf a * log2 (V₁.pmf a / M.pmf a) := mul_le_mul_of_nonneg_right hV1a (le_of_lt hlog_pos)
  have hε1 : ε ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  linarith [le_abs_self B]

/-- Quantitative lower semicontinuity of KL divergence on a finite type:
if `V₁^{(m)} → V` and `M^{(m)} → U` with `D(V₁^{(m)} ‖ M^{(m)}) ≤ B` and `V₁^{(m)} ≪ M^{(m)}`,
then `V ≪ U` and `D(V ‖ U) ≤ B`. -/
lemma klDivergence_lsc_finite {α : Type*} [Fintype α]
    (V U : ProbDist α) (B : ℝ)
    (hseq : ∀ ε > 0, ∃ V₁ M : ProbDist α,
      AbsCont V₁ M ∧ klDivergence V₁ M ≤ B + ε ∧
      (∀ a : α, |V₁.pmf a - V.pmf a| ≤ ε) ∧ (∀ a : α, |M.pmf a - U.pmf a| ≤ ε)) :
    AbsCont V U ∧ klDivergence V U ≤ B := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hAbs : AbsCont V U := klDivergence_lsc_absCont V U B hseq
  refine ⟨hAbs, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hcont_pos : ∀ a : α, 0 < V.pmf a →
      ∃ η > 0, ∀ V₁ M : ProbDist α,
        |V₁.pmf a - V.pmf a| ≤ η → |M.pmf a - U.pmf a| ≤ η →
        0 < V₁.pmf a ∧ 0 < M.pmf a ∧
        V.pmf a * log2 (V.pmf a / U.pmf a) ≤
          V₁.pmf a * log2 (V₁.pmf a / M.pmf a) + δ / (2 * ((Fintype.card α : ℝ) + 1)) := by
    intro a hVa
    have hUa : 0 < U.pmf a := lt_of_le_of_ne (U.nonneg a) (fun h => ne_of_gt hVa (hAbs a h.symm))
    let f : ℝ × ℝ → ℝ := fun p => p.1 * log2 (p.1 / p.2)
    have hf_cont : ContinuousAt f (V.pmf a, U.pmf a) := by
      have hdiv : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (V.pmf a, U.pmf a) :=
        continuousAt_fst.div continuousAt_snd (ne_of_gt hUa)
      have hlog : ContinuousAt (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) (V.pmf a, U.pmf a) :=
        ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1 / p.2) (g := Real.log)
          (Real.continuousAt_log (ne_of_gt (div_pos hVa hUa))) hdiv
      exact continuousAt_fst.mul (hlog.div_const (Real.log 2))
    have hδ' : 0 < δ / (2 * ((Fintype.card α : ℝ) + 1)) := by positivity
    rw [Metric.continuousAt_iff] at hf_cont
    obtain ⟨ρ, hρ, hball⟩ := hf_cont _ hδ'
    let η := min (min (V.pmf a / 2) (U.pmf a / 2)) (ρ / 2)
    refine ⟨η, by positivity, fun V₁ M hV1 hM1 => ?_⟩
    have hV1p : 0 < V₁.pmf a := by
      have := (abs_sub_le_iff.mp hV1).2
      have : η ≤ V.pmf a / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    have hM1p : 0 < M.pmf a := by
      have := (abs_sub_le_iff.mp hM1).2
      have : η ≤ U.pmf a / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hdist : dist (V₁.pmf a, M.pmf a) (V.pmf a, U.pmf a) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have hηρ : η ≤ ρ / 2 := min_le_right _ _
      exact max_lt (by linarith) (by linarith)
    have hclose := hball hdist
    rw [Real.dist_eq] at hclose
    exact ⟨hV1p, hM1p, by linarith [(abs_sub_le_iff.mp (le_of_lt hclose)).2]⟩
  let S_pos : Finset α := Finset.univ.filter (fun a => 0 < V.pmf a)
  have hS_ne : S_pos.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∀ a : α, V.pmf a = 0 := fun a => by
      have hnot : a ∉ S_pos := by rw [hempty]; exact Finset.notMem_empty a
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (V.nonneg a)
    have h1 := V.sum_one; simp [h0] at h1
  have hε_exists : ∃ ε > 0,
      ε ≤ δ / 4 ∧
      ((Fintype.card α : ℝ) * (2 * Real.sqrt ε / Real.log 2)) ≤ δ / 4 ∧
      ∀ a ∈ S_pos, ∀ V₁ M : ProbDist α,
        |V₁.pmf a - V.pmf a| ≤ ε → |M.pmf a - U.pmf a| ≤ ε →
        0 < V₁.pmf a ∧ 0 < M.pmf a ∧
        V.pmf a * log2 (V.pmf a / U.pmf a) ≤
          V₁.pmf a * log2 (V₁.pmf a / M.pmf a) + δ / (2 * ((Fintype.card α : ℝ) + 1)) := by
    have hall : ∀ a ∈ S_pos, ∃ η > 0, ∀ V₁ M : ProbDist α,
        |V₁.pmf a - V.pmf a| ≤ η → |M.pmf a - U.pmf a| ≤ η →
        0 < V₁.pmf a ∧ 0 < M.pmf a ∧
        V.pmf a * log2 (V.pmf a / U.pmf a) ≤
          V₁.pmf a * log2 (V₁.pmf a / M.pmf a) + δ / (2 * ((Fintype.card α : ℝ) + 1)) :=
      fun a ha => hcont_pos a (Finset.mem_filter.mp ha).2
    choose ηf hηf_pos hηf_spec using hall
    let c0 := δ * Real.log 2 / (8 * ((Fintype.card α : ℝ) + 1))
    have hc0_pos : 0 < c0 := by positivity
    let ε_base := min (δ / 4) (c0 ^ 2)
    have hε_base_pos : 0 < ε_base := by positivity
    let ε' := (S_pos.attach).inf' (Finset.attach_nonempty_iff.mpr hS_ne) (fun x => min ε_base (ηf x.1 x.2))
    have hε'_pos : 0 < ε' := by
      rw [Finset.lt_inf'_iff]; intro x _; exact lt_min hε_base_pos (hηf_pos x.1 x.2)
    have hε'_base : ε' ≤ ε_base := by
      obtain ⟨a0, ha0⟩ := hS_ne
      exact le_trans (Finset.inf'_le _ (Finset.mem_attach _ ⟨a0, ha0⟩)) (min_le_left _ _)
    refine ⟨ε', hε'_pos, le_trans hε'_base (min_le_left _ _), ?_, ?_⟩
    · have hsq : Real.sqrt ε' ≤ c0 := by
        calc Real.sqrt ε' ≤ Real.sqrt (c0 ^ 2) := Real.sqrt_le_sqrt (le_trans hε'_base (min_le_right _ _))
          _ = c0 := Real.sqrt_sq (le_of_lt hc0_pos)
      have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) + 1 := by positivity
      calc (Fintype.card α : ℝ) * (2 * Real.sqrt ε' / Real.log 2)
          ≤ ((Fintype.card α : ℝ) + 1) * (2 * c0 / Real.log 2) := by gcongr; linarith
        _ = δ / 4 := by
            unfold c0; field_simp [ne_of_gt hlog2_pos, ne_of_gt hcard_pos]; ring
    · intro a ha V₁ M hV1 hM1
      have hle : ε' ≤ ηf a ha :=
        le_trans (Finset.inf'_le _ (Finset.mem_attach _ ⟨a, ha⟩)) (min_le_right _ _)
      exact hηf_spec a ha V₁ M (le_trans hV1 hle) (le_trans hM1 hle)
  obtain ⟨ε, hε_pos, hε_δ, hε_rem, hε_pos_a⟩ := hε_exists
  obtain ⟨V₁, M, hAbs1, hKL1, hV1, hM1⟩ := hseq ε hε_pos
  have hnegPLogP_small : ∀ x : ℝ, 0 ≤ x → -negPLogP x ≥ -(2 * Real.sqrt x / Real.log 2) := by
    intro x hx0
    by_cases hxz : x ≤ 0
    · rw [negPLogP, if_pos hxz]
      have : 0 ≤ 2 * Real.sqrt x / Real.log 2 := by positivity
      linarith
    · have hxp : 0 < x := lt_of_not_ge hxz
      rw [negPLogP, if_neg hxz]; unfold log2
      have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxp
      have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / Real.sqrt x by positivity)
      rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt hxp), ← one_div] at h1
      have h2 : -Real.log x ≤ 2 / Real.sqrt x := by
        have hrew : 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x := by ring
        linarith
      have h3 : -x * Real.log x ≤ 2 * Real.sqrt x := by
        have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hxp)
        have hsq2 : x * (2 / Real.sqrt x) = 2 * Real.sqrt x := by
          field_simp [ne_of_gt hsq]; rw [Real.sq_sqrt (le_of_lt hxp)]
        linarith
      have h4 : (-x * Real.log x) / Real.log 2 ≤ 2 * Real.sqrt x / Real.log 2 :=
        div_le_div_of_nonneg_right h3 (le_of_lt hlog2_pos)
      have hrew : -(-x * (Real.log x / Real.log 2)) = -((-x * Real.log x) / Real.log 2) := by ring
      linarith
  unfold klDivergence at hKL1 ⊢
  have hsum_bound : ∑ a : α, (if V.pmf a ≤ 0 then 0 else V.pmf a * log2 (V.pmf a / U.pmf a)) ≤
      (∑ a : α, if V₁.pmf a ≤ 0 then 0 else V₁.pmf a * log2 (V₁.pmf a / M.pmf a)) +
        ∑ a : α, (if a ∈ S_pos then δ / (2 * ((Fintype.card α : ℝ) + 1)) else 2 * Real.sqrt ε / Real.log 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ S_pos
    · have hVa : 0 < V.pmf a := (Finset.mem_filter.mp ha).2
      obtain ⟨hV1p, _, hle⟩ := hε_pos_a a ha V₁ M (hV1 a) (hM1 a)
      rw [if_pos ha, if_neg (not_le.mpr hVa), if_neg (not_le.mpr hV1p)]
      exact hle
    · have hVa0 : V.pmf a ≤ 0 := by
        simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha; exact ha
      have hVa_eq : V.pmf a = 0 := le_antisymm hVa0 (V.nonneg a)
      rw [if_neg ha, if_pos hVa0]
      by_cases hV1z : V₁.pmf a ≤ 0
      · rw [if_pos hV1z]; positivity
      · rw [if_neg hV1z]
        have hV1p : 0 < V₁.pmf a := lt_of_not_ge hV1z
        have hM1p : 0 < M.pmf a := by
          by_contra h0; have := hAbs1 a (le_antisymm (not_lt.mp h0) (M.nonneg a)); linarith
        have hM1_le1 : M.pmf a ≤ 1 := by
          calc M.pmf a ≤ ∑ b : α, M.pmf b := Finset.single_le_sum (fun b _ => M.nonneg b) (Finset.mem_univ a)
            _ = 1 := M.sum_one
        have hV1_le_eps : V₁.pmf a ≤ ε := by
          have := (abs_sub_le_iff.mp (hV1 a)).1; rw [hVa_eq, sub_zero] at this; exact this
        have hlog_ge : V₁.pmf a * log2 (V₁.pmf a) ≤ V₁.pmf a * log2 (V₁.pmf a / M.pmf a) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hV1p)
          unfold log2
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
          exact Real.log_le_log hV1p (le_div_iff₀ hM1p |>.mpr (by nlinarith))
        have hsmall := hnegPLogP_small (V₁.pmf a) (le_of_lt hV1p)
        rw [negPLogP, if_neg hV1z] at hsmall
        have hsq_mono : Real.sqrt (V₁.pmf a) ≤ Real.sqrt ε := Real.sqrt_le_sqrt hV1_le_eps
        have h2 : 2 * Real.sqrt (V₁.pmf a) / Real.log 2 ≤ 2 * Real.sqrt ε / Real.log 2 := by gcongr
        linarith
  have herr : (∑ a : α, if a ∈ S_pos then δ / (2 * ((Fintype.card α : ℝ) + 1)) else 2 * Real.sqrt ε / Real.log 2) ≤
      δ / 2 + δ / 4 := by
    have hsplit : (∑ a : α, if a ∈ S_pos then δ / (2 * ((Fintype.card α : ℝ) + 1)) else 2 * Real.sqrt ε / Real.log 2) ≤
        (∑ _ : α, δ / (2 * ((Fintype.card α : ℝ) + 1))) + ∑ _ : α, (2 * Real.sqrt ε / Real.log 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs <;> [linarith [show (0 : ℝ) ≤ 2 * Real.sqrt ε / Real.log 2 by positivity];
        linarith [show (0 : ℝ) ≤ δ / (2 * ((Fintype.card α : ℝ) + 1)) by positivity]]
    have h1 : (∑ _ : α, δ / (2 * ((Fintype.card α : ℝ) + 1))) ≤ δ / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) + 1 := by positivity
      calc (Fintype.card α : ℝ) * (δ / (2 * ((Fintype.card α : ℝ) + 1)))
          ≤ ((Fintype.card α : ℝ) + 1) * (δ / (2 * ((Fintype.card α : ℝ) + 1))) := by gcongr; linarith
        _ = δ / 2 := by field_simp [ne_of_gt hcard_pos]
    have h2 : (∑ _ : α, (2 * Real.sqrt ε / Real.log 2)) ≤ δ / 4 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hε_rem
    linarith
  linarith

end InfoTheory.PaperProofs.TrapdoorCapacityCertifiedBracket
