import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FragmentationHelpers

/-!
# Theorem 4: Strictly Sharpened Multibranch Fragmentation Bound

Formalizes Theorem 4 (`thm:sharpened-frag`) of the paper:
for branch survival probabilities `p₁, …, pₘ ∈ [0, 1]` and weights `λ₁, …, λₘ` with
`p = ∑ λᵢ pᵢ ∈ (0, 1)` and `rᵢ = λᵢ pᵢ / p`,
`F(p) ≤ ∑ λᵢ F(pᵢ) + p H(r) - Δ₂(r) p(1-p)/(2-p) - Δ₃(r) p(1-p)²/(2-p)²`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Top-level coupling definitions -/

/-- Joint distribution on `(X, U, D)` under input law `P`, routing law `lam`, and branch
survival probabilities `p_`. -/
noncomputable def jointXUD {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (P : ProbDist (Word n)) :
    ProbDist (Word n × (Fin n → Fin m) × (Fin n → Bool)) where
  pmf t := P.pmf t.1 * wUD lam p_ t.2.1 t.2.2
  nonneg t := mul_nonneg (P.nonneg t.1) (wUD_nonneg lam p_ hp_ t.2.1 t.2.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Word n,
        ∑ p' : (Fin n → Fin m) × (Fin n → Bool), P.pmf x * wUD lam p_ p'.1 p'.2 = P.pmf x := fun x => by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have h2 : ∑ u : Fin n → Fin m, ∑ D : Fin n → Bool, wUD lam p_ u D = 1 := by
        simp_rw [sum_wUD_over_D, (iidDist lam n).sum_one]
      rw [h2, mul_one]
    simp_rw [h1, P.sum_one]

def obsY {m n : ℕ} (t : Word n × (Fin n → Fin m) × (Fin n → Bool)) : DelOut n :=
  applyMaskOut t.1 t.2.2

def obsZ {m n : ℕ} (t : Word n × (Fin n → Fin m) × (Fin n → Bool)) : Fin m → DelOut n :=
  branchTrace t.1 t.2.1 t.2.2

def obsS {m n : ℕ} (t : Word n × (Fin n → Fin m) × (Fin n → Bool)) : DelRoute n m :=
  surviveRoute t.2.1 t.2.2

def obsT {m n : ℕ} (t : Word n × (Fin n → Fin m) × (Fin n → Bool)) :
    Fin n → Fin m → Fin (n + 1) :=
  runRouteCounts (obsY t) (fun j => (obsS t).2 ⟨j.1, by
    have h : (obsS t).1.1 = (obsY t).1.1 := by
      simp [obsS, obsY, surviveRoute, applyMaskOut, length_applyMaskRoute, length_applyMask]
    exact h.symm ▸ j.2⟩)

/-- Embedding `iidDist r k` at fiber `k : Fin (n + 1)` of `DelRoute n m`. -/
noncomputable def embedRoute {m n : ℕ} (r : ProbDist (Fin m)) (k : Fin (n + 1)) :
    ProbDist (DelRoute n m) :=
  (iidDist r k.1).map (fun s => ⟨k, s⟩)

lemma embedRoute_pmf {m n : ℕ} (r : ProbDist (Fin m)) (k : Fin (n + 1)) (s : DelRoute n m) :
    (embedRoute r k).pmf s = if h : s.1 = k then (iidDist r k.1).pmf (h ▸ s.2) else 0 := by
  classical
  simp only [embedRoute, ProbDist.map]
  cases s with
  | mk k' f' =>
    by_cases hk : k' = k
    · subst hk
      rw [dif_pos rfl, Finset.sum_eq_single f']
      · simp
      · intro f _ hf; simp [hf]
      · intro h; exact absurd (Finset.mem_univ f') h
    · rw [dif_neg hk]
      apply Finset.sum_eq_zero; intro f _
      have : (⟨k, f⟩ : DelRoute n m) ≠ ⟨k', f'⟩ := fun h => hk (congr_arg Sigma.fst h).symm
      simp [this]

lemma shannonEntropy_embedRoute {m n : ℕ} (r : ProbDist (Fin m)) (k : Fin (n + 1)) :
    shannonEntropy (embedRoute r k) = (k.1 : ℝ) * shannonEntropy r := by
  have hinj : Function.Injective (fun s : Fin k.1 → Fin m => (⟨k, s⟩ : DelRoute n m)) := by
    intro s₁ s₂ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [embedRoute, shannonEntropy_map_injective _ _ hinj, shannonEntropy_iidDist]

/-- Marginal `(X, Y)` of `jointXUD` is the deletion channel `(deletionDMC (1 - p) n).joint P`. -/
lemma jointXUD_map_XY {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 ≤ ∑ i : Fin m, lam.pmf i * p_ i)
    (hp1 : ∑ i : Fin m, lam.pmf i * p_ i ≤ 1)
    (P : ProbDist (Word n)) :
    let p := ∑ i : Fin m, lam.pmf i * p_ i
    (jointXUD lam p_ hp_ P).map (fun t => (t.1, obsY t)) =
      (deletionDMC p hp0 hp1 n).joint P := by
  classical
  intro p
  apply probDist_ext; intro ⟨x, y⟩
  simp only [ProbDist.map, DMC.joint, deletionDMC, jointXUD, obsY]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ D : Fin n → Bool,
        (∑ u : Fin n → Fin m, if (x, applyMaskOut x D) = (x, y) then P.pmf x * wUD lam p_ u D else 0) =
        if applyMaskOut x D = y then P.pmf x * maskWeight p D else 0 := fun D => by
      by_cases h : applyMaskOut x D = y
      · simp only [Prod.mk.injEq, true_and, h, ↓reduceIte, ← Finset.mul_sum, sum_wUD_over_u]; rfl
      · simp [h]
    have hstep :
        (∑ D : Fin n → Bool, ∑ u : Fin n → Fin m,
          if (x, applyMaskOut x D) = (x, y) then P.pmf x * wUD lam p_ u D else 0) =
        ∑ D : Fin n → Bool, if applyMaskOut x D = y then P.pmf x * maskWeight p D else 0 :=
      Finset.sum_congr rfl fun D _ => hinner D
    trans (∑ D : Fin n → Bool, if applyMaskOut x D = y then P.pmf x * maskWeight p D else 0)
    · exact (Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun _ _ => by dsimp only; by_cases h : (x, applyMaskOut x D) = (x, y) <;> simp [h]).trans hstep
    · rw [deletionProb_eq_sum_maskWeight p]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hiff : applyMaskOut x D = y ↔ applyMask x D = List.ofFn y.2 := applyMaskOut_eq_iff x D y
      by_cases h : applyMaskOut x D = y
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
  · intro x' _ hx'
    apply Finset.sum_eq_zero; intro p' _
    have hne : (x', applyMaskOut x' p'.2) ≠ (x, y) := fun h => hx' (Prod.mk.inj h).1
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ x) h

/-! ### Step A: `I(X; Y) ≤ I(X; Z) + H(S | Z) - H(S | X, Z)` -/

lemma frag_stepA {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 ≤ ∑ i : Fin m, lam.pmf i * p_ i)
    (hp1 : ∑ i : Fin m, lam.pmf i * p_ i ≤ 1)
    (P : ProbDist (Word n)) :
    let p := ∑ i : Fin m, lam.pmf i * p_ i
    let JQ := jointXUD lam p_ hp_ P
    deletionChannelMI (1 - p) n P ≤
      mutualInfo (JQ.map (fun t => (t.1, obsZ t))) +
      condEntropy (JQ.map (fun t => (obsS t, obsZ t))) -
      condEntropy (JQ.map (fun t => (obsS t, (t.1, obsZ t)))) := by
  classical
  intro p JQ
  rw [← deletionDMC_mutualInfo_eq p hp0 hp1 n P]
  change mutualInfo ((deletionDMC p hp0 hp1 n).joint P) ≤ _
  rw [← jointXUD_map_XY lam p_ hp_ hp0 hp1 P]
  have hY_fn : JQ.map (fun t => (t.1, obsY t)) =
      (JQ.map (fun t => (t.1, (obsZ t, obsS t)))).map
        (fun q => (q.1, reconstructY q.2.1 q.2.2)) := by
    apply probDist_ext; intro ⟨x, y⟩
    simp only [ProbDist.map]
    have hstep :
        ∑ t, (if (t.1, obsY t) = (x, y) then JQ.pmf t else 0) =
        ∑ q, if (q.1, reconstructY q.2.1 q.2.2) = (x, y) then
          ∑ t, if (t.1, (obsZ t, obsS t)) = q then JQ.pmf t else 0 else 0 := by
      calc _ = ∑ t, if (t.1, reconstructY (obsZ t) (obsS t)) = (x, y) then JQ.pmf t else 0 := by
              refine Finset.sum_congr rfl fun t _ => by
                have hy : obsY t = reconstructY (obsZ t) (obsS t) := by
                  dsimp only [obsY, obsZ, obsS]; exact (reconstructY_eq t.1 t.2.1 t.2.2).symm
                rw [hy]
        _ = ∑ q, ∑ t, if (q.1, reconstructY q.2.1 q.2.2) = (x, y) ∧ (t.1, (obsZ t, obsS t)) = q
                then JQ.pmf t else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (t.1, (obsZ t, obsS t))]
              · simp
              · intro q _ hq; simp [Ne.symm hq]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by
              refine Finset.sum_congr rfl fun q _ => by
                by_cases hq : (q.1, reconstructY q.2.1 q.2.2) = (x, y) <;> simp [hq]
    convert hstep
  rw [hY_fn]
  have hdpi := mutualInfo_map_right_le (JQ.map (fun t => (t.1, (obsZ t, obsS t))))
    (fun zs => reconstructY zs.1 zs.2)
  have hchain :
      mutualInfo (JQ.map (fun t => (t.1, (obsZ t, obsS t)))) =
      mutualInfo (JQ.map (fun t => (t.1, obsZ t))) +
      condEntropy (JQ.map (fun t => (obsS t, obsZ t))) -
      condEntropy (JQ.map (fun t => (obsS t, (t.1, obsZ t)))) := by
    unfold mutualInfo condEntropy
    have h1 : (JQ.map (fun t => (t.1, (obsZ t, obsS t)))).fst =
        (JQ.map (fun t => (t.1, obsZ t))).fst := by
      apply probDist_ext; intro x
      simp only [ProbDist.fst, ProbDist.map]
      rw [Finset.sum_comm]
      trans (∑ t, if t.1 = x then JQ.pmf t else 0)
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (obsZ t, obsS t)]
        · simp
        · intro zs _ hzs
          have hne : (t.1, (obsZ t, obsS t)) ≠ (x, zs) := fun h => hzs (Prod.mk.inj h).2.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · symm; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (obsZ t)]
        · simp
        · intro z _ hz
          have hne : (t.1, obsZ t) ≠ (x, z) := fun h => hz (Prod.mk.inj h).2.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : shannonEntropy (JQ.map (fun t => (t.1, (obsZ t, obsS t)))).snd =
        shannonEntropy (JQ.map (fun t => (obsS t, obsZ t))) := by
      let sw := Equiv.prodComm (Fin m → DelOut n) (DelRoute n m)
      have hm : (JQ.map (fun t => (t.1, (obsZ t, obsS t)))).snd.map sw =
          JQ.map (fun t => (obsS t, obsZ t)) := by
        apply probDist_ext; intro ⟨s, z⟩
        simp only [ProbDist.map, ProbDist.snd]
        rw [Finset.sum_eq_single (z, s)]
        · simp only [sw, Equiv.prodComm_apply, Prod.swap_prod_mk, ↓reduceIte]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases hzs : obsZ t = z ∧ obsS t = s
          · rw [Finset.sum_eq_single t.1]
            · simp [hzs.1, hzs.2]
            · intro x _ hx
              have hne : (t.1, (obsZ t, obsS t)) ≠ (x, (z, s)) := fun h => hx (Prod.mk.inj h).1.symm
              rw [if_neg hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero]
            · simp only [Prod.mk.injEq]; rw [if_neg (fun h => hzs ⟨h.2, h.1⟩)]
            · intro x _; simp only [Prod.mk.injEq]; rw [if_neg (fun h => hzs ⟨h.2.1, h.2.2⟩)]
        · intro p' _ hp'
          have : sw p' ≠ (s, z) := fun h => hp' (sw.injective (by simpa [sw] using h))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hm, shannonEntropy_map_equiv]
    have h3 : shannonEntropy (JQ.map (fun t => (t.1, (obsZ t, obsS t)))) =
        shannonEntropy (JQ.map (fun t => (obsS t, (t.1, obsZ t)))) := by
      let e : (Word n × (Fin m → DelOut n) × DelRoute n m) ≃
          (DelRoute n m × Word n × (Fin m → DelOut n)) :=
        { toFun := fun ⟨x, z, s⟩ => (s, x, z)
          invFun := fun ⟨s, x, z⟩ => (x, z, s)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have hm : (JQ.map (fun t => (t.1, (obsZ t, obsS t)))).map e =
          JQ.map (fun t => (obsS t, (t.1, obsZ t))) := by
        apply probDist_ext; intro ⟨s, x, z⟩
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single (x, z, s)]
        · simp only [e, Equiv.coe_fn_mk, ↓reduceIte]
          refine Finset.sum_congr rfl fun t _ => by
            by_cases h : t.1 = x ∧ obsZ t = z ∧ obsS t = s
            · simp [Prod.mk.injEq, h]
            · simp only [Prod.mk.injEq]; split_ifs <;> tauto
        · intro q _ hq
          have : e q ≠ (s, x, z) := fun h => hq (e.injective (by simpa [e] using h))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hm, shannonEntropy_map_equiv]
    have h4 : (JQ.map (fun t => (obsS t, obsZ t))).snd =
        (JQ.map (fun t => (t.1, obsZ t))).snd := by
      apply probDist_ext; intro z
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      trans (∑ t, if obsZ t = z then JQ.pmf t else 0)
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single (obsS t)]
        · simp
        · intro s _ hs
          have hne : (obsS t, obsZ t) ≠ (s, z) := fun h => hs (Prod.mk.inj h).1.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · symm; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single t.1]
        · simp
        · intro x _ hx
          have hne : (t.1, obsZ t) ≠ (x, z) := fun h => hx (Prod.mk.inj h).1.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have h5 : (JQ.map (fun t => (obsS t, (t.1, obsZ t)))).snd =
        JQ.map (fun t => (t.1, obsZ t)) := by
      apply probDist_ext; intro ⟨x, z⟩
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hxz : t.1 = x ∧ obsZ t = z
      · rw [Finset.sum_eq_single (obsS t)]
        · simp [hxz.1, hxz.2]
        · intro s _ hs
          have hne : (obsS t, (t.1, obsZ t)) ≠ (s, (x, z)) := fun h => hs (Prod.mk.inj h).1.symm
          rw [if_neg hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp only [Prod.mk.injEq]; rw [if_neg (fun h => hxz ⟨h.1, h.2⟩)]
        · intro s _; simp only [Prod.mk.injEq]; rw [if_neg (fun h => hxz ⟨h.2.1, h.2.2⟩)]
    rw [h1, h2, h3, h4, h5]; ring
  rw [← hchain]
  exact hdpi

/-! ### Step B: `I(X; Z) ≤ n ∑ λᵢ F(pᵢ) + m log₂(n + 1)` -/

/-- Conditional law of `(X, Z)` given routing vector `U = u`. -/
noncomputable def condXZ {m n : ℕ} (p_ : Fin m → ℝ) (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1)
    (P : ProbDist (Word n)) (u : Fin n → Fin m) :
    ProbDist (Word n × (Fin m → DelOut n)) where
  pmf q := P.pmf q.1 *
    ∑ D : Fin n → Bool, if branchTrace q.1 u D = q.2 then
      ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0
  nonneg q := mul_nonneg (P.nonneg q.1) (Finset.sum_nonneg fun D _ => by
    split_ifs
    · exact Finset.prod_nonneg fun t _ => by cases D t <;> simp [(hp_ (u t)).1, sub_nonneg.mpr (hp_ (u t)).2]
    · exact le_rfl)
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : Word n,
        ∑ z : Fin m → DelOut n, P.pmf x *
          (∑ D : Fin n → Bool, if branchTrace x u D = z then
            ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) = P.pmf x := fun x => by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h2 : ∑ D : Fin n → Bool, ∑ z : Fin m → DelOut n,
          (if branchTrace x u D = z then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) = 1 := by
        have h3 : ∀ D : Fin n → Bool,
            (∑ z : Fin m → DelOut n, if branchTrace x u D = z then
              ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) =
            ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) := fun D => by
          rw [Finset.sum_eq_single (branchTrace x u D)]
          · simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [h3]
        rw [← Fintype.prod_sum (fun t (b : Bool) => if b then p_ (u t) else 1 - p_ (u t))]
        simp
      rw [h2, mul_one]
    simp_rw [h1, P.sum_one]

/-- Mutual information is invariant under injective maps on `X` and `Y`. -/
lemma mutualInfo_map_injective {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (Q : ProbDist (α₁ × β₁)) (f : α₁ → α₂) (g : β₁ → β₂)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    mutualInfo (Q.map (fun p => (f p.1, g p.2))) = mutualInfo Q := by
  classical
  unfold mutualInfo
  have hfg : Function.Injective (fun p : α₁ × β₁ => (f p.1, g p.2)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (hf (Prod.mk.inj h).1) (hg (Prod.mk.inj h).2)
  have h1 : (Q.map (fun p => (f p.1, g p.2))).fst = Q.fst.map f := by
    apply probDist_ext; intro a₂
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    have hstep :
        ∑ p : α₁ × β₁, ∑ b₂ : β₂, (if (f p.1, g p.2) = (a₂, b₂) then Q.pmf p else 0) =
        ∑ a₁ : α₁, if f a₁ = a₂ then ∑ b₁ : β₁, Q.pmf (a₁, b₁) else 0 := by
      calc _ = ∑ p : α₁ × β₁, if f p.1 = a₂ then Q.pmf p else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (g p.2)]
            · simp
            · intro b₂ _ hb; simp [Prod.mk.injEq, Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a₁ _ => by by_cases h : f a₁ = a₂ <;> simp [h]
    convert hstep
  have h2 : (Q.map (fun p => (f p.1, g p.2))).snd = Q.snd.map g := by
    apply probDist_ext; intro b₂
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    have hstep :
        ∑ p : α₁ × β₁, ∑ a₂ : α₂, (if (f p.1, g p.2) = (a₂, b₂) then Q.pmf p else 0) =
        ∑ b₁ : β₁, if g b₁ = b₂ then ∑ a₁ : α₁, Q.pmf (a₁, b₁) else 0 := by
      calc _ = ∑ p : α₁ × β₁, if g p.2 = b₂ then Q.pmf p else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_eq_single (f p.1)]
            · simp
            · intro a₂ _ ha; simp [Prod.mk.injEq, Ne.symm ha]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = _ := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => by by_cases h : g b₁ = b₂ <;> simp [h]
    convert hstep
  rw [h1, h2, shannonEntropy_map_injective _ _ hfg,
    shannonEntropy_map_injective _ _ hf, shannonEntropy_map_injective _ _ hg]

lemma condXZ_mutualInfo_le {m n : ℕ} (p_ : Fin m → ℝ) (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1)
    (P : ProbDist (Word n)) (u : Fin n → Fin m) :
    mutualInfo (condXZ p_ hp_ P u) ≤
      ∑ i : Fin m, J ((Finset.univ.filter (fun t : Fin n => u t = i)).card) (p_ i) := by
  classical
  let N : Fin m → ℕ := fun i => (Finset.univ.filter (fun t : Fin n => u t = i)).card
  let posList : ∀ i : Fin m, List (Fin n) := fun i => (List.finRange n).filter (fun t => decide (u t = i))
  have hposList_len : ∀ i : Fin m, (posList i).length = N i := fun i => by
    have hnd : (posList i).Nodup := (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext t; simp [posList]
  let splitW : Word n → (∀ i : Fin m, Word (N i)) := fun x i j =>
    x ((posList i)[j.1]'(by rw [hposList_len]; exact j.2))
  have hsplitW_inj : Function.Injective splitW := by
    intro x₁ x₂ h
    funext t
    have ht_mem : t ∈ posList (u t) := by simp [posList]
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ht_mem
    have hk' : k < N (u t) := by rw [← hposList_len]; exact hk
    have := congr_fun (congr_fun h (u t)) ⟨k, hk'⟩
    simpa [splitW, hget] using this
  have hN_le : ∀ i : Fin m, N i ≤ n := fun i => (Finset.card_le_univ _).trans (by simp)
  let embOut : (∀ i : Fin m, DelOut (N i)) → (Fin m → DelOut n) := fun z i =>
    ⟨⟨(z i).1.1, by have := (z i).1.2; have := hN_le i; omega⟩, (z i).2⟩
  have hembOut_inj : Function.Injective embOut := by
    intro z₁ z₂ h
    funext i
    have hi := congr_fun h i
    have hk : (z₁ i).1 = (z₂ i).1 := Fin.ext (congr_arg (fun o : DelOut n => o.1.1) hi)
    have hf : List.ofFn (z₁ i).2 = List.ofFn (z₂ i).2 := congr_arg (fun o : DelOut n => List.ofFn o.2) hi
    cases h1 : z₁ i with
    | mk k1 f1 =>
      cases h2 : z₂ i with
      | mk k2 f2 =>
        rw [h1, h2] at hk hf
        dsimp only at hk hf
        subst hk
        congr 1
        exact List.ofFn_injective hf
  let Wpi := piDMC (fun i : Fin m => deletionDMC (p_ i) (hp_ i).1 (hp_ i).2 (N i))
  have hdist_eq :
      (condXZ p_ hp_ P u).map (fun p' => (splitW p'.1, p'.2)) =
      (Wpi.joint (P.map splitW)).map (fun q => (q.1, embOut q.2)) := by
    apply probDist_ext; intro ⟨xw, z⟩
    simp only [ProbDist.map, DMC.joint, Wpi, piDMC, condXZ, deletionDMC]
    by_cases hex : ∃ x : Word n, splitW x = xw
    · obtain ⟨x, rfl⟩ := hex
      have hL :
          (∑ p' : Word n × (Fin m → DelOut n),
            if (splitW p'.1, p'.2) = (splitW x, z) then
              P.pmf p'.1 * ∑ D : Fin n → Bool,
                if branchTrace p'.1 u D = p'.2 then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0
            else 0) =
          P.pmf x * ∑ D : Fin n → Bool,
            if branchTrace x u D = z then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0 := by
        rw [Finset.sum_eq_single (x, z)]
        · simp
        · intro ⟨x', z'⟩ _ hne
          have : (splitW x', z') ≠ (splitW x, z) := fun h => hne (Prod.ext (hsplitW_inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hPsplit : (P.map splitW).pmf (splitW x) = P.pmf x := by
        simp only [ProbDist.map]
        rw [Finset.sum_eq_single x]
        · simp
        · intro x' _ hx'; simp [hsplitW_inj.ne hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      by_cases hze : ∃ yw : ∀ i : Fin m, DelOut (N i), embOut yw = z
      · obtain ⟨yw, rfl⟩ := hze
        have hR :
            (∑ q : (∀ i : Fin m, Word (N i)) × (∀ i : Fin m, DelOut (N i)),
              if (q.1, embOut q.2) = (splitW x, embOut yw) then
                (P.map splitW).pmf q.1 * ∏ i : Fin m, deletionProb (1 - p_ i) (List.ofFn (q.1 i)) (List.ofFn (q.2 i).2)
              else 0) =
            P.pmf x * ∏ i : Fin m, deletionProb (1 - p_ i) (List.ofFn (splitW x i)) (List.ofFn (yw i).2) := by
          rw [Finset.sum_eq_single (splitW x, yw)]
          · simp [hPsplit]
          · intro ⟨x', y'⟩ _ hne
            have : (x', embOut y') ≠ (splitW x, embOut yw) := fun h =>
              hne (Prod.ext (Prod.mk.inj h).1 (hembOut_inj (Prod.mk.inj h).2))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmid :
            ∑ D : Fin n → Bool,
              (if branchTrace x u D = embOut yw then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) =
            ∏ i : Fin m, deletionProb (1 - p_ i) (List.ofFn (splitW x i)) (List.ofFn (yw i).2) := by
          let eD : (Fin n → Bool) ≃ (∀ i : Fin m, Fin (N i) → Bool) :=
            { toFun := fun D i j => D ((posList i)[j.1]'(by rw [hposList_len]; exact j.2))
              invFun := fun Ds t =>
                let ht := List.mem_iff_getElem.mp (show t ∈ posList (u t) by simp [posList])
                Ds (u t) ⟨Classical.choose ht, by rw [← hposList_len]; exact (Classical.choose_spec ht).1⟩
              left_inv := fun D => by
                funext t
                set ht := List.mem_iff_getElem.mp (show t ∈ posList (u t) by simp [posList])
                exact congr_arg D (Classical.choose_spec ht).2
              right_inv := fun Ds => by
                funext i j
                set t := (posList i)[j.1]'(by rw [hposList_len]; exact j.2)
                have hut : u t = i := by
                  have hm : t ∈ posList i := List.getElem_mem _
                  simp [posList] at hm; exact hm
                have hnd : (posList i).Nodup := (List.nodup_finRange n).filter _
                have hget_eq : ∀ (i₁ i₂ : Fin m) (h : i₁ = i₂) (k : ℕ)
                    (hk₁ : k < (posList i₁).length) (hk₂ : k < (posList i₂).length),
                    (posList i₁)[k]'hk₁ = (posList i₂)[k]'hk₂ := by
                  rintro i₁ _ rfl k hk₁ hk₂; rfl
                have hDs_eq : ∀ (i₁ i₂ : Fin m) (h : i₁ = i₂) (j₁ : Fin (N i₁)) (j₂ : Fin (N i₂)),
                    j₁.1 = j₂.1 → Ds i₁ j₁ = Ds i₂ j₂ := by
                  rintro i₁ _ rfl j₁ j₂ hj; congr 1; exact Fin.ext hj
                dsimp only
                set hmem_t : ∃ k, ∃ (hk : k < (posList (u t)).length), (posList (u t))[k]'hk = t :=
                  List.mem_iff_getElem.mp (show t ∈ posList (u t) by simp [posList])
                have hspec := Classical.choose_spec hmem_t
                have hspec' : (posList i)[Classical.choose hmem_t]'(by rw [← hut]; exact hspec.1) = t := by
                  rw [← hget_eq (u t) i hut _ hspec.1 _]; exact hspec.2
                have hidx : Classical.choose hmem_t = j.1 := (List.Nodup.getElem_inj_iff hnd).mp hspec'
                exact hDs_eq (u t) i hut ⟨Classical.choose hmem_t, by rw [← hposList_len]; exact hspec.1⟩ j hidx }
          have hdel_eq : ∀ i : Fin m,
              deletionProb (1 - p_ i) (List.ofFn (splitW x i)) (List.ofFn (yw i).2) =
              ∑ Di : Fin (N i) → Bool,
                if applyMask (splitW x i) Di = List.ofFn (yw i).2 then maskWeight (p_ i) Di else 0 := fun i =>
            deletionProb_eq_sum_maskWeight (p_ i) (splitW x i) (List.ofFn (yw i).2)
          simp_rw [hdel_eq]
          rw [Fintype.prod_sum, ← Equiv.sum_comp eD.symm]
          refine Finset.sum_congr rfl fun Ds _ => ?_
          set D := eD.symm Ds
          have heD : eD D = Ds := eD.apply_symm_apply Ds
          have hmask_eq : ∀ i : Fin m,
              applyMask x (fun t => D t && decide (u t = i)) = applyMask (splitW x i) (Ds i) := fun i => by
            unfold applyMask
            have h1 : (List.finRange n).filter (fun t => D t && decide (u t = i)) =
                (posList i).filter (fun t => D t) := by
              simp only [posList, List.filter_filter]
            rw [h1]
            have h2 : posList i = (List.finRange (N i)).map (fun j => (posList i)[j.1]'(by rw [hposList_len]; exact j.2)) := by
              apply List.ext_getElem
              · simp [hposList_len]
              · intro k hk1 hk2; simp
            conv_lhs => rw [h2, List.filter_map, List.map_map]
            congr 1
            refine List.filter_congr fun j _ => ?_
            have hj : D ((posList i)[j.1]'(by rw [hposList_len]; exact j.2)) = Ds i j := by
              simpa [eD] using congr_fun (congr_fun heD i) j
            exact hj
          have hiff : branchTrace x u D = embOut yw ↔ ∀ i : Fin m, applyMask (splitW x i) (Ds i) = List.ofFn (yw i).2 := by
            constructor
            · intro h i
              rw [← hmask_eq i]
              have hi := congr_arg (fun f : Fin m → DelOut n => List.ofFn (f i).2) h
              simpa [branchTrace, ofFn_applyMaskOut, embOut] using hi
            · intro h
              funext i
              have hi := h i
              rw [← hmask_eq i] at hi
              cases h1 : branchTrace x u D i with
              | mk k1 f1 =>
                have hof : List.ofFn f1 = List.ofFn (embOut yw i).2 := by
                  have h1' : List.ofFn f1 = applyMask x (fun t => D t && decide (u t = i)) := by
                    have := congr_arg (fun o : DelOut n => List.ofFn o.2) h1.symm
                    simpa [branchTrace, ofFn_applyMaskOut] using this
                  exact h1'.trans hi
                have hk : k1 = (embOut yw i).1 := by
                  apply Fin.ext; have := congr_arg List.length hof; simpa [embOut] using this
                cases h2 : embOut yw i with
                | mk k2 f2 =>
                  rw [h2] at hk hof
                  subst hk; congr 1; funext j
                  have := congr_arg (fun l : List Bool => l[j.1]?) hof
                  simpa [List.getElem?_ofFn] using this
          have hprod_w : (∏ t : Fin n, if D t then p_ (u t) else 1 - p_ (u t)) =
              ∏ i : Fin m, maskWeight (p_ i) (Ds i) := by
            rw [← Finset.prod_fiberwise_of_maps_to (g := u) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
            refine Finset.prod_congr rfl fun i _ => ?_
            unfold maskWeight
            refine Finset.prod_bij (fun (t : Fin n) ht =>
              let htm : t ∈ posList i := by simp [posList, (Finset.mem_filter.mp ht).2]
              ⟨Classical.choose (List.mem_iff_getElem.mp htm),
                by rw [← hposList_len]; exact (Classical.choose_spec (List.mem_iff_getElem.mp htm)).1⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t₁ ht₁ t₂ ht₂ h
              have h1 := (Classical.choose_spec (List.mem_iff_getElem.mp (show t₁ ∈ posList i by
                simp [posList, (Finset.mem_filter.mp ht₁).2]))).2
              have h2 := (Classical.choose_spec (List.mem_iff_getElem.mp (show t₂ ∈ posList i by
                simp [posList, (Finset.mem_filter.mp ht₂).2]))).2
              have hval := congr_arg Fin.val h
              rw [← h1, ← h2]; congr 1
            · intro j _
              set t := (posList i)[j.1]'(by rw [hposList_len]; exact j.2)
              have ht_mem : t ∈ posList i := List.getElem_mem _
              have hut : u t = i := by simp [posList] at ht_mem; exact ht_mem
              refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hut⟩, ?_⟩
              apply Fin.ext
              have hnd : (posList i).Nodup := (List.nodup_finRange n).filter _
              exact (List.Nodup.getElem_inj_iff hnd).mp
                (Classical.choose_spec (List.mem_iff_getElem.mp ht_mem)).2
            · intro t ht
              have hut : u t = i := (Finset.mem_filter.mp ht).2
              have htm : t ∈ posList i := by simp [posList, hut]
              have hspec := Classical.choose_spec (List.mem_iff_getElem.mp htm)
              have hD_eq : Ds i ⟨Classical.choose (List.mem_iff_getElem.mp htm),
                  by rw [← hposList_len]; exact hspec.1⟩ = D t := by
                have := congr_fun (congr_fun heD i) ⟨Classical.choose (List.mem_iff_getElem.mp htm),
                  by rw [← hposList_len]; exact hspec.1⟩
                simpa [eD, hspec.2] using this.symm
              simp only [hD_eq, hut]
          by_cases hcond : ∀ i : Fin m, applyMask (splitW x i) (Ds i) = List.ofFn (yw i).2
          · rw [if_pos (hiff.mpr hcond)]
            have hprod_if : ∏ i : Fin m, (if applyMask (splitW x i) (Ds i) = List.ofFn (yw i).2 then maskWeight (p_ i) (Ds i) else 0) =
                ∏ i : Fin m, maskWeight (p_ i) (Ds i) :=
              Finset.prod_congr rfl fun i _ => if_pos (hcond i)
            rw [hprod_if, hprod_w]
          · rw [if_neg (fun h => hcond (hiff.mp h))]
            push_neg at hcond
            obtain ⟨i₀, hi₀⟩ := hcond
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
        have hL_eq : (∑ p' : Word n × (Fin m → DelOut n),
            if (splitW p'.1, p'.2) = (splitW x, embOut yw) then
              P.pmf p'.1 * ∑ D : Fin n → Bool,
                if branchTrace p'.1 u D = p'.2 then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0
            else 0) =
          P.pmf x * ∏ i : Fin m, deletionProb (1 - p_ i) (List.ofFn (splitW x i)) (List.ofFn (yw i).2) := by
          rw [hL, hmid]
        convert hL_eq.trans hR.symm
        simp only [ProbDist.map]
      · push_neg at hze
        have hR0 : (∑ q : (∀ i : Fin m, Word (N i)) × (∀ i : Fin m, DelOut (N i)),
            if (q.1, embOut q.2) = (splitW x, z) then
              (P.map splitW).pmf q.1 * ∏ i : Fin m, deletionProb (1 - p_ i) (List.ofFn (q.1 i)) (List.ofFn (q.2 i).2)
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro q _
          have : (q.1, embOut q.2) ≠ (splitW x, z) := fun h => hze q.2 (Prod.mk.inj h).2
          simp [this]
        have hL0 : ∑ D : Fin n → Bool,
            (if branchTrace x u D = z then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro D _
          have hne : branchTrace x u D ≠ z := by
            intro h
            have hlen_le : ∀ i : Fin m, (z i).1.1 ≤ N i := fun i => by
              rw [← h]; simp only [branchTrace, applyMaskOut, length_applyMask, N]
              exact Finset.card_le_card (fun t ht => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                  decide_eq_true_eq] at ht ⊢; exact ht.2)
            apply hze (fun i => ⟨⟨(z i).1.1, Nat.lt_succ_of_le (hlen_le i)⟩, (z i).2⟩)
            funext i; exact Sigma.ext (Fin.ext rfl) HEq.rfl
          simp [hne]
        have hL' : (∑ p' : Word n × (Fin m → DelOut n),
            if (splitW p'.1, p'.2) = (splitW x, z) then
              P.pmf p'.1 * ∑ D : Fin n → Bool,
                if branchTrace p'.1 u D = p'.2 then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0
            else 0) = 0 := by
          rw [hL, hL0, mul_zero]
        convert hL'.trans hR0.symm
        simp only [ProbDist.map]
    · push_neg at hex
      have hL0 : (∑ p' : Word n × (Fin m → DelOut n),
          if (splitW p'.1, p'.2) = (xw, z) then
            P.pmf p'.1 * ∑ D : Fin n → Bool,
              if branchTrace p'.1 u D = p'.2 then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro p' _
        have : (splitW p'.1, p'.2) ≠ (xw, z) := fun h => hex p'.1 (Prod.mk.inj h).1
        simp [this]
      have hP0 : (P.map splitW).pmf xw = 0 := by
        simp only [ProbDist.map]
        apply Finset.sum_eq_zero; intro x _; simp [hex x]
      have hR0 : (∑ q : (∀ i : Fin m, Word (N i)) × (∀ i : Fin m, DelOut (N i)),
          if (q.1, embOut q.2) = (xw, z) then
            (P.map splitW).pmf q.1 * ∏ i : Fin m, deletionProb (1 - p_ i) (List.ofFn (q.1 i)) (List.ofFn (q.2 i).2)
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro q _
        by_cases hq : (q.1, embOut q.2) = (xw, z)
        · have hq1 : q.1 = xw := (Prod.mk.inj hq).1
          simp [hq, hq1, hP0]
        · simp [hq]
      convert hL0.trans hR0.symm
      simp only [ProbDist.map]
  have hMI_eq : mutualInfo (condXZ p_ hp_ P u) = mutualInfo (Wpi.joint (P.map splitW)) := by
    rw [← mutualInfo_map_injective (condXZ p_ hp_ P u) splitW id hsplitW_inj Function.injective_id]
    rw [← mutualInfo_map_injective (Wpi.joint (P.map splitW)) id embOut Function.injective_id hembOut_inj]
    exact congr_arg mutualInfo hdist_eq
  rw [hMI_eq]
  refine (piDMC_mutualInfo_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hmi := deletionDMC_mutualInfo_eq (p_ i) (hp_ i).1 (hp_ i).2 (N i)
    ((P.map splitW).map (fun x => x i))
  change (deletionDMC (p_ i) (hp_ i).1 (hp_ i).2 (N i)).mutualInfo ((P.map splitW).map (fun x => x i)) ≤ _
  rw [hmi]
  exact deletionChannelMI_le_J (hp_ i).1 (hp_ i).2 (N i) _

lemma frag_stepB {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (P : ProbDist (Word n)) :
    let JQ := jointXUD lam p_ hp_ P
    mutualInfo (JQ.map (fun t => (t.1, obsZ t))) ≤
      (n : ℝ) * (∑ i : Fin m, lam.pmf i * F (p_ i)) + (m : ℝ) * log2 (n + 1 : ℝ) := by
  classical
  intro JQ
  have hXZ_le : mutualInfo (JQ.map (fun t => (t.1, obsZ t))) ≤
      mutualInfo (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))) := by
    have hm : JQ.map (fun t => (t.1, obsZ t)) =
        (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).map (fun q => (q.1, q.2.1)) := by
      apply probDist_ext; intro ⟨x, z⟩
      simp only [ProbDist.map]
      have hstep :
          ∑ t, (if (t.1, obsZ t) = (x, z) then JQ.pmf t else 0) =
          ∑ q, if (q.1, q.2.1) = (x, z) then ∑ t, if (t.1, (obsZ t, t.2.1)) = q then JQ.pmf t else 0 else 0 := by
        calc _ = ∑ q, ∑ t, if (q.1, q.2.1) = (x, z) ∧ (t.1, (obsZ t, t.2.1)) = q
                  then JQ.pmf t else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_eq_single (t.1, (obsZ t, t.2.1))]
                · simp
                · intro q _ hq; simp [Ne.symm hq]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = _ := by
                refine Finset.sum_congr rfl fun q _ => by by_cases h : (q.1, q.2.1) = (x, z) <;> simp [h]
      convert hstep
    rw [hm]
    exact mutualInfo_map_right_le _ Prod.fst
  have hZ_U_pmf : ∀ (x : Word n) (z : Fin m → DelOut n) (u : Fin n → Fin m),
      (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).pmf (x, (z, u)) =
      (iidDist lam n).pmf u * (condXZ p_ hp_ P u).pmf (x, z) := fun x z u => by
    simp only [ProbDist.map, JQ, jointXUD, condXZ, iidDist, wUD, obsZ]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp only [Prod.mk.injEq, true_and, and_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.prod_mul_distrib]
        split_ifs <;> ring
      · intro u' _ hu'; apply Finset.sum_eq_zero; intro D _
        have hne : (x, (branchTrace x u' D, u')) ≠ (x, (z, u)) := fun h => hu' (Prod.mk.inj (Prod.mk.inj h).2).2
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ u) h
    · intro x' _ hx'; apply Finset.sum_eq_zero; intro p' _
      have hne : (x', (branchTrace x' p'.1 p'.2, p'.1)) ≠ (x, (z, u)) := fun h => hx' (Prod.mk.inj h).1
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hcond_fst : ∀ u, (condXZ p_ hp_ P u).fst = P := fun u => by
    apply probDist_ext; intro x
    simp only [ProbDist.fst, condXZ, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∑ D : Fin n → Bool, ∑ z : Fin m → DelOut n,
        (if branchTrace x u D = z then ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) = 1 := by
      have h3 : ∀ D, (∑ z, if branchTrace x u D = z then
          ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) else 0) =
          ∏ t : Fin n, (if D t then p_ (u t) else 1 - p_ (u t)) := fun D => by
        rw [Finset.sum_eq_single (branchTrace x u D)]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h3]
      rw [← Fintype.prod_sum (fun t (b : Bool) => if b then p_ (u t) else 1 - p_ (u t))]
      simp
    rw [h2, mul_one]
  have hfst_X : (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).fst = P := by
    apply probDist_ext; intro x
    simp only [ProbDist.fst, Fintype.sum_prod_type, hZ_U_pmf]
    rw [Finset.sum_comm]
    have h1 : ∀ u, ∑ z, (iidDist lam n).pmf u * (condXZ p_ hp_ P u).pmf (x, z) =
        (iidDist lam n).pmf u * P.pmf x := fun u => by
      rw [← Finset.mul_sum]
      congr 1
      exact congr_arg (fun d => d.pmf x) (hcond_fst u)
    simp_rw [h1, ← Finset.sum_mul, (iidDist lam n).sum_one, one_mul]
  have hsnd_pmf : ∀ z u, (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).snd.pmf (z, u) =
      (iidDist lam n).pmf u * (condXZ p_ hp_ P u).snd.pmf z := fun z u => by
    simp only [ProbDist.snd, hZ_U_pmf, ← Finset.mul_sum]
  have hI_XZU :
      mutualInfo (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))) =
      ∑ u : Fin n → Fin m, (iidDist lam n).pmf u * mutualInfo (condXZ p_ hp_ P u) := by
    unfold mutualInfo
    rw [hfst_X]
    simp_rw [hcond_fst]
    have hH_ZU : shannonEntropy (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).snd =
        shannonEntropy (iidDist lam n) +
        ∑ u : Fin n → Fin m, (iidDist lam n).pmf u * shannonEntropy (condXZ p_ hp_ P u).snd := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∀ u, ∑ z, negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).snd.pmf (z, u)) =
          negPLogP ((iidDist lam n).pmf u) + (iidDist lam n).pmf u * ∑ z, negPLogP ((condXZ p_ hp_ P u).snd.pmf z) := fun u => by
        have ht : ∀ z, negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).snd.pmf (z, u)) =
            (condXZ p_ hp_ P u).snd.pmf z * negPLogP ((iidDist lam n).pmf u) +
            (iidDist lam n).pmf u * negPLogP ((condXZ p_ hp_ P u).snd.pmf z) := fun z => by
          rw [hsnd_pmf z u, negPLogP_mul_eq ((iidDist lam n).nonneg u) ((condXZ p_ hp_ P u).snd.nonneg z)]
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, (condXZ p_ hp_ P u).snd.sum_one, one_mul,
          ← Finset.mul_sum]
      simp_rw [h1, Finset.sum_add_distrib]
    have hH_XZU : shannonEntropy (JQ.map (fun t => (t.1, (obsZ t, t.2.1)))) =
        shannonEntropy (iidDist lam n) +
        ∑ u : Fin n → Fin m, (iidDist lam n).pmf u * shannonEntropy (condXZ p_ hp_ P u) := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hswap :
          (∑ x : Word n, ∑ z : Fin m → DelOut n, ∑ u : Fin n → Fin m,
            negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).pmf (x, (z, u)))) =
          ∑ u : Fin n → Fin m, ∑ x : Word n, ∑ z : Fin m → DelOut n,
            negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).pmf (x, (z, u))) := by
        calc _ = ∑ x : Word n, ∑ u : Fin n → Fin m, ∑ z : Fin m → DelOut n,
                negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).pmf (x, (z, u))) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap]
      have h1 : ∀ u, ∑ x, ∑ z, negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).pmf (x, (z, u))) =
          negPLogP ((iidDist lam n).pmf u) + (iidDist lam n).pmf u * ∑ p' : Word n × (Fin m → DelOut n), negPLogP ((condXZ p_ hp_ P u).pmf p') := fun u => by
        rw [Fintype.sum_prod_type]
        have ht : ∀ x z, negPLogP ((JQ.map (fun t => (t.1, (obsZ t, t.2.1)))).pmf (x, (z, u))) =
            (condXZ p_ hp_ P u).pmf (x, z) * negPLogP ((iidDist lam n).pmf u) +
            (iidDist lam n).pmf u * negPLogP ((condXZ p_ hp_ P u).pmf (x, z)) := fun x z => by
          rw [hZ_U_pmf x z u, negPLogP_mul_eq ((iidDist lam n).nonneg u) ((condXZ p_ hp_ P u).nonneg (x, z))]
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have hsum : ∑ x, ∑ z, (condXZ p_ hp_ P u).pmf (x, z) = 1 := by
          rw [← Fintype.sum_prod_type]; exact (condXZ p_ hp_ P u).sum_one
        rw [hsum, one_mul]
      simp_rw [h1, Finset.sum_add_distrib, Fintype.sum_prod_type]
    rw [hH_ZU, hH_XZU]
    have hP_sum : shannonEntropy P = ∑ u : Fin n → Fin m, (iidDist lam n).pmf u * shannonEntropy P := by
      rw [← Finset.sum_mul, (iidDist lam n).sum_one, one_mul]
    conv_lhs => rw [hP_sum]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  refine hXZ_le.trans ?_
  rw [hI_XZU]
  have hsum_le :
      ∑ u : Fin n → Fin m, (iidDist lam n).pmf u * mutualInfo (condXZ p_ hp_ P u) ≤
      ∑ u : Fin n → Fin m, (iidDist lam n).pmf u *
        ∑ i : Fin m, (((Finset.univ.filter (fun t : Fin n => u t = i)).card : ℝ) * F (p_ i) +
          log2 (n + 1 : ℝ)) := by
    refine Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left ((condXZ_mutualInfo_le p_ hp_ P u).trans ?_) ((iidDist lam n).nonneg u)
    refine Finset.sum_le_sum fun i _ => ?_
    have hJ := J_le_mul_F_add_log2 (hp_ i).1 (hp_ i).2
      (Finset.univ.filter (fun t : Fin n => u t = i)).card
    have hcard_le : (Finset.univ.filter (fun t : Fin n => u t = i)).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    have hlog_le : log2 ((Finset.univ.filter (fun t : Fin n => u t = i)).card + 1 : ℝ) ≤ log2 (n + 1 : ℝ) := by
      unfold log2
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hcard_le 1))
        (Real.log_pos one_lt_two).le
    linarith
  refine hsum_le.trans_eq ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin m,
      ∑ u : Fin n → Fin m, (iidDist lam n).pmf u *
        (((Finset.univ.filter (fun t : Fin n => u t = i)).card : ℝ) * F (p_ i) + log2 (n + 1 : ℝ)) =
      (n : ℝ) * lam.pmf i * F (p_ i) + log2 (n + 1 : ℝ) := fun i => by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (iidDist lam n).sum_one, one_mul]
    congr 1
    have hEN : ∑ u : Fin n → Fin m, (iidDist lam n).pmf u *
        ((Finset.univ.filter (fun t : Fin n => u t = i)).card : ℝ) = (n : ℝ) * lam.pmf i := by
      have hcard_sum : ∀ u : Fin n → Fin m,
          ((Finset.univ.filter (fun t : Fin n => u t = i)).card : ℝ) =
          ∑ t : Fin n, if u t = i then (1 : ℝ) else 0 := fun u => by
        rw [← Finset.sum_filter]; simp
      simp_rw [hcard_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ t : Fin n,
          ∑ u : Fin n → Fin m, (iidDist lam n).pmf u * (if u t = i then (1 : ℝ) else 0) = lam.pmf i := fun t => by
        have h1 : ∀ u : Fin n → Fin m,
            (iidDist lam n).pmf u * (if u t = i then (1 : ℝ) else 0) =
            ∏ t' : Fin n, if t' = t then (if u t' = i then lam.pmf (u t') else 0) else lam.pmf (u t') := fun u => by
          unfold iidDist
          by_cases hut : u t = i
          · simp only [hut, ↓reduceIte, mul_one]
            refine Finset.prod_congr rfl fun t' _ => ?_
            by_cases htt : t' = t
            · subst htt; simp [hut]
            · simp [htt]
          · simp only [hut, ↓reduceIte, mul_zero]
            symm; refine Finset.prod_eq_zero (Finset.mem_univ t) ?_; simp [hut]
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun t' (j : Fin m) => if t' = t then (if j = i then lam.pmf j else 0) else lam.pmf j)]
        rw [Finset.prod_eq_single t]
        · simp
        · intro t' _ ht'; simp [ht', lam.sum_one]
        · intro h; exact absurd (Finset.mem_univ t) h
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ u, (iidDist lam n).pmf u * (((Finset.univ.filter (fun t => u t = i)).card : ℝ) * F (p_ i))
        = (∑ u, (iidDist lam n).pmf u * ((Finset.univ.filter (fun t => u t = i)).card : ℝ)) * F (p_ i) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
      _ = (n : ℝ) * lam.pmf i * F (p_ i) := by rw [hEN]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : ∑ i : Fin m, (n : ℝ) * lam.pmf i * F (p_ i) = (n : ℝ) * ∑ i : Fin m, lam.pmf i * F (p_ i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL]
  try rw [Finset.mul_sum]

/-! ### Conditional law of `S` given `(X, Y)` and Steps C & D -/

lemma jointXUD_S_XY_pmf {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (r : ProbDist (Fin m)) (p : ℝ)
    (hp_def : p = ∑ i : Fin m, lam.pmf i * p_ i)
    (hr_def : ∀ i : Fin m, lam.pmf i * p_ i = p * r.pmf i)
    (P : ProbDist (Word n)) (s : DelRoute n m) (xy : Word n × DelOut n) :
    let JQ := jointXUD lam p_ hp_ P
    (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy) =
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (embedRoute r xy.2.1).pmf s := by
  classical
  intro JQ
  rcases xy with ⟨x, y⟩
  have hL : ∀ s : DelRoute n m, (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, (x, y)) =
      (if h : s.1 = y.1 then (iidDist r y.1.1).pmf (h ▸ s.2) else 0) *
      (P.pmf x * ∑ D : Fin n → Bool, if applyMaskOut x D = y then maskWeight p D else 0) := fun s => by
    simp only [ProbDist.map, JQ, jointXUD, obsS, obsY]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∀ D : Fin n → Bool,
          (∑ u : Fin n → Fin m, if (surviveRoute u D, (x, applyMaskOut x D)) = (s, (x, y)) then
            P.pmf x * wUD lam p_ u D else 0) =
          if applyMaskOut x D = y then
            P.pmf x * (∑ u : Fin n → Fin m, if surviveRoute u D = s then wUD lam p_ u D else 0)
          else 0 := fun D => by
        by_cases hD : applyMaskOut x D = y
        · simp only [hD, Prod.mk.injEq, and_true, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
        · rw [if_neg hD]
          apply Finset.sum_eq_zero; intro u _
          have hne : (surviveRoute u D, (x, applyMaskOut x D)) ≠ (s, (x, y)) :=
            fun h => hD (Prod.mk.inj (Prod.mk.inj h).2).2
          rw [if_neg hne]
      have hstep :
          (∑ D : Fin n → Bool, ∑ u : Fin n → Fin m,
            if (surviveRoute u D, (x, applyMaskOut x D)) = (s, (x, y)) then P.pmf x * wUD lam p_ u D else 0) =
          ∑ D : Fin n → Bool, if applyMaskOut x D = y then
            P.pmf x * (∑ u : Fin n → Fin m, if surviveRoute u D = s then wUD lam p_ u D else 0) else 0 :=
        Finset.sum_congr rfl fun D _ => h1 D
      trans (∑ D : Fin n → Bool, if applyMaskOut x D = y then
            P.pmf x * (∑ u : Fin n → Fin m, if surviveRoute u D = s then wUD lam p_ u D else 0) else 0)
      · convert hstep
      · simp_rw [sum_wUD_given_D_route lam p_ r p hp_def hr_def]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hD : applyMaskOut x D = y
        · have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = y.1.1 := by
            rw [← hD]; exact (length_applyMask x D).symm
          by_cases hs : s.1 = y.1
          · have hs_val : s.1.1 = (Finset.univ.filter (fun i : Fin n => D i = true)).card := by
              rw [hcard, hs]
            rw [if_pos hD, if_pos hD, dif_pos hs, if_pos hs_val]
            cases s with
            | mk k f => dsimp only at hs ⊢; subst hs; ring
          · have hs_val : s.1.1 ≠ (Finset.univ.filter (fun i : Fin n => D i = true)).card := by
              rw [hcard]; intro h; exact hs (Fin.ext h)
            rw [if_pos hD, if_pos hD, dif_neg hs, if_neg hs_val]; ring
        · simp [hD]
    · intro x' _ hx'; apply Finset.sum_eq_zero; intro p' _
      have hne : (surviveRoute p'.1 p'.2, (x', applyMaskOut x' p'.2)) ≠ (s, (x, y)) :=
        fun h => hx' (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hsnd : (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf (x, y) =
      P.pmf x * ∑ D : Fin n → Bool, if applyMaskOut x D = y then maskWeight p D else 0 := by
    simp only [ProbDist.snd]
    simp_rw [hL]
    rw [← Finset.sum_mul]
    have hsum1 : ∑ s : DelRoute n m, (if h : s.1 = y.1 then (iidDist r y.1.1).pmf (h ▸ s.2) else 0) = 1 := by
      have := (embedRoute r y.1).sum_one
      simp_rw [embedRoute_pmf] at this; exact this
    rw [hsum1, one_mul]
  rw [hL s, hsnd, embedRoute_pmf]; ring

lemma jointXUD_Elen {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (P : ProbDist (Word n)) :
    let p := ∑ i : Fin m, lam.pmf i * p_ i
    let JQ := jointXUD lam p_ hp_ P
    ∑ xy : Word n × DelOut n,
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (xy.2.1.1 : ℝ) = (n : ℝ) * p := by
  classical
  intro p JQ
  have hsnd_eq : (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd =
      JQ.map (fun t => (t.1, obsY t)) := by
    apply probDist_ext; intro ⟨x, y⟩
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (obsS t)]
    · simp
    · intro s _ hs
      have hne : (obsS t, (t.1, obsY t)) ≠ (s, (x, y)) := fun h => hs (Prod.mk.inj h).1.symm
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsnd_eq]
  simp only [ProbDist.map, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ t : Word n × (Fin n → Fin m) × (Fin n → Bool),
      (∑ xy : Word n × DelOut n, (if (t.1, obsY t) = xy then JQ.pmf t else 0) * (xy.2.1.1 : ℝ)) =
      JQ.pmf t * ((Finset.univ.filter (fun i : Fin n => t.2.2 i = true)).card : ℝ) := fun t => by
    rw [Finset.sum_eq_single (t.1, obsY t)]
    · simp [obsY, applyMaskOut, length_applyMask]
    · intro xy _ hxy; simp [Ne.symm hxy]
    · intro h; exact absurd (Finset.mem_univ _) h
  trans (∑ t : Word n × (Fin n → Fin m) × (Fin n → Bool),
      JQ.pmf t * ((Finset.univ.filter (fun i : Fin n => t.2.2 i = true)).card : ℝ))
  · exact Finset.sum_congr rfl fun t _ => by convert h1 t
  simp only [JQ, jointXUD]
  rw [Fintype.sum_prod_type]
  have h2 : ∀ x : Word n,
      ∑ p' : (Fin n → Fin m) × (Fin n → Bool),
        P.pmf x * wUD lam p_ p'.1 p'.2 * ((Finset.univ.filter (fun i : Fin n => p'.2 i = true)).card : ℝ) =
      P.pmf x * ((n : ℝ) * p) := fun x => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h3 : ∀ D : Fin n → Bool,
        ∑ u : Fin n → Fin m, P.pmf x * wUD lam p_ u D * ((Finset.univ.filter (fun i : Fin n => D i = true)).card : ℝ) =
        P.pmf x * (maskWeight p D * ((Finset.univ.filter (fun i : Fin n => D i = true)).card : ℝ)) := fun D => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_wUD_over_u]; ring
    simp_rw [h3, ← Finset.mul_sum]
    congr 1
    have hcard_sum : ∀ D : Fin n → Bool,
        ((Finset.univ.filter (fun i : Fin n => D i = true)).card : ℝ) =
        ∑ i : Fin n, if D i = true then (1 : ℝ) else 0 := fun D => by
      rw [← Finset.sum_filter]; simp
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin n,
        ∑ D : Fin n → Bool, maskWeight p D * (if D i = true then (1 : ℝ) else 0) = p := fun i => by
      have h4 : ∀ D : Fin n → Bool,
          maskWeight p D * (if D i = true then (1 : ℝ) else 0) =
          ∏ j : Fin n, if j = i then (if D j then p else (0 : ℝ)) else (if D j then p else 1 - p) := fun D => by
        unfold maskWeight
        by_cases hDi : D i = true
        · simp only [hDi, ↓reduceIte, mul_one]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji; simp [hDi]
          · simp [hji]
        · rw [if_neg hDi, mul_zero]
          exact (Finset.prod_eq_zero (i := i) (Finset.mem_univ i) (by simp [hDi])).symm
      simp_rw [h4]
      rw [← Fintype.prod_sum (fun j (b : Bool) => if j = i then (if b then p else (0 : ℝ)) else (if b then p else 1 - p))]
      rw [Finset.prod_eq_single i]
      · simp only [↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, add_zero]
      · intro j _ hji
        simp only [hji, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true]; ring
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [h2, ← Finset.sum_mul, P.sum_one, one_mul]

lemma frag_stepC {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (r : ProbDist (Fin m)) (p : ℝ)
    (hp_def : p = ∑ i : Fin m, lam.pmf i * p_ i)
    (hr_def : ∀ i : Fin m, lam.pmf i * p_ i = p * r.pmf i)
    (P : ProbDist (Word n)) :
    let JQ := jointXUD lam p_ hp_ P
    condEntropy (JQ.map (fun t => (obsS t, obsZ t))) ≤ (n : ℝ) * p * shannonEntropy r := by
  classical
  intro JQ
  let totLen : (Fin m → DelOut n) → Fin (n + 1) := fun z =>
    if h : (∑ i : Fin m, (z i).1.1) ≤ n then ⟨∑ i : Fin m, (z i).1.1, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ n⟩
  have hge := condEntropy_map_right_ge (JQ.map (fun t => (obsS t, obsZ t))) totLen
  have hmap_len : (JQ.map (fun t => (obsS t, obsZ t))).map (fun q => (q.1, totLen q.2)) =
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1)) := by
    apply probDist_ext; intro ⟨s, k⟩
    simp only [ProbDist.map]
    have htot_eq : ∀ t, totLen (obsZ t) = (obsY t).1 := fun t => by
      dsimp only [totLen, obsZ, obsY]
      have hlen := totalLen_branchTrace t.1 t.2.1 t.2.2
      have hle : ∑ i : Fin m, (branchTrace t.1 t.2.1 t.2.2 i).1.1 ≤ n := by
        rw [hlen]; exact Nat.lt_succ_iff.mp (applyMaskOut t.1 t.2.2).1.2
      rw [dif_pos hle]
      exact Fin.ext hlen
    have hL : ∀ {α : Type} [Fintype α] (g : Word n × (Fin n → Fin m) × (Fin n → Bool) → α)
        (h : α → Fin (n + 1)),
        (∑ q : DelRoute n m × α, if (q.1, h q.2) = (s, k) then
          ∑ t, if (obsS t, g t) = q then JQ.pmf t else 0 else 0) =
        ∑ t, if (obsS t, h (g t)) = (s, k) then JQ.pmf t else 0 := by
      intro α _ g h
      calc _ = ∑ q, ∑ t, if (q.1, h q.2) = (s, k) ∧ (obsS t, g t) = q then JQ.pmf t else 0 := by
              refine Finset.sum_congr rfl fun q _ => by by_cases hq : (q.1, h q.2) = (s, k) <;> simp [hq]
        _ = ∑ t, ∑ q, if (q.1, h q.2) = (s, k) ∧ (obsS t, g t) = q then JQ.pmf t else 0 := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_eq_single (obsS t, g t)]
              · simp
              · intro q _ hq; simp [Ne.symm hq]
              · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ t, if (obsS t, totLen (obsZ t)) = (s, k) then JQ.pmf t else 0)
    · convert hL obsZ totLen
    · trans (∑ t, if (obsS t, (obsY t).1) = (s, k) then JQ.pmf t else 0)
      · refine Finset.sum_congr rfl fun t _ => by rw [htot_eq t]
      · convert (hL (fun t => (t.1, obsY t)) (fun xy => xy.2.1)).symm
  rw [hmap_len] at hge
  have hS_XY := jointXUD_S_XY_pmf lam p_ hp_ r p hp_def hr_def P
  have hS_len_pmf : ∀ (s : DelRoute n m) (k : Fin (n + 1)),
      ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).pmf (s, k) =
      ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).snd.pmf k *
        (embedRoute r k).pmf s := by
    intro s k
    have h1 : ∀ s : DelRoute n m,
        ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).pmf (s, k) =
        (embedRoute r k).pmf s * ∑ xy : Word n × DelOut n,
          if xy.2.1 = k then (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy else 0 := fun s => by
      simp only [ProbDist.map]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hxy : xy.2.1 = k
        · rw [if_pos (by rw [hxy]), if_pos hxy]
          have hS := jointXUD_S_XY_pmf lam p_ hp_ r p hp_def hr_def P s xy
          simp only [ProbDist.map] at hS
          rw [hS, hxy]; ring
        · have hne : (s, xy.2.1) ≠ (s, k) := fun h => hxy (Prod.mk.inj h).2
          rw [if_neg hne, if_neg hxy, mul_zero]
      · intro s' _ hs'; apply Finset.sum_eq_zero; intro xy _
        have hne : (s', xy.2.1) ≠ (s, k) := fun h => hs' (Prod.mk.inj h).1
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ s) h
    have hsnd : ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).snd.pmf k =
        ∑ xy : Word n × DelOut n,
          if xy.2.1 = k then (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy else 0 := by
      change ∑ s : DelRoute n m, ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).pmf (s, k) = _
      simp_rw [h1]
      rw [← Finset.sum_mul, (embedRoute r k).sum_one, one_mul]
    rw [h1 s, hsnd]; ring
  have hH_S_len :
      condEntropy ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))) =
      (n : ℝ) * p * shannonEntropy r := by
    rw [condEntropy_eq_sum_cond _ (embedRoute r) hS_len_pmf]
    simp_rw [shannonEntropy_embedRoute]
    have hsnd_k : ∀ k : Fin (n + 1),
        ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).snd.pmf k =
        ∑ xy : Word n × DelOut n,
          if xy.2.1 = k then (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy else 0 := fun k => by
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      by_cases hxy : xy.2.1 = k
      · rw [if_pos hxy]
        have h1 : ∀ s : DelRoute n m,
            ∑ s' : DelRoute n m,
              (if (s, xy.2.1) = (s', k) then (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy) else 0) =
            (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy) := fun s => by
          rw [Finset.sum_eq_single s]
          · simp [hxy]
          · intro s' _ hs'
            have hne : (s, xy.2.1) ≠ (s', k) := fun h => hs' (Prod.mk.inj h).1.symm
            rw [if_neg hne]
          · intro h; exact absurd (Finset.mem_univ s) h
        change (∑ s : DelRoute n m, ∑ s' : DelRoute n m,
            if (s, xy.2.1) = (s', k) then (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy) else 0) =
          ∑ s : DelRoute n m, (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy)
        exact Finset.sum_congr rfl fun s _ => by convert h1 s
      · rw [if_neg hxy]
        apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro s' _
        have hne : (s, xy.2.1) ≠ (s', k) := fun h => hxy (Prod.mk.inj h).2
        rw [if_neg hne]
    have hsum_k :
        ∑ k : Fin (n + 1),
          ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun q => (q.1, q.2.2.1))).snd.pmf k *
            ((k.1 : ℝ) * shannonEntropy r) =
        (∑ xy : Word n × DelOut n,
          (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (xy.2.1.1 : ℝ)) * shannonEntropy r := by
      rw [Finset.sum_mul]
      simp_rw [hsnd_k, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [Finset.sum_eq_single xy.2.1]
      · simp; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_k, jointXUD_Elen lam p_ hp_ P, ← hp_def]
  linarith

def fT_route {m n : ℕ} (s : DelRoute n m) (xy : Word n × DelOut n) :
    Fin n → Fin m → Fin (n + 1) :=
  if h : s.1.1 = xy.2.1.1 then
    runRouteCounts xy.2 (fun j => s.2 ⟨j.1, h.symm ▸ j.2⟩)
  else fun _ _ => ⟨0, Nat.zero_lt_succ n⟩

lemma fT_route_obs {m n : ℕ} (t : Word n × (Fin n → Fin m) × (Fin n → Bool)) :
    fT_route (obsS t) (t.1, obsY t) = obsT t := by
  dsimp only [fT_route, obsT]
  have h : (obsS t).1.1 = (obsY t).1.1 := by
    simp [obsS, obsY, surviveRoute, applyMaskOut, length_applyMaskRoute, length_applyMask]
  rw [dif_pos h]

lemma frag_stepD_T_pmf {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (r : ProbDist (Fin m)) (p : ℝ)
    (hp_def : p = ∑ i : Fin m, lam.pmf i * p_ i)
    (hr_def : ∀ i : Fin m, lam.pmf i * p_ i = p * r.pmf i)
    (P : ProbDist (Word n)) (T : Fin n → Fin m → Fin (n + 1)) (xy : Word n × DelOut n) :
    let JQ := jointXUD lam p_ hp_ P
    let P_SXYT := JQ.map (fun t => (obsS t, (t.1, obsY t), obsT t))
    (P_SXYT.map (fun q => (q.2.2, q.2.1))).pmf (T, xy) =
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
        ((iidDist r xy.2.1.1).map (runRouteCounts xy.2)).pmf T := by
  classical
  intro JQ P_SXYT
  have hS_XY := jointXUD_S_XY_pmf lam p_ hp_ r p hp_def hr_def P
  simp only [ProbDist.map, P_SXYT]
  have h1 :
      (∑ q, if (q.2.2, q.2.1) = (T, xy) then
        ∑ t, if (obsS t, (t.1, obsY t), obsT t) = q then JQ.pmf t else 0 else 0) =
      ∑ t, if (obsT t, (t.1, obsY t)) = (T, xy) then JQ.pmf t else 0 := by
    calc _ = ∑ q, ∑ t, if (q.2.2, q.2.1) = (T, xy) ∧ (obsS t, (t.1, obsY t), obsT t) = q
              then JQ.pmf t else 0 := by
            refine Finset.sum_congr rfl fun q _ => by by_cases h : (q.2.2, q.2.1) = (T, xy) <;> simp [h]
      _ = ∑ t, ∑ q, if (q.2.2, q.2.1) = (T, xy) ∧ (obsS t, (t.1, obsY t), obsT t) = q
              then JQ.pmf t else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single (obsS t, (t.1, obsY t), obsT t)]
            · simp
            · intro q _ hq; simp [Ne.symm hq]
            · intro h; exact absurd (Finset.mem_univ _) h
  have h2 :
      (∑ t, if (obsT t, (t.1, obsY t)) = (T, xy) then JQ.pmf t else 0) =
      ∑ s : DelRoute n m, if fT_route s xy = T then
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy) else 0 := by
    simp only [ProbDist.map]
    calc _ = ∑ t, ∑ s : DelRoute n m, if fT_route s xy = T ∧ (obsS t, (t.1, obsY t)) = (s, xy)
              then JQ.pmf t else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_eq_single (obsS t)]
            · by_cases hxy : (t.1, obsY t) = xy
              · rw [← hxy]; simp [fT_route_obs t]
              · simp [Prod.mk.injEq, hxy]
            · intro s _ hs; simp [Prod.mk.injEq, Ne.symm hs]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ s : DelRoute n m, ∑ t, if fT_route s xy = T ∧ (obsS t, (t.1, obsY t)) = (s, xy)
              then JQ.pmf t else 0 := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun s _ => by by_cases h : fT_route s xy = T <;> simp [h]
  have h3 :
      (∑ s : DelRoute n m, if fT_route s xy = T then
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).pmf (s, xy) else 0) =
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
        ∑ s : Fin xy.2.1.1 → Fin m, if runRouteCounts xy.2 s = T then (iidDist r xy.2.1.1).pmf s else 0 := by
    calc _ = (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
              ∑ s : DelRoute n m, if fT_route s xy = T then (embedRoute r xy.2.1).pmf s else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [hS_XY]; split_ifs <;> ring
      _ = _ := by
            congr 1
            simp_rw [embedRoute_pmf]
            rw [Fintype.sum_sigma, Finset.sum_eq_single xy.2.1]
            · simp only [↓reduceDIte]
              refine Finset.sum_congr rfl fun s _ => ?_
              have hft : fT_route ⟨xy.2.1, s⟩ xy = runRouteCounts xy.2 s := by simp [fT_route]
              rw [hft]
            · intro k _ hk; apply Finset.sum_eq_zero; intro s _; simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
  convert (h1.trans h2).trans h3; rfl

set_option maxHeartbeats 600000 in
lemma frag_stepD {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1) (r : ProbDist (Fin m)) (p : ℝ)
    (hp_def : p = ∑ i : Fin m, lam.pmf i * p_ i)
    (hr_def : ∀ i : Fin m, lam.pmf i * p_ i = p * r.pmf i)
    (P : ProbDist (Word n)) :
    let JQ := jointXUD lam p_ hp_ P
    condEntropy (JQ.map (fun t => (obsS t, (t.1, obsZ t)))) ≥
      (n : ℝ) * p * shannonEntropy r -
      ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
          ((runs (List.ofFn xy.2.2)).map (fun q => multEntropy r q.2)).sum := by
  classical
  intro JQ
  have hS_XY := jointXUD_S_XY_pmf lam p_ hp_ r p hp_def hr_def P
  have hge1 : condEntropy (JQ.map (fun t => (obsS t, ((t.1, obsY t), obsT t)))) ≤
      condEntropy (JQ.map (fun t => (obsS t, (t.1, obsZ t)))) := by
    have hm : JQ.map (fun t => (obsS t, (t.1, obsZ t))) =
        (JQ.map (fun t => (obsS t, ((t.1, obsY t), obsT t)))).map
          (fun q => (q.1, (q.2.1.1, reconstructZ q.2.1.2 q.2.2))) := by
      apply probDist_ext; intro ⟨s, x, z⟩
      simp only [ProbDist.map]
      have hstep :
          ∑ t, (if (obsS t, (t.1, obsZ t)) = (s, (x, z)) then JQ.pmf t else 0) =
          ∑ q, if (q.1, (q.2.1.1, reconstructZ q.2.1.2 q.2.2)) = (s, (x, z)) then
            ∑ t, if (obsS t, ((t.1, obsY t), obsT t)) = q then JQ.pmf t else 0 else 0 := by
        calc _ = ∑ t, if (obsS t, (t.1, reconstructZ (obsY t) (obsT t))) = (s, (x, z)) then JQ.pmf t else 0 := by
                refine Finset.sum_congr rfl fun t _ => by
                  have hz : obsZ t = reconstructZ (obsY t) (obsT t) := by
                    dsimp only [obsZ, obsY, obsT]; exact (reconstructZ_eq t.1 t.2.1 t.2.2).symm
                  rw [hz]
          _ = ∑ q, ∑ t, if (q.1, (q.2.1.1, reconstructZ q.2.1.2 q.2.2)) = (s, (x, z)) ∧
                  (obsS t, ((t.1, obsY t), obsT t)) = q then JQ.pmf t else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_eq_single (obsS t, ((t.1, obsY t), obsT t))]
                · simp
                · intro q _ hq; simp [Ne.symm hq]
                · intro h; exact absurd (Finset.mem_univ _) h
          _ = _ := by
                refine Finset.sum_congr rfl fun q _ => by
                  by_cases h : (q.1, (q.2.1.1, reconstructZ q.2.1.2 q.2.2)) = (s, (x, z)) <;> simp [h]
      convert hstep
    rw [hm]
    exact condEntropy_map_right_ge (JQ.map (fun t => (obsS t, ((t.1, obsY t), obsT t))))
      (fun q => (q.1.1, reconstructZ q.1.2 q.2))
  let P_SXYT := JQ.map (fun t => (obsS t, (t.1, obsY t), obsT t))
  have hchain := condEntropy_chain P_SXYT
  have hmap_SXYT : P_SXYT.map (fun q => (q.1, (q.2.1, q.2.2))) =
      JQ.map (fun t => (obsS t, ((t.1, obsY t), obsT t))) := by
    apply probDist_ext; intro ⟨s, xy, T⟩
    simp only [ProbDist.map, P_SXYT]
    rw [Finset.sum_eq_single (s, xy, T)]
    · simp only [↓reduceIte]
    · intro q _ hq
      have : (q.1, (q.2.1, q.2.2)) ≠ (s, (xy, T)) := fun h => by
        apply hq; simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hST_det : P_SXYT.map (fun q => ((q.1, q.2.2), q.2.1)) =
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).map (fun p' => ((p'.1, fT_route p'.1 p'.2), p'.2)) := by
    apply probDist_ext; intro ⟨⟨s, T⟩, xy⟩
    simp only [ProbDist.map, P_SXYT]
    have hstep :
        (∑ q, if ((q.1, q.2.2), q.2.1) = ((s, T), xy) then
          ∑ t, if (obsS t, (t.1, obsY t), obsT t) = q then JQ.pmf t else 0 else 0) =
        ∑ p', if ((p'.1, fT_route p'.1 p'.2), p'.2) = ((s, T), xy) then
          ∑ t, if (obsS t, (t.1, obsY t)) = p' then JQ.pmf t else 0 else 0 := by
      calc _ = ∑ t, if ((obsS t, obsT t), (t.1, obsY t)) = ((s, T), xy) then JQ.pmf t else 0 := by
            rw [Finset.sum_eq_single (s, xy, T)]
            · simp only [↓reduceIte]
              refine Finset.sum_congr rfl fun t _ => by
                by_cases h : obsS t = s ∧ (t.1, obsY t) = xy ∧ obsT t = T
                · simp [Prod.mk.injEq, h]
                · simp only [Prod.mk.injEq]; split_ifs <;> tauto
            · intro q _ hq
              have : ((q.1, q.2.2), q.2.1) ≠ ((s, T), xy) := fun h => by
                apply hq; simp only [Prod.mk.injEq] at h
                exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ t, if ((obsS t, fT_route (obsS t) (t.1, obsY t)), (t.1, obsY t)) = ((s, T), xy) then JQ.pmf t else 0 := by
            refine Finset.sum_congr rfl fun t _ => by rw [fT_route_obs t]
        _ = _ := by
            symm
            calc _ = ∑ p', ∑ t, if ((p'.1, fT_route p'.1 p'.2), p'.2) = ((s, T), xy) ∧ (obsS t, (t.1, obsY t)) = p'
                      then JQ.pmf t else 0 := by
                    refine Finset.sum_congr rfl fun p' _ => by
                      by_cases h : ((p'.1, fT_route p'.1 p'.2), p'.2) = ((s, T), xy) <;> simp [h]
              _ = ∑ t, ∑ p', if ((p'.1, fT_route p'.1 p'.2), p'.2) = ((s, T), xy) ∧ (obsS t, (t.1, obsY t)) = p'
                      then JQ.pmf t else 0 := Finset.sum_comm
              _ = _ := by
                    refine Finset.sum_congr rfl fun t _ => ?_
                    rw [Finset.sum_eq_single (obsS t, (t.1, obsY t))]
                    · simp
                    · intro p' _ hp'; simp [Ne.symm hp']
                    · intro h; exact absurd (Finset.mem_univ _) h
    convert hstep
  have hH_S_XY : condEntropy (JQ.map (fun t => (obsS t, (t.1, obsY t)))) =
      (n : ℝ) * p * shannonEntropy r := by
    rw [condEntropy_eq_sum_cond (JQ.map (fun t => (obsS t, (t.1, obsY t)))) (fun xy => embedRoute r xy.2.1) hS_XY]
    simp_rw [shannonEntropy_embedRoute, ← mul_assoc, ← Finset.sum_mul]
    rw [jointXUD_Elen lam p_ hp_ P, ← hp_def]
  have hsnd_T : ∀ xy : Word n × DelOut n,
      (P_SXYT.map (fun q => (q.2.2, q.2.1))).snd.pmf xy =
      (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy := fun xy => by
    change ∑ T : Fin n → Fin m → Fin (n + 1), (P_SXYT.map (fun q => (q.2.2, q.2.1))).pmf (T, xy) = _
    refine (Finset.sum_congr rfl fun T _ => frag_stepD_T_pmf lam p_ hp_ r p hp_def hr_def P T xy).trans ?_
    rw [← Finset.mul_sum, ((iidDist r xy.2.1.1).map (runRouteCounts xy.2)).sum_one, mul_one]
  have hT_XY_pmf : ∀ (T : Fin n → Fin m → Fin (n + 1)) (xy : Word n × DelOut n),
      (P_SXYT.map (fun q => (q.2.2, q.2.1))).pmf (T, xy) =
      (P_SXYT.map (fun q => (q.2.2, q.2.1))).snd.pmf xy *
        ((iidDist r xy.2.1.1).map (runRouteCounts xy.2)).pmf T := fun T xy => by
    rw [hsnd_T xy]; exact frag_stepD_T_pmf lam p_ hp_ r p hp_def hr_def P T xy
  have hH_T_XY : condEntropy (P_SXYT.map (fun q => (q.2.2, q.2.1))) =
      ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
          ((runs (List.ofFn xy.2.2)).map (fun q => multEntropy r q.2)).sum := by
    rw [condEntropy_eq_sum_cond (P_SXYT.map (fun q => (q.2.2, q.2.1)))
      (fun xy => (iidDist r xy.2.1.1).map (runRouteCounts xy.2)) hT_XY_pmf]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [shannonEntropy_runRouteCounts, hsnd_T xy]
  set Q_SXY := JQ.map (fun t => (obsS t, (t.1, obsY t)))
  have hdet := condEntropy_pair_det Q_SXY fT_route
  rw [hmap_SXYT] at hchain
  rw [hST_det] at hchain
  change condEntropy (JQ.map (fun t => (obsS t, (t.1, obsY t), obsT t))) =
    condEntropy (Q_SXY.map (fun p' => ((p'.1, fT_route p'.1 p'.2), p'.2))) -
    condEntropy (P_SXYT.map (fun q => (q.2.2, q.2.1))) at hchain
  rw [hdet, hH_S_XY, hH_T_XY] at hchain
  linarith

/-! ### Finite-block fragmentation bound and Theorem 4 -/

/-- Finite-block multibranch fragmentation inequality combining Steps A–D and `multEntropy_le`. -/
theorem finite_block_fragmentation {m n : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < ∑ i : Fin m, lam.pmf i * p_ i)
    (hp1 : ∑ i : Fin m, lam.pmf i * p_ i < 1)
    (P : ProbDist (Word n)) :
    let p : ℝ := ∑ i : Fin m, lam.pmf i * p_ i
    let r : ProbDist (Fin m) :=
      { pmf := fun i => lam.pmf i * p_ i / p
        nonneg := fun i => div_nonneg (mul_nonneg (lam.nonneg i) (hp_ i).1) hp0.le
        sum_one := by rw [← Finset.sum_div, div_self hp0.ne'] }
    deletionChannelMI (1 - p) n P ≤
      (n : ℝ) * (∑ i : Fin m, lam.pmf i * F (p_ i)) +
      (m : ℝ) * log2 (n + 1 : ℝ) +
      (n : ℝ) * p * shannonEntropy r -
      Delta2 r * (∑ x : Word n, P.pmf x * expectedA2 p x) -
      Delta3 r * (∑ x : Word n, P.pmf x * expectedA3 p x) := by
  classical
  intro p r
  have hr_def : ∀ i : Fin m, lam.pmf i * p_ i = p * r.pmf i := fun i => by
    dsimp [r]; rw [mul_div_cancel₀ _ hp0.ne']
  have hA := frag_stepA lam p_ hp_ hp0.le hp1.le P
  have hB := frag_stepB lam p_ hp_ P
  have hC := frag_stepC lam p_ hp_ r p rfl hr_def P
  have hD := frag_stepD lam p_ hp_ r p rfl hr_def P
  set JQ := jointXUD lam p_ hp_ P
  -- Bound the run-entropy expectation via multEntropy_le
  have hper_y : ∀ y : DelOut n,
      ((runs (List.ofFn y.2)).map (fun q => multEntropy r q.2)).sum ≤
      (y.1.1 : ℝ) * shannonEntropy r -
      Delta2 r * (A2 (List.ofFn y.2) : ℝ) -
      Delta3 r * (A3 (List.ofFn y.2) : ℝ) := fun y => by
    have hle_list : ∀ rs : List (Bool × ℕ),
        (rs.map (fun q => multEntropy r q.2)).sum ≤
        ((rs.map Prod.snd).sum : ℝ) * shannonEntropy r -
        Delta2 r * (((rs.map (fun q => q.2 - 1)).sum : ℕ) : ℝ) -
        Delta3 r * (((rs.map (fun q => q.2 - 2)).sum : ℕ) : ℝ) := by
      intro rs
      induction rs with
      | nil => simp
      | cons hd tl ih =>
        have h1 := multEntropy_le r hd.2
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        linarith
    have h := hle_list (runs (List.ofFn y.2))
    rw [runs_sum_length, List.length_ofFn, runs_sum_A2, runs_sum_A3] at h
    exact h
  have hExp_fn : ∀ (g : List Bool → ℝ),
      ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * g (List.ofFn xy.2.2) =
      ∑ x : Word n, P.pmf x * ∑ D : Fin n → Bool, maskWeight p D * g (applyMask x D) := by
    intro g
    have hsnd_eq : (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd =
        JQ.map (fun t => (t.1, obsY t)) := by
      apply probDist_ext; intro ⟨x, y⟩
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single (obsS t)]
      · simp
      · intro s _ hs
        have hne : (obsS t, (t.1, obsY t)) ≠ (s, (x, y)) := fun h => hs (Prod.mk.inj h).1.symm
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsnd_eq]
    simp only [ProbDist.map, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ t : Word n × (Fin n → Fin m) × (Fin n → Bool),
        ∑ xy : Word n × DelOut n, (if (t.1, obsY t) = xy then JQ.pmf t else 0) * g (List.ofFn xy.2.2) =
        JQ.pmf t * g (applyMask t.1 t.2.2) := fun t => by
      rw [Finset.sum_eq_single (t.1, obsY t)]
      · simp [obsY, ofFn_applyMaskOut]
      · intro xy _ hxy; simp [Ne.symm hxy]
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ t : Word n × (Fin n → Fin m) × (Fin n → Bool),
        JQ.pmf t * g (applyMask t.1 t.2.2))
    · exact Finset.sum_congr rfl fun t _ => by convert h1 t
    simp only [JQ, jointXUD]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_wUD_over_u]; ring
  have hRunSum :
      ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
          ((runs (List.ofFn xy.2.2)).map (fun q => multEntropy r q.2)).sum ≤
      (n : ℝ) * p * shannonEntropy r -
      Delta2 r * (∑ x : Word n, P.pmf x * expectedA2 p x) -
      Delta3 r * (∑ x : Word n, P.pmf x * expectedA3 p x) := by
    have hsum1 :
        ∑ xy : Word n × DelOut n,
          (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
            ((runs (List.ofFn xy.2.2)).map (fun q => multEntropy r q.2)).sum ≤
        ∑ xy : Word n × DelOut n,
          (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy *
            ((xy.2.1.1 : ℝ) * shannonEntropy r -
              Delta2 r * (A2 (List.ofFn xy.2.2) : ℝ) -
              Delta3 r * (A3 (List.ofFn xy.2.2) : ℝ)) :=
      Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hper_y xy.2)
        ((JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.nonneg xy)
    refine hsum1.trans_eq ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hE1 : ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * ((xy.2.1.1 : ℝ) * shannonEntropy r) =
        (n : ℝ) * p * shannonEntropy r := by
      have h1 : ∑ xy : Word n × DelOut n,
          (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * ((xy.2.1.1 : ℝ) * shannonEntropy r) =
          (∑ xy : Word n × DelOut n,
            (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (xy.2.1.1 : ℝ)) * shannonEntropy r := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun xy _ => by ring
      rw [h1, jointXUD_Elen lam p_ hp_ P]
    have hE2 : ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (Delta2 r * (A2 (List.ofFn xy.2.2) : ℝ)) =
        Delta2 r * (∑ x : Word n, P.pmf x * expectedA2 p x) := by
      have := hExp_fn (fun l => (A2 l : ℝ))
      calc _ = Delta2 r * ∑ xy, (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (A2 (List.ofFn xy.2.2) : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => by ring
        _ = _ := by rw [this]; rfl
    have hE3 : ∑ xy : Word n × DelOut n,
        (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (Delta3 r * (A3 (List.ofFn xy.2.2) : ℝ)) =
        Delta3 r * (∑ x : Word n, P.pmf x * expectedA3 p x) := by
      have := hExp_fn (fun l => (A3 l : ℝ))
      calc _ = Delta3 r * ∑ xy, (JQ.map (fun t => (obsS t, (t.1, obsY t)))).snd.pmf xy * (A3 (List.ofFn xy.2.2) : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xy _ => by ring
        _ = _ := by rw [this]; rfl
    rw [hE1, hE2, hE3]
  linarith

/-- **Theorem 4 (`thm:sharpened-frag`, Sharpened Multibranch Fragmentation Inequality):**
For branch survival probabilities `p₁, …, pₘ ∈ [0, 1]` and nonnegative weights `λ₁, …, λₘ`
summing to `1` with `p = ∑ λᵢ pᵢ ∈ (0, 1)` and `rᵢ = λᵢ pᵢ / p`:
1. `Δ₂(r) ≥ 0` and `Δ₃(r) ≥ 0`, both strictly positive whenever at least two `rᵢ > 0`.
2. `F(p) ≤ ∑ λᵢ F(pᵢ) + p H(r) - Δ₂(r) p(1-p)/(2-p) - Δ₃(r) p(1-p)²/(2-p)²`. -/
theorem thm_sharpened_frag {m : ℕ} (lam : ProbDist (Fin m)) (p_ : Fin m → ℝ)
    (hp_ : ∀ i, p_ i ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < ∑ i : Fin m, lam.pmf i * p_ i)
    (hp1 : ∑ i : Fin m, lam.pmf i * p_ i < 1) :
    let p : ℝ := ∑ i : Fin m, lam.pmf i * p_ i
    let r : ProbDist (Fin m) :=
      { pmf := fun i => lam.pmf i * p_ i / p
        nonneg := fun i => div_nonneg (mul_nonneg (lam.nonneg i) (hp_ i).1) hp0.le
        sum_one := by rw [← Finset.sum_div, div_self hp0.ne'] }
    0 ≤ Delta2 r ∧ 0 ≤ Delta3 r ∧
    ((∃ i j : Fin m, i ≠ j ∧ 0 < r.pmf i ∧ 0 < r.pmf j) → 0 < Delta2 r ∧ 0 < Delta3 r) ∧
    F p ≤ (∑ i : Fin m, lam.pmf i * F (p_ i)) + p * shannonEntropy r
          - Delta2 r * (p * (1 - p) / (2 - p))
          - Delta3 r * (p * (1 - p) ^ 2 / (2 - p) ^ 2) := by
  intro p r
  have hD2 : 0 ≤ Delta2 r := Delta2_nonneg r
  have hD3 : 0 ≤ Delta3 r := Delta3_nonneg r
  refine ⟨hD2, hD3, Delta2_Delta3_pos_of_two_pos r, ?_⟩
  have hJ_bound : ∀ n : ℕ, 3 ≤ n →
      J n p / (n : ℝ) ≤
        (∑ i : Fin m, lam.pmf i * F (p_ i)) +
        (m : ℝ) * log2 (n + 1 : ℝ) / (n : ℝ) +
        p * shannonEntropy r -
        Delta2 r * (expectedA2 p (altWord false n) / (n : ℝ)) -
        Delta3 r * (expectedA3 p (altWord false n) / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    have hP_le : ∀ P : ProbDist (Word n),
        deletionChannelMI (1 - p) n P ≤
        (n : ℝ) * (∑ i : Fin m, lam.pmf i * F (p_ i)) +
        (m : ℝ) * log2 (n + 1 : ℝ) +
        (n : ℝ) * p * shannonEntropy r -
        Delta2 r * expectedA2 p (altWord false n) -
        Delta3 r * expectedA3 p (altWord false n) := fun P => by
      have hfb := finite_block_fragmentation lam p_ hp_ hp0 hp1 P
      have hA2_alt : expectedA2 p (altWord false n) ≤ ∑ x : Word n, P.pmf x * expectedA2 p x := by
        have halt := (thm_run_extrema_A2 hp0 hp1 (by omega : 2 ≤ n) (altWord false n)).2.mpr
          (altWord_isAlternating false n)
        have hmin : ∀ x : Word n, expectedA2 p (altWord false n) ≤ expectedA2 p x := fun x => by
          rw [halt]; exact (thm_run_extrema_A2 hp0 hp1 (by omega : 2 ≤ n) x).1
        calc expectedA2 p (altWord false n)
            = ∑ x : Word n, P.pmf x * expectedA2 p (altWord false n) := by
              rw [← Finset.sum_mul, P.sum_one, one_mul]
          _ ≤ ∑ x : Word n, P.pmf x * expectedA2 p x :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmin x) (P.nonneg x)
      have hA3_alt : expectedA3 p (altWord false n) ≤ ∑ x : Word n, P.pmf x * expectedA3 p x := by
        have hmin : ∀ x : Word n, expectedA3 p (altWord false n) ≤ expectedA3 p x := fun x => by
          have hx := (thm_run_extrema_A3 hp0 hp1 hn x).1
          have halt := expectedA3_altWord p false n
          linarith
        calc expectedA3 p (altWord false n)
            = ∑ x : Word n, P.pmf x * expectedA3 p (altWord false n) := by
              rw [← Finset.sum_mul, P.sum_one, one_mul]
          _ ≤ ∑ x : Word n, P.pmf x * expectedA3 p x :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmin x) (P.nonneg x)
      have h1 := mul_le_mul_of_nonneg_left hA2_alt hD2
      have h2 := mul_le_mul_of_nonneg_left hA3_alt hD3
      linarith
    let P₀ : ProbDist (Word n) :=
      { pmf := fun x => if x = fun _ => false then 1 else 0
        nonneg := fun x => by split_ifs <;> norm_num
        sum_one := by simp }
    have hJ : J n p ≤
        (n : ℝ) * (∑ i : Fin m, lam.pmf i * F (p_ i)) +
        (m : ℝ) * log2 (n + 1 : ℝ) +
        (n : ℝ) * p * shannonEntropy r -
        Delta2 r * expectedA2 p (altWord false n) -
        Delta3 r * expectedA3 p (altWord false n) := by
      unfold J binaryDeletionMaxMI
      refine csSup_le ⟨_, ⟨P₀, rfl⟩⟩ ?_
      rintro _ ⟨P, rfl⟩
      exact hP_le P
    calc J n p ≤ _ := hJ
      _ = ((∑ i : Fin m, lam.pmf i * F (p_ i)) +
          (m : ℝ) * log2 (n + 1 : ℝ) / (n : ℝ) +
          p * shannonEntropy r -
          Delta2 r * (expectedA2 p (altWord false n) / (n : ℝ)) -
          Delta3 r * (expectedA3 p (altWord false n) / (n : ℝ))) * (n : ℝ) := by
        field_simp [hn_pos.ne']
  have hLimL : Tendsto (fun n : ℕ => J n p / (n : ℝ)) atTop (𝓝 (F p)) :=
    tendsto_J_div_F hp0.le hp1.le
  have hLogZero : Tendsto (fun n : ℕ => (m : ℝ) * log2 (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        hlog.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at hinv
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have hmul := hcomp.mul hratio
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
    have h2 : Tendsto (fun n : ℕ => ((m : ℝ) / Real.log 2) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using h1.const_mul ((m : ℝ) / Real.log 2)
    refine h2.congr fun n => ?_
    unfold log2; ring
  have hLimR : Tendsto (fun n : ℕ =>
      (∑ i : Fin m, lam.pmf i * F (p_ i)) +
      (m : ℝ) * log2 (n + 1 : ℝ) / (n : ℝ) +
      p * shannonEntropy r -
      Delta2 r * (expectedA2 p (altWord false n) / (n : ℝ)) -
      Delta3 r * (expectedA3 p (altWord false n) / (n : ℝ))) atTop
      (𝓝 ((∑ i : Fin m, lam.pmf i * F (p_ i)) + p * shannonEntropy r
          - Delta2 r * (p * (1 - p) / (2 - p))
          - Delta3 r * (p * (1 - p) ^ 2 / (2 - p) ^ 2))) := by
    have hA2 := (thm_run_extrema_A2_asymp hp0 hp1).const_mul (Delta2 r)
    have hA3 := (thm_run_extrema_A3_asymp hp0 hp1).const_mul (Delta3 r)
    have hsum := (((tendsto_const_nhds (x := ∑ i : Fin m, lam.pmf i * F (p_ i)).add hLogZero).add
      (tendsto_const_nhds (x := p * shannonEntropy r))).sub hA2).sub hA3
    simpa [add_zero] using hsum
  exact le_of_tendsto_of_tendsto hLimL hLimR
    (Filter.eventually_atTop.mpr ⟨3, hJ_bound⟩)

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
