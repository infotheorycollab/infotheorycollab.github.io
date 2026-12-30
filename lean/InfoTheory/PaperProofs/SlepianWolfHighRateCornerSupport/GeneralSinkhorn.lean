import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.OneSidedAchievability

/-!
# Theorem 3: General-Alphabet Corner Lower Bound via Sinkhorn Reduction

Formalizes Theorem 3 of `paper/slepian-wolf-high-rate-corner/main.tex`:
- `psi4`: 4-type simultaneous-shift exponent functional
  `Ψ(Q) = -log₂(|X| |Y|) + I_Q(X X̃; Y Ỹ) - (1/2) E_Q[log₂ P(X, Y)] - (1/2) E_Q[log₂ P(X̃, Ỹ)]`.
- `sinkhorn_4to2_exact`: exact 4-to-2 Sinkhorn subadditivity reduction `E12Star P ≤ Ψ(Q)`
  whenever `Q.fst = U_{X×X}` and `Q.snd = U_{Y×Y}`.
- `sinkhorn_4to2_near_uniform`: compactness + continuity perturbation bound.
- `exists_single_shell_encoder`: single-shell (`|A| = 1`) low-entropy singleton + conflict-graph
  coloring + bin balancing encoder on any finite alphabet `α` with `2 ≤ |α|`.
- `thm3_sinkhorn_lower_bound`: `min (E1Star P) (min (E2Star P) (E12Star P)) ≤ swCornerLimit P`.
- `thm3_exact_corner_binary_X`: unconditional exactness when `|X| = 2` and
  `E1Star P ≤ min (E2Star P) (E12Star P)`.
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma probDist_eq_of_pmf_eq' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

private lemma pmf_le_one_aux {α : Type*} [Fintype α] (P : ProbDist α) (a : α) :
    P.pmf a ≤ 1 :=
  le_trans (Finset.single_le_sum (f := P.pmf) (fun _ _ => P.nonneg _) (Finset.mem_univ a)) P.sum_one.le

private lemma klDivergence_eq_ite_zero' {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klDivergence P Q = ∑ a : α, if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a) := by
  unfold klDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P.pmf a = 0
  · simp [h]
  · have hpos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
    rw [if_neg (not_le.mpr hpos), if_neg h]

private lemma shannonEntropy_eq_neg_ite_zero' {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = -(∑ a : α, if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a)) := by
  unfold shannonEntropy negPLogP
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P.pmf a = 0
  · simp [h]
  · have hpos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
    rw [if_neg (not_le.mpr hpos), if_neg h]; ring

private lemma probDist_map_pmf {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (P : ProbDist α) (b : β) :
    (P.map f).pmf b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), P.pmf a := by
  unfold ProbDist.map; dsimp
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

private lemma shannonEntropy_uniform_eq {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (ProbDist.uniform : ProbDist α) = log2 (Fintype.card α : ℝ) := by
  rw [shannonEntropy_eq_neg_ite_zero']
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (1 / (Fintype.card α : ℝ)) ≠ 0 := by positivity
  have hlog : log2 (1 / (Fintype.card α : ℝ)) = -log2 (Fintype.card α : ℝ) := by
    unfold log2; rw [Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub, neg_div]
  have hterm : ∀ a : α, (if (ProbDist.uniform : ProbDist α).pmf a = 0 then 0
      else (ProbDist.uniform : ProbDist α).pmf a * log2 ((ProbDist.uniform : ProbDist α).pmf a)) =
      -(1 / (Fintype.card α : ℝ)) * log2 (Fintype.card α : ℝ) := fun a => by
    have hpmf : (ProbDist.uniform : ProbDist α).pmf a = 1 / (Fintype.card α : ℝ) := rfl
    rw [hpmf, if_neg hne, hlog]; ring
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hpos.ne']

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have heq : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
      funext n; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_shannonEntropy_of_coord {β : Type*} [Fintype β]
    (seq : ℕ → ProbDist β) (lim : ProbDist β)
    (hseq : ∀ b, Filter.Tendsto (fun k => (seq k).pmf b) Filter.atTop (nhds (lim.pmf b))) :
    Filter.Tendsto (fun k => shannonEntropy (seq k)) Filter.atTop (nhds (shannonEntropy lim)) := by
  have hcont_xlogx : Continuous (fun r : ℝ => if r = 0 then 0 else r * log2 r) := by
    have hmul : Continuous (fun r : ℝ => r * Real.log r / Real.log 2) :=
      Real.continuous_mul_log.div_const (Real.log 2)
    refine hmul.congr fun r => ?_
    by_cases hr : r = 0
    · simp [hr]
    · simp [hr, log2, mul_div_assoc]
  have h1 : (fun k => shannonEntropy (seq k)) = fun k => -(∑ b : β, if (seq k).pmf b = 0 then 0 else (seq k).pmf b * log2 ((seq k).pmf b)) := by
    funext k; exact shannonEntropy_eq_neg_ite_zero' (seq k)
  rw [h1, shannonEntropy_eq_neg_ite_zero' lim]
  exact (tendsto_sum_finset Finset.univ _ _ fun b _ => hcont_xlogx.continuousAt.tendsto.comp (hseq b)).neg

/-! ### 4-Type Functional `Ψ(Q)` and Exact 4-to-2 Sinkhorn Reduction -/

/-- The 4-type simultaneous-shift exponent functional:
    `Ψ(Q) = -log₂(|X| |Y|) + (H(Q.fst) + H(Q.snd) - H(Q)) - (1/2) E_Q[log₂ P(X, Y)] - (1/2) E_Q[log₂ P(X̃, Ỹ)]`. -/
noncomputable def psi4 (P : ProbDist (X × Y)) (Q : ProbDist ((X × X) × (Y × Y))) : ℝ :=
  -log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) +
  (shannonEntropy Q.fst + shannonEntropy Q.snd - shannonEntropy Q) -
  (1 / 2 : ℝ) * (∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.1, t.2.1))) -
  (1 / 2 : ℝ) * (∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.2, t.2.2)))

/-- First pair marginal `Q₁ = Q_{X, Y}` of a 4-distribution `Q` on `(X × X) × (Y × Y)`. -/
noncomputable def marg1 (Q : ProbDist ((X × X) × (Y × Y))) : ProbDist (X × Y) :=
  Q.map (fun t => (t.1.1, t.2.1))

/-- Second pair marginal `Q₂ = Q_{X̃, Ỹ}` of a 4-distribution `Q` on `(X × X) × (Y × Y)`. -/
noncomputable def marg2 (Q : ProbDist ((X × X) × (Y × Y))) : ProbDist (X × Y) :=
  Q.map (fun t => (t.1.2, t.2.2))

/-- Entropy subadditivity for 4-distributions: `H(Q) ≤ H(Q₁) + H(Q₂)`. -/
lemma shannonEntropy_le_marg1_add_marg2 (Q : ProbDist ((X × X) × (Y × Y))) :
    shannonEntropy Q ≤ shannonEntropy (marg1 Q) + shannonEntropy (marg2 Q) := by
  let e : ((X × X) × (Y × Y)) ≃ ((X × Y) × (X × Y)) :=
    { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
      invFun := fun s => ((s.1.1, s.2.1), (s.1.2, s.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let Q' : ProbDist ((X × Y) × (X × Y)) := Q.map e
  have hQ'_fst : Q'.fst = marg1 Q := by
    apply probDist_eq_of_pmf_eq'; rintro ⟨px, py⟩; dsimp [ProbDist.fst, marg1, Q']
    simp_rw [probDist_map_pmf]
    have h1 : ∀ q : X × Y, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => e t = ((px, py), q)), Q.pmf t =
        Q.pmf (e.symm ((px, py), q)) := fun q => by
      have hfilt : (Finset.univ.filter fun t : (X × X) × (Y × Y) => e t = ((px, py), q)) = {e.symm ((px, py), q)} := by
        ext t; simp [Equiv.apply_eq_iff_eq_symm_apply]
      rw [hfilt, Finset.sum_singleton]
    have h2 : ∑ q : X × Y, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => e t = ((px, py), q)), Q.pmf t =
        ∑ q : X × Y, Q.pmf (e.symm ((px, py), q)) :=
      Finset.sum_congr rfl fun q _ => h1 q
    rw [h2]
    -- Biject `q : X × Y` with `{t | (t.1.1, t.2.1) = (px, py)}` via `e.symm ((px, py), q)`
    symm
    refine Finset.sum_bij (fun t _ => (t.1.2, t.2.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ h
      have h1' := (Finset.mem_filter.mp ht₁).2
      have h2' := (Finset.mem_filter.mp ht₂).2
      rcases t₁ with ⟨⟨x₁, x₁'⟩, ⟨y₁, y₁'⟩⟩
      rcases t₂ with ⟨⟨x₂, x₂'⟩, ⟨y₂, y₂'⟩⟩
      simp only [Prod.mk.injEq] at h1' h2' h
      ext <;> simp [h1'.1, h1'.2, h2'.1, h2'.2, h.1, h.2]
    · intro q _
      refine ⟨e.symm ((px, py), q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro t ht
      have h1' := (Finset.mem_filter.mp ht).2
      rcases t with ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
      simp only [Prod.mk.injEq] at h1'
      dsimp [e]; rw [← h1'.1, ← h1'.2]
  have hQ'_snd : Q'.snd = marg2 Q := by
    apply probDist_eq_of_pmf_eq'; rintro ⟨qx, qy⟩; dsimp [ProbDist.snd, marg2, Q']
    simp_rw [probDist_map_pmf]
    have h1 : ∀ p : X × Y, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => e t = (p, (qx, qy))), Q.pmf t =
        Q.pmf (e.symm (p, (qx, qy))) := fun p => by
      have hfilt : (Finset.univ.filter fun t : (X × X) × (Y × Y) => e t = (p, (qx, qy))) = {e.symm (p, (qx, qy))} := by
        ext t; simp [Equiv.apply_eq_iff_eq_symm_apply]
      rw [hfilt, Finset.sum_singleton]
    have h2 : ∑ p : X × Y, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => e t = (p, (qx, qy))), Q.pmf t =
        ∑ p : X × Y, Q.pmf (e.symm (p, (qx, qy))) :=
      Finset.sum_congr rfl fun p _ => h1 p
    rw [h2]
    symm
    refine Finset.sum_bij (fun t _ => (t.1.1, t.2.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ h
      have h1' := (Finset.mem_filter.mp ht₁).2
      have h2' := (Finset.mem_filter.mp ht₂).2
      rcases t₁ with ⟨⟨x₁, x₁'⟩, ⟨y₁, y₁'⟩⟩
      rcases t₂ with ⟨⟨x₂, x₂'⟩, ⟨y₂, y₂'⟩⟩
      simp only [Prod.mk.injEq] at h1' h2' h
      ext <;> simp [h1'.1, h1'.2, h2'.1, h2'.2, h.1, h.2]
    · intro p _
      refine ⟨e.symm (p, (qx, qy)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro t ht
      have h1' := (Finset.mem_filter.mp ht).2
      rcases t with ⟨⟨x, x'⟩, ⟨y, y'⟩⟩
      simp only [Prod.mk.injEq] at h1'
      dsimp [e]; rw [← h1'.1, ← h1'.2]
  have hQ'_ent : shannonEntropy Q' = shannonEntropy Q := by
    unfold shannonEntropy
    refine Fintype.sum_equiv e.symm _ _ fun s => ?_
    have hpmf : Q'.pmf s = Q.pmf (e.symm s) := by
      dsimp [Q']; rw [probDist_map_pmf]
      have hfilt : (Finset.univ.filter fun t : (X × X) × (Y × Y) => e t = s) = {e.symm s} := by
        ext t; simp [Equiv.apply_eq_iff_eq_symm_apply]
      rw [hfilt, Finset.sum_singleton]
    rw [hpmf]
  have hmi_nn : 0 ≤ mutualInfo Q' := mutualInfo_nonneg Q'
  unfold mutualInfo at hmi_nn
  rw [hQ'_fst, hQ'_snd, hQ'_ent] at hmi_nn
  linarith

/-- Exact 4-to-2 Sinkhorn reduction: whenever `Q.fst = U_{X×X}` and `Q.snd = U_{Y×Y}`,
    `E12Star P ≤ psi4 P Q`. -/
lemma sinkhorn_4to2_exact [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y))
    (Q : ProbDist ((X × X) × (Y × Y)))
    (hfst : Q.fst = ProbDist.uniform) (hsnd : Q.snd = ProbDist.uniform) :
    E12Star P ≤ psi4 P Q := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Marginals of `Q₁ = marg1 Q` and `Q₂ = marg2 Q` are `U_X` and `U_Y`
  have hm1_fst : (marg1 Q).fst = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq'; intro x
    have h1 : (marg1 Q).fst.pmf x = ∑ x' : X, Q.fst.pmf (x, x') := by
      dsimp [ProbDist.fst, marg1]; simp_rw [probDist_map_pmf]
      have hlhs : ∑ y : Y, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => (t.1.1, t.2.1) = (x, y)), Q.pmf t =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.1.1 = x), Q.pmf t := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext t; simp [Prod.mk.injEq]
        · intro y₁ _ y₂ _ hne; exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
            hne ((congrArg Prod.snd (Finset.mem_filter.mp ht1).2).symm.trans (congrArg Prod.snd (Finset.mem_filter.mp ht2).2))
      have hrhs : ∑ x' : X, ∑ yz : Y × Y, Q.pmf ((x, x'), yz) =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.1.1 = x), Q.pmf t := by
        rw [← Fintype.sum_prod_type (f := fun p : X × (Y × Y) => Q.pmf ((x, p.1), p.2))]
        symm
        refine Finset.sum_bij (fun t _ => (t.1.2, t.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ h
          have h1'' := (Finset.mem_filter.mp ht₁).2; have h2'' := (Finset.mem_filter.mp ht₂).2
          rcases t₁ with ⟨⟨a₁, b₁⟩, yz₁⟩; rcases t₂ with ⟨⟨a₂, b₂⟩, yz₂⟩
          dsimp at h1'' h2''; simp only [Prod.mk.injEq] at h
          ext <;> simp [h1'', h2'', h.1, h.2]
        · intro ⟨x', yz⟩ _; exact ⟨((x, x'), yz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro t ht; rcases t with ⟨⟨a, b⟩, yz⟩; have := (Finset.mem_filter.mp ht).2; dsimp at this ⊢; rw [this]
      rw [hlhs, ← hrhs]
    rw [h1, hfst]
    dsimp [ProbDist.uniform]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
    field_simp [hXpos.ne']
  have hm1_snd : (marg1 Q).snd = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq'; intro y
    have h1 : (marg1 Q).snd.pmf y = ∑ y' : Y, Q.snd.pmf (y, y') := by
      dsimp [ProbDist.snd, marg1]; simp_rw [probDist_map_pmf]
      have hlhs : ∑ x : X, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => (t.1.1, t.2.1) = (x, y)), Q.pmf t =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.2.1 = y), Q.pmf t := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext t; simp [Prod.mk.injEq]
        · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
            hne ((congrArg Prod.fst (Finset.mem_filter.mp ht1).2).symm.trans (congrArg Prod.fst (Finset.mem_filter.mp ht2).2))
      have hrhs : ∑ y' : Y, ∑ xx : X × X, Q.pmf (xx, (y, y')) =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.2.1 = y), Q.pmf t := by
        rw [← Fintype.sum_prod_type (f := fun p : Y × (X × X) => Q.pmf (p.2, (y, p.1)))]
        symm
        refine Finset.sum_bij (fun t _ => (t.2.2, t.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ h
          have h1'' := (Finset.mem_filter.mp ht₁).2; have h2'' := (Finset.mem_filter.mp ht₂).2
          rcases t₁ with ⟨xx₁, ⟨c₁, d₁⟩⟩; rcases t₂ with ⟨xx₂, ⟨c₂, d₂⟩⟩
          dsimp at h1'' h2''; simp only [Prod.mk.injEq] at h
          ext <;> simp [h1'', h2'', h.1, h.2]
        · intro ⟨y', xx⟩ _; exact ⟨(xx, (y, y')), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro t ht; rcases t with ⟨xx, ⟨c, d⟩⟩; have := (Finset.mem_filter.mp ht).2; dsimp at this ⊢; rw [this]
      rw [hlhs, ← hrhs]
    rw [h1, hsnd]
    dsimp [ProbDist.uniform]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
    field_simp [hYpos.ne']
  have hm2_fst : (marg2 Q).fst = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq'; intro x'
    have h1 : (marg2 Q).fst.pmf x' = ∑ x : X, Q.fst.pmf (x, x') := by
      dsimp [ProbDist.fst, marg2]; simp_rw [probDist_map_pmf]
      have hlhs : ∑ y' : Y, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => (t.1.2, t.2.2) = (x', y')), Q.pmf t =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.1.2 = x'), Q.pmf t := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext t; simp [Prod.mk.injEq]
        · intro y₁ _ y₂ _ hne; exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
            hne ((congrArg Prod.snd (Finset.mem_filter.mp ht1).2).symm.trans (congrArg Prod.snd (Finset.mem_filter.mp ht2).2))
      have hrhs : ∑ x : X, ∑ yz : Y × Y, Q.pmf ((x, x'), yz) =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.1.2 = x'), Q.pmf t := by
        rw [← Fintype.sum_prod_type (f := fun p : X × (Y × Y) => Q.pmf ((p.1, x'), p.2))]
        symm
        refine Finset.sum_bij (fun t _ => (t.1.1, t.2)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ h
          have h1'' := (Finset.mem_filter.mp ht₁).2; have h2'' := (Finset.mem_filter.mp ht₂).2
          rcases t₁ with ⟨⟨a₁, b₁⟩, yz₁⟩; rcases t₂ with ⟨⟨a₂, b₂⟩, yz₂⟩
          dsimp at h1'' h2''; simp only [Prod.mk.injEq] at h
          ext <;> simp [h1'', h2'', h.1, h.2]
        · intro ⟨x, yz⟩ _; exact ⟨((x, x'), yz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro t ht; rcases t with ⟨⟨a, b⟩, yz⟩; have := (Finset.mem_filter.mp ht).2; dsimp at this ⊢; rw [this]
      rw [hlhs, ← hrhs]
    rw [h1, hfst]
    dsimp [ProbDist.uniform]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
    field_simp [hXpos.ne']
  have hm2_snd : (marg2 Q).snd = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq'; intro y'
    have h1 : (marg2 Q).snd.pmf y' = ∑ y : Y, Q.snd.pmf (y, y') := by
      dsimp [ProbDist.snd, marg2]; simp_rw [probDist_map_pmf]
      have hlhs : ∑ x' : X, ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => (t.1.2, t.2.2) = (x', y')), Q.pmf t =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.2.2 = y'), Q.pmf t := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext t; simp [Prod.mk.injEq]
        · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun t ht1 ht2 =>
            hne ((congrArg Prod.fst (Finset.mem_filter.mp ht1).2).symm.trans (congrArg Prod.fst (Finset.mem_filter.mp ht2).2))
      have hrhs : ∑ y : Y, ∑ xx : X × X, Q.pmf (xx, (y, y')) =
          ∑ t ∈ Finset.univ.filter (fun t : (X × X) × (Y × Y) => t.2.2 = y'), Q.pmf t := by
        rw [← Fintype.sum_prod_type (f := fun p : Y × (X × X) => Q.pmf (p.2, (p.1, y')))]
        symm
        refine Finset.sum_bij (fun t _ => (t.2.1, t.1)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ h
          have h1'' := (Finset.mem_filter.mp ht₁).2; have h2'' := (Finset.mem_filter.mp ht₂).2
          rcases t₁ with ⟨xx₁, ⟨c₁, d₁⟩⟩; rcases t₂ with ⟨xx₂, ⟨c₂, d₂⟩⟩
          dsimp at h1'' h2''; simp only [Prod.mk.injEq] at h
          ext <;> simp [h1'', h2'', h.1, h.2]
        · intro ⟨y, xx⟩ _; exact ⟨(xx, (y, y')), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro t ht; rcases t with ⟨xx, ⟨c, d⟩⟩; have := (Finset.mem_filter.mp ht).2; dsimp at this ⊢; rw [this]
      rw [hlhs, ← hrhs]
    rw [h1, hsnd]
    dsimp [ProbDist.uniform]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
    field_simp [hYpos.ne']
  -- Expectations of `log₂ P` match `marg1 Q` and `marg2 Q`
  have hE1 : ∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.1, t.2.1)) =
      ∑ p : X × Y, (marg1 Q).pmf p * log2 (P.pmf p) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ((X × X) × (Y × Y))))
      (t := (Finset.univ : Finset (X × Y))) (g := fun t => (t.1.1, t.2.1)) (fun _ _ => Finset.mem_univ _)
      (fun t => Q.pmf t * log2 (P.pmf (t.1.1, t.2.1)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [marg1]; rw [probDist_map_pmf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by
      have hp : (t.1.1, t.2.1) = p := (Finset.mem_filter.mp ht).2
      rw [hp]
  have hE2 : ∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.2, t.2.2)) =
      ∑ p : X × Y, (marg2 Q).pmf p * log2 (P.pmf p) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ((X × X) × (Y × Y))))
      (t := (Finset.univ : Finset (X × Y))) (g := fun t => (t.1.2, t.2.2)) (fun _ _ => Finset.mem_univ _)
      (fun t => Q.pmf t * log2 (P.pmf (t.1.2, t.2.2)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [marg2]; rw [probDist_map_pmf, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t ht => by
      have hp : (t.1.2, t.2.2) = p := (Finset.mem_filter.mp ht).2
      rw [hp]
  -- Helper: for any `R` with uniform marginals, `I(R) + D(R ‖ P) = log₂(|X| |Y|) - 2 H(R) - E_R[log₂ P]`
  have hID_eq : ∀ R : ProbDist (X × Y), R.fst = ProbDist.uniform → R.snd = ProbDist.uniform →
      mutualInfo R + klDivergence R P =
        log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - 2 * shannonEntropy R -
        ∑ p : X × Y, R.pmf p * log2 (P.pmf p) := fun R hRf hRs => by
    have hmi : mutualInfo R = log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) - shannonEntropy R := by
      unfold mutualInfo; rw [hRf, hRs, shannonEntropy_uniform_eq, shannonEntropy_uniform_eq, log2_mul hXpos hYpos]
    have hkl : klDivergence R P = -shannonEntropy R - ∑ p : X × Y, R.pmf p * log2 (P.pmf p) := by
      rw [klDivergence_eq_ite_zero', shannonEntropy_eq_neg_ite_zero']
      have hterm : ∀ p : X × Y,
          (if R.pmf p = 0 then 0 else R.pmf p * log2 (R.pmf p / P.pmf p)) =
          (if R.pmf p = 0 then 0 else R.pmf p * log2 (R.pmf p)) - R.pmf p * log2 (P.pmf p) := fun p => by
        by_cases hp : R.pmf p = 0
        · simp [hp]
        · have hp_pos : 0 < R.pmf p := lt_of_le_of_ne (R.nonneg p) (Ne.symm hp)
          rw [if_neg hp, if_neg hp, log2_div hp_pos (hpos p.1 p.2)]; ring
      rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib]; ring
    linarith
  -- Uniform entropies `H(Q.fst) = 2 log₂|X|`, `H(Q.snd) = 2 log₂|Y|`
  have hHfst : shannonEntropy Q.fst = 2 * log2 (Fintype.card X : ℝ) := by
    rw [hfst, shannonEntropy_uniform_eq, Fintype.card_prod, Nat.cast_mul, log2_mul hXpos hXpos]; ring
  have hHsnd : shannonEntropy Q.snd = 2 * log2 (Fintype.card Y : ℝ) := by
    rw [hsnd, shannonEntropy_uniform_eq, Fintype.card_prod, Nat.cast_mul, log2_mul hYpos hYpos]; ring
  have hsub := shannonEntropy_le_marg1_add_marg2 Q
  -- Both `marg1 Q` and `marg2 Q` are feasible in `E12Star P`
  have hbdd : BddBelow {v : ℝ | ∃ R : ProbDist (X × Y),
      R.fst = ProbDist.uniform ∧ R.snd = ProbDist.uniform ∧ v = mutualInfo R + klDivergence R P} :=
    ⟨0, by
      rintro _ ⟨R, _, _, rfl⟩
      exact add_nonneg (mutualInfo_nonneg R)
        (klDivergence_nonneg R P (fun p hp => absurd hp (hpos p.1 p.2).ne'))⟩
  have hE12_le1 : E12Star P ≤ mutualInfo (marg1 Q) + klDivergence (marg1 Q) P :=
    csInf_le hbdd ⟨marg1 Q, hm1_fst, hm1_snd, rfl⟩
  have hE12_le2 : E12Star P ≤ mutualInfo (marg2 Q) + klDivergence (marg2 Q) P :=
    csInf_le hbdd ⟨marg2 Q, hm2_fst, hm2_snd, rfl⟩
  unfold psi4
  rw [hHfst, hHsnd, hE1, hE2]
  have hID1 := hID_eq (marg1 Q) hm1_fst hm1_snd
  have hID2 := hID_eq (marg2 Q) hm2_fst hm2_snd
  have hlog_mul := log2_mul hXpos hYpos
  linarith

/-- Continuity + compactness perturbation of the 4-to-2 Sinkhorn bound:
    for every `γ > 0`, there exists `η > 0` such that every `Q : ProbDist ((X × X) × (Y × Y))`
    with `2 * tvDistance Q.fst U_{X×X} ≤ η` and `2 * tvDistance Q.snd U_{Y×Y} ≤ η`
    satisfies `E12Star P - γ ≤ psi4 P Q`. -/
lemma sinkhorn_4to2_near_uniform [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η > 0, ∀ Q : ProbDist ((X × X) × (Y × Y)),
      2 * tvDistance Q.fst ProbDist.uniform ≤ η →
      2 * tvDistance Q.snd ProbDist.uniform ≤ η →
      E12Star P - γ ≤ psi4 P Q := by
  by_contra hno; push Not at hno
  -- Extract a sequence `Q_k` with `tv ≤ 1 / (k + 1)` and `psi4 P (Q_k) < E12Star P - γ`
  choose Qk hQk_fst hQk_snd hQk_lt using fun k : ℕ =>
    hno (1 / ((k : ℝ) + 1)) (by positivity)
  -- Embed `ProbDist α` into the compact simplex `S = {f : α → ℝ | (∀ a, 0 ≤ f a) ∧ ∑ a, f a = 1}`
  let α := (X × X) × (Y × Y)
  let S : Set (α → ℝ) := {f | (∀ a, 0 ≤ f a ∧ f a ≤ 1) ∧ ∑ a : α, f a = 1}
  have hS_compact : IsCompact S := by
    have hbox : IsCompact {f : α → ℝ | ∀ a, f a ∈ Set.Icc (0 : ℝ) 1} := by
      simpa [Set.pi] using isCompact_univ_pi (fun _ : α => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    have hclosed : IsClosed {f : α → ℝ | ∑ a : α, f a = 1} :=
      isClosed_eq (continuous_sum_finset Finset.univ _ fun a _ => continuous_apply a) continuous_const
    exact hbox.inter_right hclosed
  have hmem : ∀ k : ℕ, (Qk k).pmf ∈ S := fun k =>
    ⟨fun a => ⟨(Qk k).nonneg a, pmf_le_one_aux (Qk k) a⟩, (Qk k).sum_one⟩
  obtain ⟨fStar, hfStar_mem, φ, hφ_mono, hφ_lim⟩ := hS_compact.tendsto_subseq hmem
  let QStar : ProbDist α :=
    { pmf := fStar
      nonneg := fun a => (hfStar_mem.1 a).1
      sum_one := hfStar_mem.2 }
  -- Coordinatewise convergence `(Qk (φ k)).pmf a → QStar.pmf a`
  have hcoord : ∀ a : α, Filter.Tendsto (fun k => (Qk (φ k)).pmf a) Filter.atTop (nhds (QStar.pmf a)) :=
    fun a => (continuous_apply a).continuousAt.tendsto.comp hφ_lim
  -- Marginals converge to `ProbDist.uniform`, so `QStar.fst = U` and `QStar.snd = U`
  have hfst_eq : QStar.fst = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq'; intro xx
    have ht1 : Filter.Tendsto (fun k => (Qk (φ k)).fst.pmf xx) Filter.atTop (nhds (QStar.fst.pmf xx)) := by
      unfold ProbDist.fst; exact tendsto_sum_finset Finset.univ _ _ fun yy _ => hcoord (xx, yy)
    have ht2 : Filter.Tendsto (fun k => (Qk (φ k)).fst.pmf xx) Filter.atTop (nhds ((ProbDist.uniform : ProbDist (X × X)).pmf xx)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have htv := hQk_fst (φ k)
      have hsingle : |(Qk (φ k)).fst.pmf xx - (ProbDist.uniform : ProbDist (X × X)).pmf xx| ≤
          2 * tvDistance (Qk (φ k)).fst ProbDist.uniform := by
        unfold tvDistance
        have := Finset.single_le_sum (f := fun p : X × X => |(Qk (φ k)).fst.pmf p - (ProbDist.uniform : ProbDist (X × X)).pmf p|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ xx)
        linarith
      have hk_ge : (K : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk (StrictMono.id_le hφ_mono k)
      have hlt : 1 / ((φ k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hε).mp hK
        nlinarith
      linarith
    exact tendsto_nhds_unique ht1 ht2
  have hsnd_eq : QStar.snd = ProbDist.uniform := by
    apply probDist_eq_of_pmf_eq'; intro yy
    have ht1 : Filter.Tendsto (fun k => (Qk (φ k)).snd.pmf yy) Filter.atTop (nhds (QStar.snd.pmf yy)) := by
      unfold ProbDist.snd; exact tendsto_sum_finset Finset.univ _ _ fun xx _ => hcoord (xx, yy)
    have ht2 : Filter.Tendsto (fun k => (Qk (φ k)).snd.pmf yy) Filter.atTop (nhds ((ProbDist.uniform : ProbDist (Y × Y)).pmf yy)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      have htv := hQk_snd (φ k)
      have hsingle : |(Qk (φ k)).snd.pmf yy - (ProbDist.uniform : ProbDist (Y × Y)).pmf yy| ≤
          2 * tvDistance (Qk (φ k)).snd ProbDist.uniform := by
        unfold tvDistance
        have := Finset.single_le_sum (f := fun p : Y × Y => |(Qk (φ k)).snd.pmf p - (ProbDist.uniform : ProbDist (Y × Y)).pmf p|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ yy)
        linarith
      have hk_ge : (K : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk (StrictMono.id_le hφ_mono k)
      have hlt : 1 / ((φ k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hε).mp hK
        nlinarith
      linarith
    exact tendsto_nhds_unique ht1 ht2
  -- Continuity of `x ↦ x * log₂ x` on `[0, ∞)` gives `psi4 P (Qk (φ k)) → psi4 P QStar`
  have hpsi_lim : Filter.Tendsto (fun k => psi4 P (Qk (φ k))) Filter.atTop (nhds (psi4 P QStar)) := by
    unfold psi4
    have h1 := tendsto_shannonEntropy_of_coord (fun k => (Qk (φ k)).fst) QStar.fst
      (fun xx => tendsto_sum_finset Finset.univ _ _ fun yy _ => hcoord (xx, yy))
    have h2 := tendsto_shannonEntropy_of_coord (fun k => (Qk (φ k)).snd) QStar.snd
      (fun yy => tendsto_sum_finset Finset.univ _ _ fun xx _ => hcoord (xx, yy))
    have h3 := tendsto_shannonEntropy_of_coord (fun k => Qk (φ k)) QStar hcoord
    have h4 : Filter.Tendsto (fun k => ∑ t : α, (Qk (φ k)).pmf t * log2 (P.pmf (t.1.1, t.2.1)))
        Filter.atTop (nhds (∑ t : α, QStar.pmf t * log2 (P.pmf (t.1.1, t.2.1)))) :=
      tendsto_sum_finset Finset.univ _ _ fun t _ => (hcoord t).mul_const _
    have h5 : Filter.Tendsto (fun k => ∑ t : α, (Qk (φ k)).pmf t * log2 (P.pmf (t.1.2, t.2.2)))
        Filter.atTop (nhds (∑ t : α, QStar.pmf t * log2 (P.pmf (t.1.2, t.2.2)))) :=
      tendsto_sum_finset Finset.univ _ _ fun t _ => (hcoord t).mul_const _
    exact ((tendsto_const_nhds.add ((h1.add h2).sub h3)).sub (h4.const_mul (1 / 2))).sub (h5.const_mul (1 / 2))
  have hlim_le : psi4 P QStar ≤ E12Star P - γ :=
    le_of_tendsto hpsi_lim (Filter.Eventually.of_forall fun k => (hQk_lt (φ k)).le)
  have hlim_ge : E12Star P ≤ psi4 P QStar := sinkhorn_4to2_exact P hpos QStar hfst_eq hsnd_eq
  linarith

/-! ### Single-Shell Balanced Good Encoder (`|A| = 1`) -/

/-- Exact KL–entropy identity for a pair type `T : ProbDist (α × α)` with both marginals equal to `Q`:
    `D(T ‖ Q × Q) = 2 H(Q) - H(T)`. -/
lemma klDivergence_prod_self {α : Type*} [Fintype α] [DecidableEq α]
    (Q : ProbDist α) (T : ProbDist (α × α))
    (hfst : T.fst = Q) (hsnd : T.snd = Q) :
    AbsCont T (ProbDist.prod Q Q) ∧
    klDivergence T (ProbDist.prod Q Q) = 2 * shannonEntropy Q - shannonEntropy T := by
  have hle1 : ∀ a b, T.pmf (a, b) ≤ Q.pmf a := fun a b => by
    rw [← hfst]; exact Finset.single_le_sum (f := fun b' => T.pmf (a, b')) (fun _ _ => T.nonneg _) (Finset.mem_univ b)
  have hle2 : ∀ a b, T.pmf (a, b) ≤ Q.pmf b := fun a b => by
    rw [← hsnd]; exact Finset.single_le_sum (f := fun a' => T.pmf (a', b)) (fun _ _ => T.nonneg _) (Finset.mem_univ a)
  have hac : AbsCont T (ProbDist.prod Q Q) := by
    rintro ⟨a, b⟩ hq
    dsimp [ProbDist.prod] at hq
    rcases mul_eq_zero.mp hq with h1 | h2
    · exact le_antisymm (h1 ▸ hle1 a b) (T.nonneg _)
    · exact le_antisymm (h2 ▸ hle2 a b) (T.nonneg _)
  refine ⟨hac, ?_⟩
  rw [klDivergence_eq_ite_zero', shannonEntropy_eq_neg_ite_zero' Q, shannonEntropy_eq_neg_ite_zero' T]
  dsimp [ProbDist.prod]
  have hterm : ∀ p : α × α,
      (if T.pmf p = 0 then 0 else T.pmf p * log2 (T.pmf p / (Q.pmf p.1 * Q.pmf p.2))) =
      (if T.pmf p = 0 then 0 else T.pmf p * log2 (T.pmf p)) -
      (if Q.pmf p.1 = 0 then 0 else T.pmf p * log2 (Q.pmf p.1)) -
      (if Q.pmf p.2 = 0 then 0 else T.pmf p * log2 (Q.pmf p.2)) := fun ⟨a, b⟩ => by
    by_cases ht : T.pmf (a, b) = 0
    · simp [ht]
    · have ht_pos : 0 < T.pmf (a, b) := lt_of_le_of_ne (T.nonneg _) (Ne.symm ht)
      have ha_pos : 0 < Q.pmf a := lt_of_lt_of_le ht_pos (hle1 a b)
      have hb_pos : 0 < Q.pmf b := lt_of_lt_of_le ht_pos (hle2 a b)
      simp only [if_neg ht, if_neg ha_pos.ne', if_neg hb_pos.ne']
      rw [log2_div ht_pos (mul_pos ha_pos hb_pos), log2_mul ha_pos hb_pos]; ring
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hS1 : (∑ p : α × α, if Q.pmf p.1 = 0 then 0 else T.pmf p * log2 (Q.pmf p.1)) =
      ∑ a : α, if Q.pmf a = 0 then 0 else Q.pmf a * log2 (Q.pmf a) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : Q.pmf a = 0
    · simp [ha]
    · simp only [if_neg ha, ← Finset.sum_mul]
      have : ∑ b : α, T.pmf (a, b) = Q.pmf a := by rw [← hfst]; rfl
      rw [this]
  have hS2 : (∑ p : α × α, if Q.pmf p.2 = 0 then 0 else T.pmf p * log2 (Q.pmf p.2)) =
      ∑ b : α, if Q.pmf b = 0 then 0 else Q.pmf b * log2 (Q.pmf b) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : Q.pmf b = 0
    · simp [hb]
    · simp only [if_neg hb, ← Finset.sum_mul]
      have : ∑ a : α, T.pmf (a, b) = Q.pmf b := by rw [← hsnd]; rfl
      rw [this]
  rw [hS1, hS2]; ring

set_option maxHeartbeats 1200000 in
/-- Single-shell (`|A| = 1`) balanced good encoder on a finite alphabet `α` (`2 ≤ |α|`):
    for `r > 0`, `δ > 0` with `r < min (δ^2 / (2 ln 2)) (log₂|α| / 4)`, for all sufficiently large `n`,
    there exists `f : (Fin n → α) → Fin M` (`M = max 1 ⌊2^{n (log₂|α| - r)}⌋`) whose bins have
    size at most `32 * (n + 1)^{|α| + 1} * 2^{n r}` and every distinct same-bin pair `(x, x')`
    satisfies `2 * tvDistance (empiricalType hn (x, x')) U_{α×α} ≤ δ + 4 * √r`. -/
lemma exists_single_shell_encoder {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hgap : r < δ ^ 2 / (2 * Real.log 2)) (hr_small : r < log2 (Fintype.card α : ℝ) / 4) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (hn : 0 < n),
      let R := log2 (Fintype.card α : ℝ) - r
      let M := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
      ∃ f : (Fin n → α) → Fin M,
        (∀ x : Fin n → α, ((Finset.univ.filter fun x' => f x' = f x).card : ℝ) ≤
          32 * ((n : ℝ) + 1) ^ (Fintype.card α + 1) * (2 : ℝ) ^ ((n : ℝ) * r)) ∧
        (∀ x x' : Fin n → α, x ≠ x' → f x = f x' →
          2 * tvDistance (empiricalType hn (fun i => (x i, x' i))) ProbDist.uniform ≤
            δ + 4 * Real.sqrt r) := by
  have hαpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hαge2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hln2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have hlogα_ge1 : (1 : ℝ) ≤ log2 (Fintype.card α : ℝ) := by
    rw [← log2_two]; exact log2_le_log2 two_pos hαge2
  set R := log2 (Fintype.card α : ℝ) - r
  have hR_ge : (3 / 4 : ℝ) ≤ R := by dsimp [R]; linarith
  -- Polynomial-vs-exponential helper
  have hpoly_exp : ∀ (D : ℕ) (c : ℝ), 0 < c →
      Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (-(n : ℝ) * c)) Filter.atTop (nhds 0) := by
    intro D c hc
    have ha : 0 < Real.log 2 * c := mul_pos hln2_pos hc
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp
      ((Filter.tendsto_id.const_mul_atTop ha).comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
    have hdiv := h1.div_const ((Real.log 2 * c) ^ D)
    rw [zero_div] at hdiv
    have hbase : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ D * Real.exp (-(Real.log 2 * c) * ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      refine hdiv.congr fun n => ?_
      dsimp [Function.comp]
      rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero D ha.ne'), neg_mul]
    have hmul := hbase.const_mul (Real.exp (Real.log 2 * c))
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    have hexp : (2 : ℝ) ^ (-(n : ℝ) * c) = Real.exp (Real.log 2 * c) * Real.exp (-(Real.log 2 * c) * ((n : ℝ) + 1)) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos two_pos]; congr 1; ring
    rw [hexp]; ring
  set D_big := Fintype.card α * Fintype.card α + 2 * Fintype.card α + 4
  set c_deg := δ ^ 2 / (2 * Real.log 2) - r
  have hc_deg_pos : 0 < c_deg := by dsimp [c_deg]; linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hpoly_exp (Fintype.card α + 2) r hr) (1 / 64) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hpoly_exp D_big c_deg hc_deg_pos) (1 / 64) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hpoly_exp (Fintype.card α + 2) R (by linarith)) (1 / 64) (by norm_num)
  refine ⟨max N₁ (max N₂ (max N₃ 10)), fun n hn hn_pos => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn10 : 10 ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hpoly1 : ((n : ℝ) + 1) ^ (Fintype.card α + 2) * (2 : ℝ) ^ (-(n : ℝ) * r) < 1 / 64 := by
    have := hN₁ n hn1; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hpoly2 : ((n : ℝ) + 1) ^ D_big * (2 : ℝ) ^ (-(n : ℝ) * c_deg) < 1 / 64 := by
    have := hN₂ n hn2; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hpoly3 : ((n : ℝ) + 1) ^ (Fintype.card α + 2) * (2 : ℝ) ^ (-(n : ℝ) * R) < 1 / 64 := by
    have := hN₃ n hn3; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  dsimp only
  set M := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have h2nR_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
    have hn10r : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  have hM_ge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ) := by
    have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := by
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R)); linarith
    have hle : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
    linarith
  set Tlo : Finset (ProbDist α) := (typesSet α hn_pos).filter fun Q => shannonEntropy Q ≤ log2 (Fintype.card α : ℝ) - 2 * r
  set Thi : Finset (ProbDist α) := (typesSet α hn_pos).filter fun Q => log2 (Fintype.card α : ℝ) - 2 * r < shannonEntropy Q
  set Xlo : Finset (Fin n → α) := Finset.univ.filter fun x => empiricalType hn_pos x ∈ Tlo
  have hXlo_le : Xlo.card ≤ M / 2 := by
    have hcard_r : (Xlo.card : ℝ) ≤ ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - 2 * r)) := by
      have hsub : Xlo ⊆ Tlo.biUnion (fun Q => typeClass hn_pos Q) := fun x hx =>
        Finset.mem_biUnion.mpr ⟨empiricalType hn_pos x, (Finset.mem_filter.mp hx).2, by simp [typeClass]⟩
      calc (Xlo.card : ℝ)
          ≤ ((Tlo.biUnion (fun Q => typeClass hn_pos Q)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ Q ∈ Tlo, ((typeClass hn_pos Q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _Q ∈ Tlo, (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - 2 * r)) :=
            Finset.sum_le_sum fun Q hQ => le_trans (typeClass_card_le hn_pos Q)
              (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hQ).2 hn_pos_r.le))
        _ = (Tlo.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - 2 * r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - 2 * r)) := by
            gcongr; exact_mod_cast le_trans (Finset.card_filter_le _ _) (card_typesSet_le α hn_pos)
    have h2n : (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - 2 * r)) =
        (2 : ℝ) ^ (-(n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * R) := by
      rw [← Real.rpow_add two_pos]; congr 1; dsimp [R]; ring
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hp : ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * r) < 1 / 64 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1 (by omega)) (by positivity)) hpoly1
    have hlt : (Xlo.card : ℝ) < (1 / 64 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) := by
      rw [h2n] at hcard_r
      calc (Xlo.card : ℝ) ≤ (((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * r)) * (2 : ℝ) ^ ((n : ℝ) * R) := by linarith
        _ < (1 / 64 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R) := mul_lt_mul_of_pos_right hp (by positivity)
    have hnat : 2 * Xlo.card ≤ M := by
      have : (2 * Xlo.card : ℝ) ≤ (M : ℝ) := by linarith
      exact_mod_cast this
    omega
  set B₁ := (M - M / 2) / ((n + 1) ^ (Fintype.card α))
  have hB1_ge : (2 : ℝ) ^ ((n : ℝ) * R) / (8 * ((n : ℝ) + 1) ^ (Fintype.card α)) ≤ (B₁ : ℝ) := by
    have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (Fintype.card α) := by positivity
    have hrem : (M : ℝ) / 2 ≤ ((M - M / 2 : ℕ) : ℝ) := by
      have hnat : M ≤ 2 * (M - M / 2) := by omega
      have h1 : (M : ℝ) ≤ 2 * ((M - M / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv_ge : (2 : ℝ) ^ ((n : ℝ) * R) / (4 * ((n : ℝ) + 1) ^ (Fintype.card α)) ≤
        ((M - M / 2 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ (Fintype.card α) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; nlinarith [hM_ge, hrem]
    have hB1_fl : ((M - M / 2 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ (Fintype.card α) - 1 < (B₁ : ℝ) := by
      have h1 : (M - M / 2) < (B₁ + 1) * ((n + 1) ^ (Fintype.card α)) := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ (M - M / 2) (Nat.pow_pos (Nat.succ_pos n))
      have h1r : ((M - M / 2 : ℕ) : ℝ) < ((B₁ : ℝ) + 1) * ((n : ℝ) + 1) ^ (Fintype.card α) := by exact_mod_cast h1
      have h2 := (div_lt_iff₀ hden_pos).mpr h1r
      linarith
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hp : ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * R) < 1 / 64 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1 (by omega)) (by positivity)) hpoly3
    have hmul := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R))
    rw [mul_assoc, ← Real.rpow_add two_pos, show -(n : ℝ) * R + (n : ℝ) * R = 0 by ring, Real.rpow_zero, mul_one] at hmul
    have hge8 : (8 : ℝ) * ((n : ℝ) + 1) ^ (Fintype.card α) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by linarith
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) / (8 * ((n : ℝ) + 1) ^ (Fintype.card α)) :=
      (one_le_div (by positivity)).mpr hge8
    have hdouble : (2 : ℝ) ^ ((n : ℝ) * R) / (4 * ((n : ℝ) + 1) ^ (Fintype.card α)) =
        2 * ((2 : ℝ) ^ ((n : ℝ) * R) / (8 * ((n : ℝ) + 1) ^ (Fintype.card α))) := by field_simp; ring
    linarith
  have hB1_ge4 : 4 ≤ B₁ := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hp : ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ (-(n : ℝ) * R) < 1 / 64 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1 (by omega)) (by positivity)) hpoly3
    have hmul := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R))
    rw [mul_assoc, ← Real.rpow_add two_pos, show -(n : ℝ) * R + (n : ℝ) * R = 0 by ring, Real.rpow_zero, mul_one] at hmul
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) / (8 * ((n : ℝ) + 1) ^ (Fintype.card α)) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact_mod_cast le_trans h4 hB1_ge
  -- Per-type coloring + balancing on each `Q ∈ Thi`
  have htype_col : ∀ Q ∈ Thi,
      ∃ col : (Fin n → α) → Fin B₁,
        (∀ b : Fin B₁, (((typeClass hn_pos Q).filter fun x => col x = b).card : ℝ) ≤
          32 * ((n : ℝ) + 1) ^ (Fintype.card α + 1) * (2 : ℝ) ^ ((n : ℝ) * r)) ∧
        (∀ x ∈ typeClass hn_pos Q, ∀ x' ∈ typeClass hn_pos Q,
          x ≠ x' → col x = col x' →
          2 * tvDistance (empiricalType hn_pos (fun i => (x i, x' i))) ProbDist.uniform ≤
            δ + 4 * Real.sqrt r) := by
    intro Q hQ
    have hQ_mem : Q ∈ typesSet α hn_pos := (Finset.mem_filter.mp hQ).1
    have hQ_ent : log2 (Fintype.card α : ℝ) - 2 * r < shannonEntropy Q := (Finset.mem_filter.mp hQ).2
    have hQ_le_log : shannonEntropy Q ≤ log2 (Fintype.card α : ℝ) := shannonEntropy_le_log2_card Q
    -- Pinsker: `2 * tvDistance Q U ≤ 2 * √r`
    have hQ_tv : 2 * tvDistance Q ProbDist.uniform ≤ 2 * Real.sqrt r := by
      have hkl : klDivergence Q (ProbDist.uniform : ProbDist α) = log2 (Fintype.card α : ℝ) - shannonEntropy Q := by
        rw [klDivergence_eq_ite_zero', shannonEntropy_eq_neg_ite_zero']
        dsimp [ProbDist.uniform]
        have hterm : ∀ a : α, (if Q.pmf a = 0 then 0 else Q.pmf a * log2 (Q.pmf a / (1 / (Fintype.card α : ℝ)))) =
            (if Q.pmf a = 0 then 0 else Q.pmf a * log2 (Q.pmf a)) + Q.pmf a * log2 (Fintype.card α : ℝ) := fun a => by
          by_cases ha : Q.pmf a = 0
          · simp [ha]
          · have ha_pos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm ha)
            rw [if_neg ha, if_neg ha, show Q.pmf a / (1 / (Fintype.card α : ℝ)) = Q.pmf a * (Fintype.card α : ℝ) by field_simp,
              log2_mul ha_pos hαpos]; ring
        rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]; ring
      have hpin := pinsker_inequality Q (ProbDist.uniform : ProbDist α) (fun a h => by
        dsimp [ProbDist.uniform] at h; exact absurd h (by positivity))
      rw [hkl] at hpin
      have hsq : (tvDistance Q ProbDist.uniform) ^ 2 ≤ (Real.sqrt r) ^ 2 := by
        rw [Real.sq_sqrt hr.le]; nlinarith [hln2_le1, hQ_ent]
      have hle := le_of_sq_le_sq hsq (Real.sqrt_nonneg r)
      linarith
    -- Conflict graph on `typeClass hn_pos Q`: `adj x x' ↔ x ≠ x' ∧ δ < 2 * tvDistance (emp (x, x')) (Q × Q)`
    let S := typeClass hn_pos Q
    let adj : (Fin n → α) → (Fin n → α) → Prop := fun x x' =>
      x ≠ x' ∧ δ < 2 * tvDistance (empiricalType hn_pos (fun i => (x i, x' i))) (ProbDist.prod Q Q)
    have hdeg_lt : ∀ x ∈ S, (S.filter fun x' => adj x x').card < B₁ / 2 := fun x hx => by
      have hxQ : empiricalType hn_pos x = Q := by simpa [S, typeClass] using hx
      set Tbad : Finset (ProbDist (α × α)) := (typesSet (α × α) hn_pos).filter fun T =>
        T.fst = Q ∧ T.snd = Q ∧ δ < 2 * tvDistance T (ProbDist.prod Q Q)
      have hsub : (S.filter fun x' => adj x x') ⊆
          Tbad.biUnion (fun T => Finset.univ.filter fun x' : Fin n → α =>
            empiricalType hn_pos (fun i => (x i, x' i)) = T) := by
        intro x' hx'
        have hx'S := (Finset.mem_filter.mp hx').1
        have hadj := (Finset.mem_filter.mp hx').2
        have hx'Q : empiricalType hn_pos x' = Q := by simpa [S, typeClass] using hx'S
        let T := empiricalType hn_pos (fun i => (x i, x' i))
        have hT_mem : T ∈ Tbad := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
           by rw [empiricalType_fst hn_pos x x', hxQ],
           by rw [empiricalType_snd hn_pos x x', hx'Q], hadj.2⟩
        exact Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hfib_le : ∀ T ∈ Tbad,
          ((Finset.univ.filter fun x' : Fin n → α => empiricalType hn_pos (fun i => (x i, x' i)) = T).card : ℝ) ≤
            ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - δ ^ 2 / (2 * Real.log 2))) := by
        intro T hT
        have hTp := (Finset.mem_filter.mp hT).2
        have hprod := card_typeClass_eq_mul_condFiber hn_pos T (x₀ := x) (by simpa [typeClass, hTp.1] using hxQ)
        rw [hTp.1] at hprod
        have hQpos : (0 : ℝ) < ((typeClass hn_pos Q).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
        have hdiv_eq : ((Finset.univ.filter fun x' : Fin n → α => empiricalType hn_pos (fun i => (x i, x' i)) = T).card : ℝ) =
            ((typeClass hn_pos T).card : ℝ) / ((typeClass hn_pos Q).card : ℝ) := by
          have hcr : ((typeClass hn_pos T).card : ℝ) = ((typeClass hn_pos Q).card : ℝ) *
              ((Finset.univ.filter fun x' : Fin n → α => empiricalType hn_pos (fun i => (x i, x' i)) = T).card : ℝ) := by
            exact_mod_cast hprod
          rw [hcr, mul_div_cancel_left₀ _ hQpos.ne']
        rw [hdiv_eq]
        obtain ⟨hac, hkl_eq⟩ := klDivergence_prod_self Q T hTp.1 hTp.2.1
        have hpin := pinsker_inequality T (ProbDist.prod Q Q) hac
        have hkl_ge : δ ^ 2 / (2 * Real.log 2) ≤ klDivergence T (ProbDist.prod Q Q) := by
          have htv_sq : (δ / 2) ^ 2 ≤ (tvDistance T (ProbDist.prod Q Q)) ^ 2 := by
            have hlt : δ / 2 < tvDistance T (ProbDist.prod Q Q) := by linarith [hTp.2.2]
            nlinarith [hδ]
          exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        have hHT : shannonEntropy T - shannonEntropy Q ≤ shannonEntropy Q - δ ^ 2 / (2 * Real.log 2) := by linarith
        calc ((typeClass hn_pos T).card : ℝ) / ((typeClass hn_pos Q).card : ℝ)
            ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy T) /
                ((((n : ℝ) + 1) ^ (Fintype.card α))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q)) :=
              div_le_div₀ (by positivity) (typeClass_card_le hn_pos T) (by positivity) (typeClass_card_ge hn_pos hQ_mem)
          _ = ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy T - shannonEntropy Q)) := by
              rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (((n : ℝ) + 1) ^ _), mul_div_assoc,
                ← Real.rpow_sub two_pos]; congr 2; ring
          _ ≤ ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - δ ^ 2 / (2 * Real.log 2))) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hHT hn_pos_r.le))
                (by positivity)
      have hdeg_r : ((S.filter fun x' => adj x x').card : ℝ) ≤
          ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α + Fintype.card α) *
            (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - δ ^ 2 / (2 * Real.log 2))) := by
        calc ((S.filter fun x' => adj x x').card : ℝ)
            ≤ ((Tbad.biUnion (fun T => Finset.univ.filter fun x' : Fin n → α =>
                  empiricalType hn_pos (fun i => (x i, x' i)) = T)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub
          _ ≤ ∑ T ∈ Tbad, ((Finset.univ.filter fun x' : Fin n → α =>
                empiricalType hn_pos (fun i => (x i, x' i)) = T).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _T ∈ Tbad, ((n : ℝ) + 1) ^ (Fintype.card α) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - δ ^ 2 / (2 * Real.log 2))) := Finset.sum_le_sum hfib_le
          _ = (Tbad.card : ℝ) * (((n : ℝ) + 1) ^ (Fintype.card α) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - δ ^ 2 / (2 * Real.log 2)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α) * (((n : ℝ) + 1) ^ (Fintype.card α) *
                (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - δ ^ 2 / (2 * Real.log 2)))) := by
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (by linarith [hQ_le_log]) hn_pos_r.le))
                (by positivity)) (by positivity) (by positivity)
              have h2 := card_typesSet_le (α × α) hn_pos
              rw [Fintype.card_prod] at h2
              exact_mod_cast le_trans (Finset.card_filter_le _ _) h2
          _ = _ := by rw [← mul_assoc, ← pow_add]
      have hlt_B1 : ((S.filter fun x' => adj x x').card : ℝ) < ((B₁ / 2 : ℕ) : ℝ) := by
        have hB12 : (B₁ : ℝ) / 4 ≤ ((B₁ / 2 : ℕ) : ℝ) := by
          have : B₁ ≤ 2 * (B₁ / 2) + 1 := by omega
          have h1 : (B₁ : ℝ) ≤ 2 * ((B₁ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          have h4 : (4 : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast hB1_ge4
          linarith
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have h32 : (32 : ℝ) * ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α + 2 * Fintype.card α) *
            (2 : ℝ) ^ (-(n : ℝ) * c_deg) < 1 := by
          have h1 : ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α + 2 * Fintype.card α) *
              (2 : ℝ) ^ (-(n : ℝ) * c_deg) < 1 / 64 :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1 (by dsimp [D_big]; omega)) (by positivity)) hpoly2
          linarith
        have hmul := mul_lt_mul_of_pos_right h32 (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R))
        rw [one_mul] at hmul
        have hdiv : ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α + Fintype.card α) *
            (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - δ ^ 2 / (2 * Real.log 2))) <
            (2 : ℝ) ^ ((n : ℝ) * R) / (32 * ((n : ℝ) + 1) ^ (Fintype.card α)) := by
          rw [lt_div_iff₀ (by positivity)]
          have hlhs : ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α + Fintype.card α) *
              (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card α : ℝ) - δ ^ 2 / (2 * Real.log 2))) *
              (32 * ((n : ℝ) + 1) ^ (Fintype.card α)) =
              32 * ((n : ℝ) + 1) ^ (Fintype.card α * Fintype.card α + 2 * Fintype.card α) *
              (2 : ℝ) ^ (-(n : ℝ) * c_deg) * (2 : ℝ) ^ ((n : ℝ) * R) := by
            rw [show Fintype.card α * Fintype.card α + 2 * Fintype.card α =
              (Fintype.card α * Fintype.card α + Fintype.card α) + Fintype.card α by omega,
              pow_add, mul_assoc _ ((2 : ℝ) ^ (-(n : ℝ) * c_deg)), ← Real.rpow_add two_pos]
            have : -(n : ℝ) * c_deg + (n : ℝ) * R = (n : ℝ) * (log2 (Fintype.card α : ℝ) - δ ^ 2 / (2 * Real.log 2)) := by
              dsimp [c_deg, R]; ring
            rw [this]; ring
          linarith
        have hB14 : (2 : ℝ) ^ ((n : ℝ) * R) / (32 * ((n : ℝ) + 1) ^ (Fintype.card α)) ≤ (B₁ : ℝ) / 4 := by
          have := div_le_div_of_nonneg_right hB1_ge (by norm_num : (0 : ℝ) ≤ 4)
          rw [div_div, show 8 * ((n : ℝ) + 1) ^ (Fintype.card α) * 4 = 32 * ((n : ℝ) + 1) ^ (Fintype.card α) by ring] at this
          exact this
        linarith
      exact_mod_cast hlt_B1
    -- Proper coloring + balanced refinement
    have hC_pos : 0 < B₁ / 2 := by omega
    have hadj_sym : ∀ u v : Fin n → α, adj u v → adj v u := by
      intro u v huv
      refine ⟨huv.1.symm, ?_⟩
      have htv_eq : tvDistance (empiricalType hn_pos (fun i => (v i, u i))) (ProbDist.prod Q Q) =
          tvDistance (empiricalType hn_pos (fun i => (u i, v i))) (ProbDist.prod Q Q) := by
        unfold tvDistance; congr 1
        let sw : α × α ≃ α × α := ⟨fun p => (p.2, p.1), fun p => (p.2, p.1), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
        refine Fintype.sum_equiv sw
          (fun p => |(empiricalType hn_pos (fun i => (v i, u i))).pmf p - (ProbDist.prod Q Q).pmf p|)
          (fun p => |(empiricalType hn_pos (fun i => (u i, v i))).pmf p - (ProbDist.prod Q Q).pmf p|)
          fun ⟨a, b⟩ => ?_
        have h1 : (empiricalType hn_pos (fun i => (v i, u i))).pmf (a, b) =
            (empiricalType hn_pos (fun i => (u i, v i))).pmf (b, a) := by
          dsimp [empiricalType, typeCount]; congr 1; congr 1
          exact Finset.card_bij (fun i _ => i)
            (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨hi.2, hi.1⟩)
            (fun _ _ _ _ h => h)
            (fun i hi => ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨hi.2, hi.1⟩, rfl⟩)
        have h2 : (ProbDist.prod Q Q).pmf (a, b) = (ProbDist.prod Q Q).pmf (b, a) := by
          dsimp [ProbDist.prod]; ring
        dsimp [sw]; rw [h1, h2]
      rw [htv_eq]; exact huv.2
    have hadj_irr : ∀ v : Fin n → α, ¬ adj v v := fun v h => h.1 rfl
    obtain ⟨col0, hcol0⟩ := exists_proper_coloring_of_maxDeg S adj (B₁ / 2) hC_pos hdeg_lt hadj_sym hadj_irr
    set S_cap := 2 * S.card / B₁ + 1
    obtain ⟨col1, hcol1_ref, hcol1_cap⟩ :=
      exists_balanced_refinement S hC_pos (by omega : 2 * (B₁ / 2) ≤ B₁) col0
    have hScap_le : (S_cap : ℝ) ≤ 32 * ((n : ℝ) + 1) ^ (Fintype.card α + 1) * (2 : ℝ) ^ ((n : ℝ) * r) := by
      have hS_le : (S.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card α : ℝ)) :=
        le_trans (typeClass_card_le hn_pos Q) (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hQ_le_log hn_pos_r.le))
      have hdiv_le : 2 * (S.card : ℝ) / (B₁ : ℝ) ≤ 16 * ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * r) := by
        calc 2 * (S.card : ℝ) / (B₁ : ℝ)
            ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card α : ℝ)) /
                ((2 : ℝ) ^ ((n : ℝ) * R) / (8 * ((n : ℝ) + 1) ^ (Fintype.card α))) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by norm_num)) (by positivity) hB1_ge
          _ = 16 * ((n : ℝ) + 1) ^ (Fintype.card α) * (2 : ℝ) ^ ((n : ℝ) * r) := by
              rw [div_div_eq_mul_div]
              have hexp : (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card α : ℝ)) / (2 : ℝ) ^ ((n : ℝ) * R) = (2 : ℝ) ^ ((n : ℝ) * r) := by
                rw [← Real.rpow_sub two_pos]; congr 1; dsimp [R]; ring
              rw [show 2 * (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card α : ℝ)) * (8 * ((n : ℝ) + 1) ^ (Fintype.card α)) /
                (2 : ℝ) ^ ((n : ℝ) * R) = 16 * ((n : ℝ) + 1) ^ (Fintype.card α) *
                ((2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card α : ℝ)) / (2 : ℝ) ^ ((n : ℝ) * R)) by ring, hexp]
      have hScap_r : (S_cap : ℝ) ≤ 2 * (S.card : ℝ) / (B₁ : ℝ) + 1 := by
        have h1 : ((2 * S.card / B₁ : ℕ) : ℝ) ≤ 2 * (S.card : ℝ) / (B₁ : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < B₁))]
          exact_mod_cast Nat.div_mul_le_self (2 * S.card) B₁
        dsimp [S_cap]; push_cast; linarith
      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (Fintype.card α) := one_le_pow₀ (by linarith)
      have hge2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := Real.one_le_rpow one_le_two (by positivity)
      have hpow_le : ((n : ℝ) + 1) ^ (Fintype.card α) ≤ ((n : ℝ) + 1) ^ (Fintype.card α + 1) :=
        pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
      nlinarith
    refine ⟨col1, fun b => le_trans (by exact_mod_cast hcol1_cap b) hScap_le, fun x hx x' hx' hne heq => ?_⟩
    have hnot_adj : 2 * tvDistance (empiricalType hn_pos (fun i => (x i, x' i))) (ProbDist.prod Q Q) ≤ δ := by
      by_contra hgt; push Not at hgt
      exact hcol0 x hx x' hx' ⟨hne, hgt⟩ (hcol1_ref x hx x' hx' heq)
    -- Triangle inequality: `2 tv(T, U×U) ≤ 2 tv(T, Q×Q) + 2 tv(Q×Q, U×U) ≤ δ + 4 tv(Q, U) ≤ δ + 4 √r`
    have hprod_tv : 2 * tvDistance (ProbDist.prod Q Q) (ProbDist.uniform : ProbDist (α × α)) ≤
        4 * tvDistance Q ProbDist.uniform := by
      dsimp [tvDistance, ProbDist.prod, ProbDist.uniform]
      rw [Fintype.sum_prod_type]
      have hUprod : (1 / (Fintype.card (α × α) : ℝ)) = (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card α : ℝ)) := by
        rw [Fintype.card_prod, Nat.cast_mul]; ring
      rw [hUprod]
      have htri : ∀ a b : α,
          |Q.pmf a * Q.pmf b - (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card α : ℝ))| ≤
            |Q.pmf a - 1 / (Fintype.card α : ℝ)| * Q.pmf b + (1 / (Fintype.card α : ℝ)) * |Q.pmf b - 1 / (Fintype.card α : ℝ)| := fun a b => by
        have hsplit : Q.pmf a * Q.pmf b - (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card α : ℝ)) =
            (Q.pmf a - 1 / (Fintype.card α : ℝ)) * Q.pmf b + (1 / (Fintype.card α : ℝ)) * (Q.pmf b - 1 / (Fintype.card α : ℝ)) := by ring
        rw [hsplit]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Q.nonneg b), abs_of_nonneg (div_nonneg zero_le_one hαpos.le)]
      have hsum : ∑ a : α, ∑ b : α, |Q.pmf a * Q.pmf b - (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card α : ℝ))| ≤
          2 * ∑ a : α, |Q.pmf a - 1 / (Fintype.card α : ℝ)| := by
        calc ∑ a : α, ∑ b : α, |Q.pmf a * Q.pmf b - (1 / (Fintype.card α : ℝ)) * (1 / (Fintype.card α : ℝ))|
            ≤ ∑ a : α, ∑ b : α, (|Q.pmf a - 1 / (Fintype.card α : ℝ)| * Q.pmf b +
                (1 / (Fintype.card α : ℝ)) * |Q.pmf b - 1 / (Fintype.card α : ℝ)|) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => htri a b
          _ = (∑ a : α, |Q.pmf a - 1 / (Fintype.card α : ℝ)|) * (∑ b : α, Q.pmf b) +
              (∑ _a : α, (1 / (Fintype.card α : ℝ))) * (∑ b : α, |Q.pmf b - 1 / (Fintype.card α : ℝ)|) := by
              calc ∑ a : α, ∑ b : α, (|Q.pmf a - 1 / (Fintype.card α : ℝ)| * Q.pmf b +
                    (1 / (Fintype.card α : ℝ)) * |Q.pmf b - 1 / (Fintype.card α : ℝ)|)
                  = ∑ a : α, ((∑ b : α, |Q.pmf a - 1 / (Fintype.card α : ℝ)| * Q.pmf b) +
                      (∑ b : α, (1 / (Fintype.card α : ℝ)) * |Q.pmf b - 1 / (Fintype.card α : ℝ)|)) := by
                    refine Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
                _ = (∑ a : α, |Q.pmf a - 1 / (Fintype.card α : ℝ)| * ∑ b : α, Q.pmf b) +
                    (∑ _a : α, (1 / (Fintype.card α : ℝ)) * ∑ b : α, |Q.pmf b - 1 / (Fintype.card α : ℝ)|) := by
                    rw [Finset.sum_add_distrib]; congr 1 <;> refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
                _ = (∑ a : α, |Q.pmf a - 1 / (Fintype.card α : ℝ)|) * (∑ b : α, Q.pmf b) +
                    (∑ _a : α, (1 / (Fintype.card α : ℝ))) * (∑ b : α, |Q.pmf b - 1 / (Fintype.card α : ℝ)|) := by
                    rw [← Finset.sum_mul, ← Finset.sum_mul]
          _ = 2 * ∑ a : α, |Q.pmf a - 1 / (Fintype.card α : ℝ)| := by
              rw [Q.sum_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hαpos.ne']; ring
      linarith
    have htri_tv : tvDistance (empiricalType hn_pos (fun i => (x i, x' i))) ProbDist.uniform ≤
        tvDistance (empiricalType hn_pos (fun i => (x i, x' i))) (ProbDist.prod Q Q) +
        tvDistance (ProbDist.prod Q Q) ProbDist.uniform := by
      unfold tvDistance
      have hsum : ∑ p : α × α, |(empiricalType hn_pos (fun i => (x i, x' i))).pmf p - (ProbDist.uniform : ProbDist (α × α)).pmf p| ≤
          (∑ p : α × α, |(empiricalType hn_pos (fun i => (x i, x' i))).pmf p - (ProbDist.prod Q Q).pmf p|) +
          (∑ p : α × α, |(ProbDist.prod Q Q).pmf p - (ProbDist.uniform : ProbDist (α × α)).pmf p|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p _ => abs_sub_le _ _ _
      linarith
    linarith
  -- Assemble global encoder `f : (Fin n → α) → Fin M`
  choose colQ hcolQ_cap hcolQ_tv using htype_col
  let eLo : Xlo ≃ Fin Xlo.card := Fintype.equivFinOfCardEq (Fintype.card_coe Xlo)
  let eThi : Thi ≃ Fin Thi.card := Fintype.equivFinOfCardEq (Fintype.card_coe Thi)
  have hThiB_le : Thi.card * B₁ ≤ M - M / 2 :=
    le_trans (Nat.mul_le_mul_right B₁ (le_trans (Finset.card_filter_le _ _) (card_typesSet_le α hn_pos)))
      (Nat.mul_div_le (M - M / 2) _)
  let f : (Fin n → α) → Fin M := fun x =>
    if hx : x ∈ Xlo then
      ⟨(eLo ⟨x, hx⟩).val, lt_of_lt_of_le (eLo ⟨x, hx⟩).isLt (le_trans hXlo_le (Nat.div_le_self M 2))⟩
    else
      have hQhi : empiricalType hn_pos x ∈ Thi := by
        have hmem : empiricalType hn_pos x ∈ typesSet α hn_pos := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        by_contra hle; push Not at hle
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
      let qIdx := eThi ⟨empiricalType hn_pos x, hQhi⟩
      let bIdx := colQ (empiricalType hn_pos x) hQhi x
      ⟨M / 2 + qIdx.val * B₁ + bIdx.val, by
        have h1 : qIdx.val * B₁ + bIdx.val < (qIdx.val + 1) * B₁ := by rw [add_mul, one_mul]; omega
        have h2 : (qIdx.val + 1) * B₁ ≤ Thi.card * B₁ := Nat.mul_le_mul_right B₁ qIdx.isLt
        omega⟩
  have hlo_sing : ∀ x ∈ Xlo, ∀ x' : Fin n → α, f x' = f x → x' = x := fun x hx x' hfeq => by
    dsimp only [f] at hfeq; rw [dif_pos hx] at hfeq
    by_cases hx' : x' ∈ Xlo
    · rw [dif_pos hx'] at hfeq
      have hv := congrArg Fin.val hfeq; dsimp only at hv
      exact congrArg Subtype.val (eLo.injective (Fin.ext hv))
    · rw [dif_neg hx'] at hfeq
      have hv := congrArg Fin.val hfeq; dsimp only at hv
      have hlt : (eLo ⟨x, hx⟩).val < M / 2 := lt_of_lt_of_le (eLo ⟨x, hx⟩).isLt hXlo_le
      omega
  refine ⟨f, fun x => ?_, fun x x' hne hfeq => ?_⟩
  · by_cases hx : x ∈ Xlo
    · have hsub : (Finset.univ.filter fun x' => f x' = f x) = {x} := by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hlo_sing x hx x', fun h => h ▸ rfl⟩
      rw [hsub, Finset.card_singleton, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (Fintype.card α + 1) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := Real.one_le_rpow one_le_two (by positivity)
      nlinarith
    · have hQhi : empiricalType hn_pos x ∈ Thi := by
        have hmem : empiricalType hn_pos x ∈ typesSet α hn_pos := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
        refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
        by_contra hle; push Not at hle
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
      set Q := empiricalType hn_pos x
      set b := colQ Q hQhi x
      have hsub : (Finset.univ.filter fun x' => f x' = f x) ⊆ (typeClass hn_pos Q).filter fun x' => colQ Q hQhi x' = b := by
        intro x' hx'
        have hfeq := (Finset.mem_filter.mp hx').2
        have hx'lo : x' ∉ Xlo := fun h => hx (hlo_sing x' h x hfeq.symm ▸ h)
        dsimp only [f] at hfeq; rw [dif_neg hx'lo, dif_neg hx] at hfeq
        have hv := congrArg Fin.val hfeq
        have hQ'hi : empiricalType hn_pos x' ∈ Thi := by
          have hmem : empiricalType hn_pos x' ∈ typesSet α hn_pos := Finset.mem_image.mpr ⟨x', Finset.mem_univ x', rfl⟩
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          by_contra hle; push Not at hle
          exact hx'lo (Finset.mem_filter.mpr ⟨Finset.mem_univ x', Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
        have hsub_eq : (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQ'hi x').val =
            (eThi ⟨Q, hQhi⟩).val * B₁ + b.val := by
          simp only [Fin.val_mk] at hv
          change M / 2 + (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQ'hi x').val =
                 M / 2 + (eThi ⟨Q, hQhi⟩).val * B₁ + b.val at hv
          omega
        have hQ_eq : empiricalType hn_pos x' = Q := by
          have hdiv : (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val = (eThi ⟨Q, hQhi⟩).val := by
            have h1 : ((eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQ'hi x').val) / B₁ =
                (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val := by
              rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (colQ _ _ _).isLt, add_zero]
            have h2 : ((eThi ⟨Q, hQhi⟩).val * B₁ + b.val) / B₁ = (eThi ⟨Q, hQhi⟩).val := by
              rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, add_zero]
            rw [← h1, hsub_eq, h2]
          exact congrArg Subtype.val (eThi.injective (Fin.ext hdiv))
        have hb_eq : colQ Q hQhi x' = b := Fin.ext (by
          have hmod := congrArg (· % B₁) hsub_eq
          rw [mul_comm _ B₁, Nat.mul_add_mod, Nat.mod_eq_of_lt (colQ _ _ _).isLt,
            mul_comm _ B₁, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt] at hmod
          have hcol_eq : ∀ (P₁ P₂ : ProbDist α) (h₁ : P₁ ∈ Thi) (h₂ : P₂ ∈ Thi), P₁ = P₂ →
              colQ P₁ h₁ x' = colQ P₂ h₂ x' := by rintro P₁ _ h₁ h₂ rfl; rfl
          rw [hcol_eq Q (empiricalType hn_pos x') hQhi hQ'hi hQ_eq.symm]; exact hmod)
        exact Finset.mem_filter.mpr ⟨by simpa [typeClass] using hQ_eq, hb_eq⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hcolQ_cap Q hQhi b)
  · have hxlo : x ∉ Xlo := fun h => hne (hlo_sing x h x' hfeq.symm).symm
    have hx'lo : x' ∉ Xlo := fun h => hne (hlo_sing x' h x hfeq)
    have hQhi : empiricalType hn_pos x ∈ Thi := by
      have hmem : empiricalType hn_pos x ∈ typesSet α hn_pos := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      by_contra hle; push Not at hle
      exact hxlo (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
    set Q := empiricalType hn_pos x
    dsimp only [f] at hfeq; rw [dif_neg hxlo, dif_neg hx'lo] at hfeq
    have hv := congrArg Fin.val hfeq
    have hQ'hi : empiricalType hn_pos x' ∈ Thi := by
      have hmem : empiricalType hn_pos x' ∈ typesSet α hn_pos := Finset.mem_image.mpr ⟨x', Finset.mem_univ x', rfl⟩
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      by_contra hle; push Not at hle
      exact hx'lo (Finset.mem_filter.mpr ⟨Finset.mem_univ x', Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
    have hsub_eq : (eThi ⟨Q, hQhi⟩).val * B₁ + (colQ Q hQhi x).val =
        (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQ'hi x').val := by
      change M / 2 + (eThi ⟨Q, hQhi⟩).val * B₁ + (colQ Q hQhi x).val =
             M / 2 + (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQ'hi x').val at hv
      omega
    have hQ_eq : empiricalType hn_pos x' = Q := by
      have hdiv : (eThi ⟨Q, hQhi⟩).val = (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val := by
        have h1 : ((eThi ⟨Q, hQhi⟩).val * B₁ + (colQ Q hQhi x).val) / B₁ = (eThi ⟨Q, hQhi⟩).val := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (colQ _ _ _).isLt, add_zero]
        have h2 : ((eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQ'hi x').val) / B₁ =
            (eThi ⟨empiricalType hn_pos x', hQ'hi⟩).val := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (colQ _ _ _).isLt, add_zero]
        rw [← h1, hsub_eq, h2]
      exact (congrArg Subtype.val (eThi.injective (Fin.ext hdiv))).symm
    have hb_eq : colQ Q hQhi x = colQ Q hQhi x' := Fin.ext (by
      have hmod := congrArg (· % B₁) hsub_eq
      rw [mul_comm _ B₁, Nat.mul_add_mod, Nat.mod_eq_of_lt (colQ _ _ _).isLt,
        mul_comm _ B₁, Nat.mul_add_mod, Nat.mod_eq_of_lt (colQ _ _ _).isLt] at hmod
      have hcol_eq : ∀ (P₁ P₂ : ProbDist α) (h₁ : P₁ ∈ Thi) (h₂ : P₂ ∈ Thi), P₁ = P₂ →
          colQ P₁ h₁ x' = colQ P₂ h₂ x' := by rintro P₁ _ h₁ h₂ rfl; rfl
      rw [hcol_eq Q (empiricalType hn_pos x') hQhi hQ'hi hQ_eq.symm]; exact hmod)
    exact hcolQ_tv Q hQhi x (by simp [typeClass, Q]) x' (by simpa [typeClass] using hQ_eq) hne hb_eq

/-! ### Uniform Permutation Orbit Lemma -/

/-- Averaging any function `F : (Fin n → α) → ℝ` over uniform permutations `π : Equiv.Perm (Fin n)`
    applied to a fixed `z₀ ∈ typeClass hn Q` equals the uniform average of `F` over `typeClass hn Q`. -/
lemma avg_perm_eq_avg_typeClass {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (z₀ : Fin n → α) (F : (Fin n → α) → ℝ) :
    ((typeClass hn (empiricalType hn z₀)).card : ℝ) * ∑ π : Equiv.Perm (Fin n), F (z₀ ∘ π) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ z ∈ typeClass hn (empiricalType hn z₀), F z := by
  set Q := empiricalType hn z₀
  set Stab : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => z₀ ∘ π = z₀
  -- Every `z ∈ typeClass hn Q` has fiber `{π | z₀ ∘ π = z}` of the exact same size `Stab.card`
  have hfib : ∀ z ∈ typeClass hn Q,
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => z₀ ∘ π = z).card = Stab.card := fun z hz => by
    have heq : empiricalType hn z = empiricalType hn z₀ := by simpa [typeClass, Q] using hz
    obtain ⟨τ, hτ⟩ := exists_perm_of_empiricalType_eq hn heq
    have hzτ : z₀ ∘ τ = z := funext hτ
    refine Finset.card_bij (fun π _ => π * τ⁻¹) ?_ ?_ ?_
    · intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : z₀ ∘ π = z := (Finset.mem_filter.mp hπ).2
      funext i; dsimp [Function.comp]
      have h2 := congrFun h1 (τ⁻¹ i)
      have h3 := congrFun hzτ (τ⁻¹ i)
      dsimp [Function.comp] at h2 h3
      rw [h2, ← h3, Equiv.apply_symm_apply]
    · intro π₁ _ π₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      have h1 : z₀ ∘ σ = z₀ := (Finset.mem_filter.mp hσ).2
      refine ⟨σ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right σ τ⟩
      funext i; dsimp [Function.comp]
      have h2 := congrFun h1 (τ i); dsimp [Function.comp] at h2
      rw [h2, hτ i]
  have hcard_prod : Fintype.card (Equiv.Perm (Fin n)) = (typeClass hn Q).card * Stab.card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) => z₀ ∘ π)
      (t := typeClass hn Q) (fun π _ => by simp [typeClass, Q, empiricalType_comp_perm hn z₀ π])]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hsum_perm : ∑ π : Equiv.Perm (Fin n), F (z₀ ∘ π) =
      (Stab.card : ℝ) * ∑ z ∈ typeClass hn Q, F z := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := typeClass hn Q)
      (g := fun π : Equiv.Perm (Fin n) => z₀ ∘ π)
      (fun π _ => by simp [typeClass, Q, empiricalType_comp_perm hn z₀ π]) (fun π => F (z₀ ∘ π))]
    have hinner : ∀ z ∈ typeClass hn Q,
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => z₀ ∘ π = z), F (z₀ ∘ π) =
          (Stab.card : ℝ) * F z := fun z hz => by
      rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]),
        Finset.sum_const, hfib z hz, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_perm, hcard_prod, Nat.cast_mul]; ring

/-! ### Theorem 3: General-Alphabet Corner Lower Bound & Exactness Corollaries -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 3 (General-Alphabet Corner Lower Bound):**
    For every strictly positive source `P : ProbDist (X × Y)` with `2 ≤ |X|` and `2 ≤ |Y|`,
    `min (E1Star P) (min (E2Star P) (E12Star P)) ≤ swCornerLimit P`. -/
theorem thm3_sinkhorn_lower_bound [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X) (hcardY : 2 ≤ Fintype.card Y) :
    min (E1Star P) (min (E2Star P) (E12Star P)) ≤ swCornerLimit P := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hXge2 : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcardX
  have hYge2 : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hcardY
  have hlogX_ge1 : (1 : ℝ) ≤ log2 (Fintype.card X : ℝ) := by rw [← log2_two]; exact log2_le_log2 two_pos hXge2
  have hlogY_ge1 : (1 : ℝ) ≤ log2 (Fintype.card Y : ℝ) := by rw [← log2_two]; exact log2_le_log2 two_pos hYge2
  set E_min := min (E1Star P) (min (E2Star P) (E12Star P))
  -- Maximum pairwise Bhattacharyya distances `C_X`, `C_Y`
  set C_X := (Finset.univ : Finset (X × X)).sup' Finset.univ_nonempty (fun p => sourceBhattDistX P p.1 p.2)
  set C_Y := (Finset.univ : Finset (Y × Y)).sup' Finset.univ_nonempty (fun p => sourceBhattDistX (swapDist P) p.1 p.2)
  set C_max := max (max C_X C_Y) 1
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Choose `η > 0` from `sinkhorn_4to2_near_uniform` for tolerance `ε / 4`
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ := sinkhorn_4to2_near_uniform P hpos (γ := ε / 4) (by linarith)
  set η := min η₀ (ε / (4 * C_max))
  have hη_pos : 0 < η := lt_min hη₀_pos (div_pos hε (by positivity))
  -- Choose `δ = η / 2` and `r > 0` small enough that `δ + 4 √r ≤ η`, `r < δ^2 / (2 ln 2)`, `r < 1/4`, `2 r < ε / 4`
  set δ := η / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set r := min (min (1 / 8 : ℝ) (ε / 16))
               (min ((η / 8) ^ 2) (δ ^ 2 / (4 * Real.log 2)))
  have hr_pos : 0 < r := lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (sq_pos_of_pos (by positivity)) (div_pos (sq_pos_of_pos hδ_pos) (by positivity [Real.log_pos one_lt_two])))
  have hgap : r < δ ^ 2 / (2 * Real.log 2) := by
    have h1 : r ≤ δ ^ 2 / (4 * Real.log 2) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos_d : 0 < δ ^ 2 / (4 * Real.log 2) := div_pos (sq_pos_of_pos hδ_pos) (by positivity [Real.log_pos one_lt_two])
    linarith [show δ ^ 2 / (2 * Real.log 2) = 2 * (δ ^ 2 / (4 * Real.log 2)) by ring]
  have hr_lt_X : r < log2 (Fintype.card X : ℝ) / 4 := by
    have : r ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hr_lt_Y : r < log2 (Fintype.card Y : ℝ) / 4 := by
    have : r ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have htv_bound : δ + 4 * Real.sqrt r ≤ η := by
    have h1 : Real.sqrt r ≤ η / 8 := by
      calc Real.sqrt r ≤ Real.sqrt ((η / 8) ^ 2) := Real.sqrt_le_sqrt (le_trans (min_le_right _ _) (min_le_left _ _))
        _ = η / 8 := Real.sqrt_sq (by positivity)
    dsimp [δ]; linarith
  have h2r_lt : 2 * r ≤ ε / 8 := by
    have : r ≤ ε / 16 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hCη_le : C_max * η ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * C_max) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left h1 hCmax_pos.le
    have h2 : C_max * (ε / (4 * C_max)) = ε / 4 := by field_simp [hCmax_pos.ne']
    linarith
  set R₁ := log2 (Fintype.card X : ℝ) - r
  set R₂ := log2 (Fintype.card Y : ℝ) - r
  have hR₁0 : 0 ≤ R₁ := by dsimp [R₁]; linarith
  have hR₂0 : 0 ≤ R₂ := by dsimp [R₂]; linarith
  have hR₁lt : R₁ < log2 (Fintype.card X : ℝ) := by dsimp [R₁]; linarith
  have hR₂lt : R₂ < log2 (Fintype.card Y : ℝ) := by dsimp [R₂]; linarith
  set E_tgt := E_min - ε / 2
  -- Show `E_tgt ≤ slepianWolfErrorExponent P R₁ R₂`
  have hE_exp : E_tgt ≤ slepianWolfErrorExponent P R₁ R₂ := by
    refine le_of_forall_pos_le_add fun γ hγ => ?_
    have hlt_sum : R₁ + R₂ < log2 (Fintype.card X : ℝ) + log2 (Fintype.card Y : ℝ) := by linarith
    have hge := slepianWolfErrorExponent_ge_of_eventually_le P hpos hR₁0 hR₂0 hlt_sum (by norm_num : (0 : ℝ) < 3) (E := E_tgt - γ) ?_
    · linarith
    obtain ⟨N_X, hNX⟩ := exists_single_shell_encoder (α := X) hcardX hr_pos hδ_pos hgap hr_lt_X
    obtain ⟨N_Y, hNY⟩ := exists_single_shell_encoder (α := Y) hcardY hr_pos hδ_pos hgap hr_lt_Y
    -- Polynomial-vs-exponential threshold for `γ`
    set D_tot := Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
                 Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y +
                 Fintype.card X + Fintype.card Y + 4
    have hpoly_g : Filter.Tendsto (fun n : ℕ => (1024 : ℝ) * ((n : ℝ) + 1) ^ D_tot * (2 : ℝ) ^ (-(n : ℝ) * γ))
        Filter.atTop (nhds 0) := by
      have ha : 0 < Real.log 2 * γ := mul_pos (Real.log_pos one_lt_two) hγ
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D_tot).comp
        ((Filter.tendsto_id.const_mul_atTop ha).comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
      have hdiv := h1.div_const ((Real.log 2 * γ) ^ D_tot)
      rw [zero_div] at hdiv
      have hbase : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ D_tot * Real.exp (-(Real.log 2 * γ) * ((n : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        refine hdiv.congr fun n => ?_
        dsimp [Function.comp]
        rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero D_tot ha.ne'), neg_mul]
      have hmul := hbase.const_mul (1024 * Real.exp (Real.log 2 * γ))
      rw [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      have hexp : (2 : ℝ) ^ (-(n : ℝ) * γ) = Real.exp (Real.log 2 * γ) * Real.exp (-(Real.log 2 * γ) * ((n : ℝ) + 1)) := by
        rw [← Real.exp_add, Real.rpow_def_of_pos two_pos]; congr 1; ring
      rw [hexp]; ring
    obtain ⟨N_g, hNg⟩ := Metric.tendsto_atTop.mp hpoly_g 1 zero_lt_one
    rw [Filter.eventually_atTop]
    refine ⟨max N_X (max N_Y (max N_g 1)), fun n hn => ?_⟩
    have hnX : N_X ≤ n := le_trans (le_max_left _ _) hn
    have hnY : N_Y ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnG : N_g ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn_pos : 0 < n := by omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hpg_le1 : (1024 : ℝ) * ((n : ℝ) + 1) ^ D_tot * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
      have := hNg n hnG; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
    set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    obtain ⟨f, hf_cap, hf_tv⟩ := hNX n hnX hn_pos
    obtain ⟨g, hg_cap, hg_tv⟩ := hNY n hnY hn_pos
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hM₂_pos : 0 < M₂ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁_pos⟩⟩
    haveI : Nonempty (Fin M₂) := ⟨⟨0, hM₂_pos⟩⟩
    set S₁ := 32 * ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ ((n : ℝ) * r)
    set S₂ := 32 * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) * (2 : ℝ) ^ ((n : ℝ) * r)
    -- Bound Type (i) sum (independent of `π`)
    have hT1_le : (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
        if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
      have hpair_x : ∀ x x' : Fin n → X, x' ≠ x → f x' = f x →
          ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) ≤
            (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) := fun x x' hne hfeq => by
        let Pxx := empiricalType hn_pos (fun i => (x i, x' i))
        have htv : 2 * tvDistance Pxx ProbDist.uniform ≤ η := le_trans (hf_tv x x' (Ne.symm hne) hfeq.symm) htv_bound
        have hsum_y : ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) =
            (2 : ℝ) ^ (-(n : ℝ) * ∑ p : X × X, Pxx.pmf p * sourceBhattDistX P p.1 p.2) := by
          have hprod_y : ∀ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) =
              ∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i)) := fun y => by
            unfold prodProb
            rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
          simp_rw [hprod_y]
          rw [(Fintype.prod_sum (fun i (yi : Y) => Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi)))).symm]
          have hterm_i : ∀ i : Fin n, (∑ yi : Y, Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi))) =
              (2 : ℝ) ^ (-sourceBhattDistX P (x i) (x' i)) := fun i => by
            unfold sourceBhattDistX bhattKernelX
            rw [neg_neg, two_rpow_log2 (Finset.sum_pos (fun yi _ => Real.sqrt_pos.mpr (mul_pos (hpos _ _) (hpos _ _))) Finset.univ_nonempty)]
          simp_rw [hterm_i, ← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
          congr 1; rw [neg_mul]; congr 1
          have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun i : Fin n => (x i, x' i)) (fun _ _ => Finset.mem_univ _) (fun i => sourceBhattDistX P (x i) (x' i))
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (x i, x' i) = p), sourceBhattDistX P (x i) (x' i) =
              ((Finset.univ.filter (fun i : Fin n => (x i, x' i) = p)).card : ℝ) * sourceBhattDistX P p.1 p.2 := by
            calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => (x i, x' i) = p), sourceBhattDistX P (x i) (x' i)
                = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => (x i, x' i) = p), sourceBhattDistX P p.1 p.2 :=
                  Finset.sum_congr rfl fun i hi => by
                    have hp := (Finset.mem_filter.mp hi).2
                    have hp1 : x i = p.1 := congrArg Prod.fst hp
                    have hp2 : x' i = p.2 := congrArg Prod.snd hp
                    rw [hp1, hp2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1]; dsimp [Pxx, empiricalType, typeCount]
          rw [← mul_assoc, mul_div_cancel₀ _ hn_pos_r.ne']
          congr 2; exact Finset.card_bij (fun i _ => i) (fun _ h => by simpa using h)
            (fun _ _ _ _ h => h) (fun i h => ⟨i, by simpa using h, rfl⟩)
        rw [hsum_y]; apply Real.rpow_le_rpow_of_exponent_le one_le_two
        have hdiff : sourceQuadFormX P ProbDist.uniform - ∑ p : X × X, Pxx.pmf p * sourceBhattDistX P p.1 p.2 ≤ C_max * η := by
          have hq_eq : sourceQuadFormX P ProbDist.uniform = ∑ p : X × X, (ProbDist.uniform : ProbDist (X × X)).pmf p * sourceBhattDistX P p.1 p.2 := by
            dsimp [sourceQuadFormX, ProbDist.uniform]; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.card_prod, Nat.cast_mul]; ring
          rw [hq_eq, ← Finset.sum_sub_distrib]
          calc ∑ p : X × X, ((ProbDist.uniform : ProbDist (X × X)).pmf p * sourceBhattDistX P p.1 p.2 - Pxx.pmf p * sourceBhattDistX P p.1 p.2)
              ≤ ∑ p : X × X, |Pxx.pmf p - (ProbDist.uniform : ProbDist (X × X)).pmf p| * C_max := by
                refine Finset.sum_le_sum fun p _ => ?_
                have hnn : 0 ≤ sourceBhattDistX P p.1 p.2 := by
                  unfold sourceBhattDistX bhattKernelX
                  have hpos_s : 0 < ∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi)) :=
                    Finset.sum_pos (fun yi _ => Real.sqrt_pos.mpr (mul_pos (hpos _ _) (hpos _ _))) Finset.univ_nonempty
                  have hle1 : ∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi)) ≤ 1 := by
                    calc ∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi))
                        ≤ ∑ yi : Y, (P.pmf (p.1, yi) + P.pmf (p.2, yi)) / 2 := Finset.sum_le_sum fun yi _ => by
                          have hsq : 0 ≤ (Real.sqrt (P.pmf (p.1, yi)) - Real.sqrt (P.pmf (p.2, yi))) ^ 2 := sq_nonneg _
                          rw [Real.sqrt_mul (P.nonneg _)]; nlinarith [Real.sq_sqrt (P.nonneg (p.1, yi)), Real.sq_sqrt (P.nonneg (p.2, yi))]
                      _ = (P.fst.pmf p.1 + P.fst.pmf p.2) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
                      _ ≤ 1 := by linarith [pmf_le_one_aux P.fst p.1, pmf_le_one_aux P.fst p.2]
                  have hlog_le : log2 (∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi))) ≤ 0 := by
                    unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos_s.le hle1) (Real.log_pos one_lt_two).le
                  linarith
                have hleC : sourceBhattDistX P p.1 p.2 ≤ C_max :=
                  le_trans (Finset.le_sup' (fun q : X × X => sourceBhattDistX P q.1 q.2) (Finset.mem_univ p))
                    (le_trans (le_max_left _ _) (le_max_left _ _))
                calc (ProbDist.uniform : ProbDist (X × X)).pmf p * sourceBhattDistX P p.1 p.2 - Pxx.pmf p * sourceBhattDistX P p.1 p.2
                    = ((ProbDist.uniform : ProbDist (X × X)).pmf p - Pxx.pmf p) * sourceBhattDistX P p.1 p.2 := by ring
                  _ ≤ |Pxx.pmf p - (ProbDist.uniform : ProbDist (X × X)).pmf p| * sourceBhattDistX P p.1 p.2 := by
                      rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn
                  _ ≤ |Pxx.pmf p - (ProbDist.uniform : ProbDist (X × X)).pmf p| * C_max :=
                      mul_le_mul_of_nonneg_left hleC (abs_nonneg _)
            _ = (2 * tvDistance Pxx ProbDist.uniform) * C_max := by unfold tvDistance; rw [← Finset.sum_mul]; ring
            _ ≤ η * C_max := mul_le_mul_of_nonneg_right htv hCmax_pos.le
            _ = C_max * η := mul_comm _ _
        nlinarith
      have hsum_le : (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0) ≤
          (Fintype.card X : ℝ) ^ n * S₁ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) := by
        calc _ ≤ ∑ x : Fin n → X, ∑ _x' ∈ Finset.univ.filter (fun x' => f x' = f x),
              (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' hx' => by
              split_ifs with hne
              · exact hpair_x x x' hne (Finset.mem_filter.mp hx').2
              · positivity
          _ ≤ ∑ _x : Fin n → X, S₁ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) :=
            Finset.sum_le_sum fun x _ => by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hf_cap x) (by positivity)
          _ = (Fintype.card X : ℝ) ^ n * S₁ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hXn : (Fintype.card X : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hXpos, ← Real.rpow_mul two_pos.le, mul_comm]
      have hE1_ge : E_tgt ≤ E1Star P - r - C_max * η := by
        have : E_min ≤ E1Star P := min_le_left _ _
        dsimp [E_tgt]; linarith
      have hpref : 32 * ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hpow : ((n : ℝ) + 1) ^ (Fintype.card X + 1) ≤ ((n : ℝ) + 1) ^ D_tot :=
          pow_le_pow_right₀ hge1 (by dsimp [D_tot]; omega)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * γ) by positivity]
      calc _ ≤ (Fintype.card X : ℝ) ^ n * S₁ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) := hsum_le
        _ = (32 * ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ (-(n : ℝ) * γ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (E1Star P - r - C_max * η - γ)) := by
            rw [hXn]; dsimp only [S₁, E1Star]
            have h1 : (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) *
                (32 * ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ ((n : ℝ) * r)) *
                (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η)) =
                (32 * ((n : ℝ) + 1) ^ (Fintype.card X + 1)) *
                (((2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * r)) *
                  (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX P ProbDist.uniform - C_max * η))) := by ring
            rw [h1, mul_assoc (32 * _)]
            congr 1
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
        _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
            refine mul_le_mul hpref (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity) zero_le_one
        _ = _ := one_mul _
    -- Bound Type (ii) sum (uniform in `π : Equiv.Perm (Fin n)` since `g (y ∘ π)` has the same pair-type properties!)
    have hT2_le : ∀ π : Equiv.Perm (Fin n),
        (∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => g (y' ∘ π) = g (y ∘ π)),
          if y' ≠ y then ∑ x : Fin n → X, Real.sqrt (prodProb P x y * prodProb P x y') else 0) ≤
          (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := fun π => by
      have hpair_y : ∀ y y' : Fin n → Y, y' ≠ y → g (y' ∘ π) = g (y ∘ π) →
          ∑ x : Fin n → X, Real.sqrt (prodProb P x y * prodProb P x y') ≤
            (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) := fun y y' hne hgeq => by
        let Pyy := empiricalType hn_pos (fun i => (y i, y' i))
        have hcomp_eq : Pyy = empiricalType hn_pos (fun i => ((y ∘ π) i, (y' ∘ π) i)) :=
          (empiricalType_comp_perm hn_pos (fun i => (y i, y' i)) π).symm
        have hne_π : y ∘ π ≠ y' ∘ π := fun h => hne (funext fun i => by
          have := congrFun h (π.symm i); simpa [Function.comp] using this.symm)
        have htv : 2 * tvDistance Pyy ProbDist.uniform ≤ η := by
          rw [hcomp_eq]; exact le_trans (hg_tv (y ∘ π) (y' ∘ π) hne_π hgeq.symm) htv_bound
        have hsum_x : ∑ x : Fin n → X, Real.sqrt (prodProb P x y * prodProb P x y') =
            (2 : ℝ) ^ (-(n : ℝ) * ∑ p : Y × Y, Pyy.pmf p * sourceBhattDistX (swapDist P) p.1 p.2) := by
          have hprod_x : ∀ x : Fin n → X, Real.sqrt (prodProb P x y * prodProb P x y') =
              ∏ i : Fin n, Real.sqrt ((swapDist P).pmf (y i, x i) * (swapDist P).pmf (y' i, x i)) := fun x => by
            unfold prodProb swapDist
            rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
          simp_rw [hprod_x]
          rw [(Fintype.prod_sum (fun i (xi : X) => Real.sqrt ((swapDist P).pmf (y i, xi) * (swapDist P).pmf (y' i, xi)))).symm]
          have hterm_i : ∀ i : Fin n, (∑ xi : X, Real.sqrt ((swapDist P).pmf (y i, xi) * (swapDist P).pmf (y' i, xi))) =
              (2 : ℝ) ^ (-sourceBhattDistX (swapDist P) (y i) (y' i)) := fun i => by
            unfold sourceBhattDistX bhattKernelX swapDist
            rw [neg_neg, two_rpow_log2 (Finset.sum_pos (fun xi _ => Real.sqrt_pos.mpr (mul_pos (hpos xi (y i)) (hpos xi (y' i)))) Finset.univ_nonempty)]
          simp_rw [hterm_i, ← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
          congr 1; rw [neg_mul]; congr 1
          have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun i : Fin n => (y i, y' i)) (fun _ _ => Finset.mem_univ _) (fun i => sourceBhattDistX (swapDist P) (y i) (y' i))
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (y i, y' i) = p), sourceBhattDistX (swapDist P) (y i) (y' i) =
              ((Finset.univ.filter (fun i : Fin n => (y i, y' i) = p)).card : ℝ) * sourceBhattDistX (swapDist P) p.1 p.2 := by
            calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => (y i, y' i) = p), sourceBhattDistX (swapDist P) (y i) (y' i)
                = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => (y i, y' i) = p), sourceBhattDistX (swapDist P) p.1 p.2 :=
                  Finset.sum_congr rfl fun i hi => by
                    have hp := (Finset.mem_filter.mp hi).2
                    have hp1 : y i = p.1 := congrArg Prod.fst hp
                    have hp2 : y' i = p.2 := congrArg Prod.snd hp
                    rw [hp1, hp2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1]; dsimp [Pyy, empiricalType, typeCount]
          rw [← mul_assoc, mul_div_cancel₀ _ hn_pos_r.ne']
          congr 2; exact Finset.card_bij (fun i _ => i) (fun _ h => by simpa using h)
            (fun _ _ _ _ h => h) (fun i h => ⟨i, by simpa using h, rfl⟩)
        rw [hsum_x]; apply Real.rpow_le_rpow_of_exponent_le one_le_two
        have hdiff : sourceQuadFormX (swapDist P) ProbDist.uniform - ∑ p : Y × Y, Pyy.pmf p * sourceBhattDistX (swapDist P) p.1 p.2 ≤ C_max * η := by
          have hq_eq : sourceQuadFormX (swapDist P) ProbDist.uniform =
              ∑ p : Y × Y, (ProbDist.uniform : ProbDist (Y × Y)).pmf p * sourceBhattDistX (swapDist P) p.1 p.2 := by
            dsimp [sourceQuadFormX, ProbDist.uniform]; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.card_prod, Nat.cast_mul]; ring
          rw [hq_eq, ← Finset.sum_sub_distrib]
          calc ∑ p : Y × Y, ((ProbDist.uniform : ProbDist (Y × Y)).pmf p * sourceBhattDistX (swapDist P) p.1 p.2 -
                Pyy.pmf p * sourceBhattDistX (swapDist P) p.1 p.2)
              ≤ ∑ p : Y × Y, |Pyy.pmf p - (ProbDist.uniform : ProbDist (Y × Y)).pmf p| * C_max := by
                refine Finset.sum_le_sum fun p _ => ?_
                have hnn : 0 ≤ sourceBhattDistX (swapDist P) p.1 p.2 := by
                  unfold sourceBhattDistX bhattKernelX
                  have hpos_s : 0 < ∑ xi : X, Real.sqrt ((swapDist P).pmf (p.1, xi) * (swapDist P).pmf (p.2, xi)) :=
                    Finset.sum_pos (fun xi _ => Real.sqrt_pos.mpr (mul_pos (hpos _ _) (hpos _ _))) Finset.univ_nonempty
                  have hle1 : ∑ xi : X, Real.sqrt ((swapDist P).pmf (p.1, xi) * (swapDist P).pmf (p.2, xi)) ≤ 1 := by
                    calc ∑ xi : X, Real.sqrt ((swapDist P).pmf (p.1, xi) * (swapDist P).pmf (p.2, xi))
                        ≤ ∑ xi : X, ((swapDist P).pmf (p.1, xi) + (swapDist P).pmf (p.2, xi)) / 2 := Finset.sum_le_sum fun xi _ => by
                          have hsq : 0 ≤ (Real.sqrt ((swapDist P).pmf (p.1, xi)) - Real.sqrt ((swapDist P).pmf (p.2, xi))) ^ 2 := sq_nonneg _
                          rw [Real.sqrt_mul ((swapDist P).nonneg _)]; nlinarith [Real.sq_sqrt ((swapDist P).nonneg (p.1, xi)), Real.sq_sqrt ((swapDist P).nonneg (p.2, xi))]
                      _ = ((swapDist P).fst.pmf p.1 + (swapDist P).fst.pmf p.2) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
                      _ ≤ 1 := by linarith [pmf_le_one_aux (swapDist P).fst p.1, pmf_le_one_aux (swapDist P).fst p.2]
                  have hlog_le : log2 (∑ xi : X, Real.sqrt ((swapDist P).pmf (p.1, xi) * (swapDist P).pmf (p.2, xi))) ≤ 0 := by
                    unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos_s.le hle1) (Real.log_pos one_lt_two).le
                  linarith
                have hleC : sourceBhattDistX (swapDist P) p.1 p.2 ≤ C_max :=
                  le_trans (Finset.le_sup' (fun q : Y × Y => sourceBhattDistX (swapDist P) q.1 q.2) (Finset.mem_univ p))
                    (le_trans (le_max_right _ _) (le_max_left _ _))
                calc (ProbDist.uniform : ProbDist (Y × Y)).pmf p * sourceBhattDistX (swapDist P) p.1 p.2 -
                      Pyy.pmf p * sourceBhattDistX (swapDist P) p.1 p.2
                    = ((ProbDist.uniform : ProbDist (Y × Y)).pmf p - Pyy.pmf p) * sourceBhattDistX (swapDist P) p.1 p.2 := by ring
                  _ ≤ |Pyy.pmf p - (ProbDist.uniform : ProbDist (Y × Y)).pmf p| * sourceBhattDistX (swapDist P) p.1 p.2 := by
                      rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn
                  _ ≤ |Pyy.pmf p - (ProbDist.uniform : ProbDist (Y × Y)).pmf p| * C_max :=
                      mul_le_mul_of_nonneg_left hleC (abs_nonneg _)
            _ = (2 * tvDistance Pyy ProbDist.uniform) * C_max := by unfold tvDistance; rw [← Finset.sum_mul]; ring
            _ ≤ η * C_max := mul_le_mul_of_nonneg_right htv hCmax_pos.le
            _ = C_max * η := mul_comm _ _
        nlinarith
      have hcap_π : ∀ y : Fin n → Y, ((Finset.univ.filter fun y' => g (y' ∘ π) = g (y ∘ π)).card : ℝ) ≤ S₂ := fun y => by
        have hbij : (Finset.univ.filter fun y' : Fin n → Y => g (y' ∘ π) = g (y ∘ π)).card =
            (Finset.univ.filter fun y' : Fin n → Y => g y' = g (y ∘ π)).card := by
          refine Finset.card_bij (fun y' _ => y' ∘ π)
            (fun y' hy' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2⟩)
            (fun y₁ _ y₂ _ h => funext fun i => by have := congrFun h (π.symm i); simpa [Function.comp] using this)
            (fun z hz => ⟨z ∘ π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hcomp : (z ∘ π.symm) ∘ π = z := funext fun i => by simp [Function.comp]
              rw [hcomp]; exact (Finset.mem_filter.mp hz).2⟩, funext fun i => by simp [Function.comp]⟩)
        have hbij_r : ((Finset.univ.filter fun y' : Fin n → Y => g (y' ∘ π) = g (y ∘ π)).card : ℝ) =
            ((Finset.univ.filter fun y' : Fin n → Y => g y' = g (y ∘ π)).card : ℝ) := by exact_mod_cast hbij
        rw [hbij_r]; exact hg_cap (y ∘ π)
      have hsum_le : (∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => g (y' ∘ π) = g (y ∘ π)),
          if y' ≠ y then ∑ x : Fin n → X, Real.sqrt (prodProb P x y * prodProb P x y') else 0) ≤
          (Fintype.card Y : ℝ) ^ n * S₂ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) := by
        calc _ ≤ ∑ y : Fin n → Y, ∑ _y' ∈ Finset.univ.filter (fun y' => g (y' ∘ π) = g (y ∘ π)),
              (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' hy' => by
              split_ifs with hne
              · exact hpair_y y y' hne (Finset.mem_filter.mp hy').2
              · positivity
          _ ≤ ∑ _y : Fin n → Y, S₂ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) :=
            Finset.sum_le_sum fun y _ => by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (hcap_π y) (by positivity)
          _ = (Fintype.card Y : ℝ) ^ n * S₂ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      have hYn : (Fintype.card Y : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card Y : ℝ)) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hYpos, ← Real.rpow_mul two_pos.le, mul_comm]
      have hE2_ge : E_tgt ≤ E2Star P - r - C_max * η := by
        have : E_min ≤ E2Star P := le_trans (min_le_right _ _) (min_le_left _ _)
        dsimp [E_tgt]; linarith
      have hpref : 32 * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hpow : ((n : ℝ) + 1) ^ (Fintype.card Y + 1) ≤ ((n : ℝ) + 1) ^ D_tot :=
          pow_le_pow_right₀ hge1 (by dsimp [D_tot]; omega)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * γ) by positivity]
      calc _ ≤ (Fintype.card Y : ℝ) ^ n * S₂ * (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) := hsum_le
        _ = (32 * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) * (2 : ℝ) ^ (-(n : ℝ) * γ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (E2Star P - r - C_max * η - γ)) := by
            rw [hYn]; dsimp only [S₂, E2Star, E1Star]
            have h1 : (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card Y : ℝ)) *
                (32 * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) * (2 : ℝ) ^ ((n : ℝ) * r)) *
                (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η)) =
                (32 * ((n : ℝ) + 1) ^ (Fintype.card Y + 1)) *
                (((2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card Y : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * r)) *
                  (2 : ℝ) ^ (-(n : ℝ) * (sourceQuadFormX (swapDist P) ProbDist.uniform - C_max * η))) := by ring
            rw [h1, mul_assoc (32 * _)]
            congr 1
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
        _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
            refine mul_le_mul hpref (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity) zero_le_one
        _ = _ := one_mul _
    -- Bound Type (iii) average over `π : Equiv.Perm (Fin n)` and pick a good permutation `π*`!
    let T3 : Equiv.Perm (Fin n) → ℝ := fun π =>
      ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
      ∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => g (y' ∘ π) = g (y ∘ π)),
        if x' ≠ x ∧ y' ≠ y then Real.sqrt (prodProb P x y * prodProb P x' y') else 0
    have hT3_avg : ∑ π : Equiv.Perm (Fin n), T3 π ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
      -- Re-index `y ↦ y₀ ∘ π.symm`, `y' ↦ y'₀ ∘ π.symm` inside `T3 π`
      have hT3_rew : ∀ π : Equiv.Perm (Fin n), T3 π =
          ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          ∑ y₀ : Fin n → Y, ∑ y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀),
            if x' ≠ x ∧ y'₀ ≠ y₀ then Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) else 0 := fun π => by
        dsimp only [T3]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        let eY : (Fin n → Y) ≃ (Fin n → Y) :=
          { toFun := fun y => y ∘ π
            invFun := fun y₀ => y₀ ∘ π.symm
            left_inv := fun y => funext fun i => by simp [Function.comp]
            right_inv := fun y₀ => funext fun i => by simp [Function.comp] }
        rw [Fintype.sum_equiv eY _ (fun y₀ => ∑ y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀),
            if x' ≠ x ∧ y'₀ ≠ y₀ then Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) else 0)]
        intro y
        refine Finset.sum_bij (fun y' _ => y' ∘ π)
          (fun y' hy' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy').2⟩)
          (fun y₁ _ y₂ _ h => eY.injective h)
          (fun y'₀ hy'₀ => ⟨y'₀ ∘ π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : (y'₀ ∘ π.symm) ∘ π = y'₀ := eY.apply_symm_apply y'₀
            rw [this]; exact (Finset.mem_filter.mp hy'₀).2⟩, eY.apply_symm_apply y'₀⟩)
          (fun y' _ => by
            have hy1 : (y ∘ π) ∘ π.symm = y := eY.symm_apply_apply y
            have hy2 : (y' ∘ π) ∘ π.symm = y' := eY.symm_apply_apply y'
            have hiff : y' ≠ y ↔ y' ∘ π ≠ y ∘ π := ⟨fun h heq => h (eY.injective heq), fun h heq => h (congrArg eY heq)⟩
            simp only [eY, Equiv.coe_fn_mk, hy1, hy2, hiff])
      simp_rw [hT3_rew]
      -- Swap `∑ π` inside all four sums, and bound each fixed `(x, x', y₀, y'₀)` using `avg_perm_eq_avg_typeClass`
      have hpair_4 : ∀ (x x' : Fin n → X) (y₀ y'₀ : Fin n → Y),
          x' ≠ x → f x' = f x → y'₀ ≠ y₀ → g y'₀ = g y₀ →
          ∑ π : Equiv.Perm (Fin n), Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) ≤
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
                Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4))) := by
        intro x x' y₀ y'₀ hxne hfx hyne hgy
        set QX2 := empiricalType hn_pos (fun i => (x i, x' i))
        set QY2 := empiricalType hn_pos (fun i => (y₀ i, y'₀ i))
        have hQX2_tv : 2 * tvDistance QX2 ProbDist.uniform ≤ η₀ :=
          le_trans (le_trans (hf_tv x x' (Ne.symm hxne) hfx.symm) htv_bound) (min_le_left _ _)
        have hQY2_tv : 2 * tvDistance QY2 ProbDist.uniform ≤ η₀ :=
          le_trans (le_trans (hg_tv y₀ y'₀ (Ne.symm hyne) hgy.symm) htv_bound) (min_le_left _ _)
        -- Re-index `π ↦ π.symm` so `avg_perm_eq_avg_typeClass` applies directly
        let Fpair : (Fin n → Y × Y) → ℝ := fun z =>
          Real.sqrt (prodProb P x (fun i => (z i).1) * prodProb P x' (fun i => (z i).2))
        have hsum_symm : ∑ π : Equiv.Perm (Fin n), Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) =
            ∑ π : Equiv.Perm (Fin n), Fpair ((fun i => (y₀ i, y'₀ i)) ∘ π) := by
          exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ (fun _ => rfl)
        rw [hsum_symm]
        have havg := avg_perm_eq_avg_typeClass hn_pos (fun i => (y₀ i, y'₀ i)) Fpair
        have hQY2_pos : (0 : ℝ) < ((typeClass hn_pos QY2).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun i => (y₀ i, y'₀ i), by simp [typeClass, QY2]⟩)
        have hrew_avg : ∑ π : Equiv.Perm (Fin n), Fpair ((fun i => (y₀ i, y'₀ i)) ∘ π) =
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              ((∑ z ∈ typeClass hn_pos QY2, Fpair z) / ((typeClass hn_pos QY2).card : ℝ)) := by
          have h1 : ∑ π : Equiv.Perm (Fin n), Fpair ((fun i => (y₀ i, y'₀ i)) ∘ π) =
              ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ z ∈ typeClass hn_pos QY2, Fpair z) /
                ((typeClass hn_pos QY2).card : ℝ) := by
            rw [eq_div_iff hQY2_pos.ne', mul_comm]; exact havg
          rw [h1, mul_div_assoc]
        rw [hrew_avg]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        -- Partition `z ∈ typeClass hn_pos QY2` by 4-type `Q = empiricalType hn_pos (fun i => ((x i, x' i), z i))`
        set T4 : Finset (ProbDist ((X × X) × (Y × Y))) := (typesSet ((X × X) × (Y × Y)) hn_pos).filter fun Q =>
          Q.fst = QX2 ∧ Q.snd = QY2
        have hpart : ∑ z ∈ typeClass hn_pos QY2, Fpair z =
            ∑ Q ∈ T4, ∑ z ∈ (typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q), Fpair z := by
          rw [← Finset.sum_fiberwise_of_maps_to (s := typeClass hn_pos QY2) (t := T4)
            (g := fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i))) ?_ Fpair]
          intro z hz
          have hzY : empiricalType hn_pos z = QY2 := by simpa [typeClass] using hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            by rw [empiricalType_fst hn_pos (fun i => (x i, x' i)) z],
            by rw [empiricalType_snd hn_pos (fun i => (x i, x' i)) z, hzY]⟩
        rw [hpart, Finset.sum_div]
        -- Bound each 4-type `Q ∈ T4`
        have hQ_bound : ∀ Q ∈ T4,
            (∑ z ∈ (typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q), Fpair z) /
              ((typeClass hn_pos QY2).card : ℝ) ≤
            ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
              (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4)) := fun Q hQ => by
          have hQp := (Finset.mem_filter.mp hQ).2
          -- Every `z` in the fiber has the exact same `Fpair z = 2^(n * ((1/2) E_Q[log₂ P(X,Y)] + (1/2) E_Q[log₂ P(X',Y')]))`
          have hFval : ∀ z ∈ (typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q),
              Fpair z = (2 : ℝ) ^ ((n : ℝ) * ((1 / 2 : ℝ) * (∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.1, t.2.1))) +
                (1 / 2 : ℝ) * (∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.2, t.2.2))))) := fun z hz => by
            have hQemp : empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q := (Finset.mem_filter.mp hz).2
            have hpos_f : 0 < Fpair z := Real.sqrt_pos.mpr (mul_pos (Finset.prod_pos fun i _ => hpos _ _) (Finset.prod_pos fun i _ => hpos _ _))
            rw [← two_rpow_log2 hpos_f]; congr 1
            unfold Fpair prodProb
            rw [Real.sqrt_eq_rpow, log2_rpow (mul_pos (Finset.prod_pos fun i _ => hpos _ _) (Finset.prod_pos fun i _ => hpos _ _)),
              log2_mul (Finset.prod_pos fun i _ => hpos _ _) (Finset.prod_pos fun i _ => hpos _ _),
              log2_prod Finset.univ _ (fun i _ => hpos _ _), log2_prod Finset.univ _ (fun i _ => hpos _ _)]
            have hfib1 : ∑ i : Fin n, log2 (P.pmf (x i, (z i).1)) =
                (n : ℝ) * ∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.1, t.2.1)) := by
              have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := fun i : Fin n => ((x i, x' i), z i)) (fun _ _ => Finset.mem_univ _)
                (fun i => log2 (P.pmf (x i, (z i).1)))
              rw [← hf, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t), log2 (P.pmf (x i, (z i).1)) =
                  ((Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t)).card : ℝ) * log2 (P.pmf (t.1.1, t.2.1)) := by
                calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t), log2 (P.pmf (x i, (z i).1))
                    = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t), log2 (P.pmf (t.1.1, t.2.1)) :=
                      Finset.sum_congr rfl fun i hi => by
                        have ht := (Finset.mem_filter.mp hi).2
                        have h1' : x i = t.1.1 := congrArg (fun u : (X × X) × (Y × Y) => u.1.1) ht
                        have h2' : (z i).1 = t.2.1 := congrArg (fun u : (X × X) × (Y × Y) => u.2.1) ht
                        rw [h1', h2']
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              rw [h1, ← hQemp]; dsimp [empiricalType, typeCount]
              rw [← mul_assoc, mul_div_cancel₀ _ hn_pos_r.ne']
              congr 2; exact Finset.card_bij (fun i _ => i) (fun _ h => by simpa using h)
                (fun _ _ _ _ h => h) (fun i h => ⟨i, by simpa using h, rfl⟩)
            have hfib2 : ∑ i : Fin n, log2 (P.pmf (x' i, (z i).2)) =
                (n : ℝ) * ∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.2, t.2.2)) := by
              have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
                (g := fun i : Fin n => ((x i, x' i), z i)) (fun _ _ => Finset.mem_univ _)
                (fun i => log2 (P.pmf (x' i, (z i).2)))
              rw [← hf, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t), log2 (P.pmf (x' i, (z i).2)) =
                  ((Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t)).card : ℝ) * log2 (P.pmf (t.1.2, t.2.2)) := by
                calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t), log2 (P.pmf (x' i, (z i).2))
                    = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ((x i, x' i), z i) = t), log2 (P.pmf (t.1.2, t.2.2)) :=
                      Finset.sum_congr rfl fun i hi => by
                        have ht := (Finset.mem_filter.mp hi).2
                        have h1' : x' i = t.1.2 := congrArg (fun u : (X × X) × (Y × Y) => u.1.2) ht
                        have h2' : (z i).2 = t.2.2 := congrArg (fun u : (X × X) × (Y × Y) => u.2.2) ht
                        rw [h1', h2']
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              rw [h1, ← hQemp]; dsimp [empiricalType, typeCount]
              rw [← mul_assoc, mul_div_cancel₀ _ hn_pos_r.ne']
              congr 2; exact Finset.card_bij (fun i _ => i) (fun _ h => by simpa using h)
                (fun _ _ _ _ h => h) (fun i h => ⟨i, by simpa using h, rfl⟩)
            rw [hfib1, hfib2]; ring
          rw [Finset.sum_congr rfl hFval, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
          -- Bound fiber fraction `|fiber| / |typeClass QY2| ≤ (n+1)^{|X|^2 + |Y|^2} * 2^{n * (H(Q) - H(Q.fst) - H(Q.snd))}`
          have hfrac_le : (((typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q)).card : ℝ) /
              ((typeClass hn_pos QY2).card : ℝ) ≤
              ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - shannonEntropy Q.fst - shannonEntropy Q.snd)) := by
            have hsub_f : ((typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q)) ⊆
                Finset.univ.filter fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q :=
              fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
            have hprod := card_typeClass_eq_mul_condFiber hn_pos Q (x₀ := fun i => (x i, x' i))
              (by simp [typeClass, hQp.1, QX2])
            rw [hQp.1] at hprod
            have hQX2_pos : (0 : ℝ) < ((typeClass hn_pos QX2).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨fun i => (x i, x' i), by simp [typeClass, QX2]⟩)
            have hfib_eq : ((Finset.univ.filter fun z : Fin n → Y × Y =>
                empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q).card : ℝ) =
                ((typeClass hn_pos Q).card : ℝ) / ((typeClass hn_pos QX2).card : ℝ) := by
              have hcr : ((typeClass hn_pos Q).card : ℝ) = ((typeClass hn_pos QX2).card : ℝ) *
                  ((Finset.univ.filter fun z : Fin n → Y × Y =>
                    empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q).card : ℝ) := by exact_mod_cast hprod
              rw [hcr, mul_div_cancel_left₀ _ hQX2_pos.ne']
            have hQX2_mem : QX2 ∈ typesSet (X × X) hn_pos := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have hQY2_mem : QY2 ∈ typesSet (Y × Y) hn_pos := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have hQX2_ge := typeClass_card_ge hn_pos hQX2_mem
            have hQY2_ge := typeClass_card_ge hn_pos hQY2_mem
            rw [Fintype.card_prod] at hQX2_ge hQY2_ge
            calc (((typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q)).card : ℝ) /
                  ((typeClass hn_pos QY2).card : ℝ)
                ≤ ((typeClass hn_pos Q).card : ℝ) / (((typeClass hn_pos QX2).card : ℝ) * ((typeClass hn_pos QY2).card : ℝ)) := by
                  rw [← div_div, ← hfib_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_f) hQY2_pos.le
              _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) /
                  (((((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy QX2)) *
                   ((((n : ℝ) + 1) ^ (Fintype.card Y * Fintype.card Y))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy QY2))) :=
                  div_le_div₀ (by positivity) (typeClass_card_le hn_pos Q) (by positivity)
                    (mul_le_mul hQX2_ge hQY2_ge (by positivity) (by positivity))
              _ = ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                  (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - shannonEntropy Q.fst - shannonEntropy Q.snd)) := by
                  rw [hQp.1, hQp.2, pow_add]
                  have h1 : ((((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy QX2)) *
                      ((((n : ℝ) + 1) ^ (Fintype.card Y * Fintype.card Y))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy QY2)) =
                      (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X) * ((n : ℝ) + 1) ^ (Fintype.card Y * Fintype.card Y))⁻¹ *
                      (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy QX2 + shannonEntropy QY2)) := by
                    rw [mul_inv, mul_add, Real.rpow_add two_pos]; ring
                  rw [h1, div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (_ * _), mul_div_assoc, ← Real.rpow_sub two_pos]
                  congr 2; ring
          have hpsi_ge : E12Star P - ε / 4 ≤ psi4 P Q :=
            hη₀_spec Q (by rw [hQp.1]; exact hQX2_tv) (by rw [hQp.2]; exact hQY2_tv)
          have hXY_pow : ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) =
              (2 : ℝ) ^ (-(n : ℝ) * log2 ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) := by
            have hXY_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := mul_pos hXpos hYpos
            conv_lhs => rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hXY_pos.le,
              ← two_rpow_log2 hXY_pos, ← Real.rpow_mul two_pos.le]
            congr 1; ring
          calc _ ≤ (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - shannonEntropy Q.fst - shannonEntropy Q.snd))) *
                (2 : ℝ) ^ ((n : ℝ) * ((1 / 2 : ℝ) * (∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.1, t.2.1))) +
                  (1 / 2 : ℝ) * (∑ t : (X × X) × (Y × Y), Q.pmf t * log2 (P.pmf (t.1.2, t.2.2))))) :=
              mul_le_mul_of_nonneg_right hfrac_le (by positivity)
            _ = ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
                (2 : ℝ) ^ (-(n : ℝ) * psi4 P Q) := by
              rw [hXY_pow, mul_assoc, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
              congr 2; unfold psi4; ring
            _ ≤ ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
                (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [hpsi_ge, hn_pos_r]))
                (by positivity)
        calc ∑ Q ∈ T4, (∑ z ∈ (typeClass hn_pos QY2).filter (fun z => empiricalType hn_pos (fun i => ((x i, x' i), z i)) = Q), Fpair z) /
              ((typeClass hn_pos QY2).card : ℝ)
            ≤ ∑ _Q ∈ T4, ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
                (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4)) := Finset.sum_le_sum hQ_bound
          _ = (T4.card : ℝ) * (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
                (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y) *
              (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
                (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h2 := card_typesSet_le ((X × X) × (Y × Y)) hn_pos
              have hcard4 : Fintype.card ((X × X) × (Y × Y)) = Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y := by
                simp only [Fintype.card_prod]; ring
              rw [hcard4] at h2
              exact_mod_cast le_trans (Finset.card_filter_le _ _) h2
          _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add]; ring
      -- Swap `∑ π` inside the four outer sums and combine with `|X|^n * S₁ * |Y|^n * S₂`
      have hswap_all : (∑ π : Equiv.Perm (Fin n),
          ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          ∑ y₀ : Fin n → Y, ∑ y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀),
            if x' ≠ x ∧ y'₀ ≠ y₀ then Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) else 0) =
          ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          ∑ y₀ : Fin n → Y, ∑ y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀),
            if x' ≠ x ∧ y'₀ ≠ y₀ then ∑ π : Equiv.Perm (Fin n), Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y'₀ _ => ?_
        split_ifs <;> simp
      rw [hswap_all]
      set B4 := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
            Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
          (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4)))
      have hsum4 : (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          ∑ y₀ : Fin n → Y, ∑ y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀),
            if x' ≠ x ∧ y'₀ ≠ y₀ then ∑ π : Equiv.Perm (Fin n), Real.sqrt (prodProb P x (y₀ ∘ π.symm) * prodProb P x' (y'₀ ∘ π.symm)) else 0) ≤
          ((Fintype.card X : ℝ) ^ n * S₁) * ((Fintype.card Y : ℝ) ^ n * S₂) * B4 := by
        calc _ ≤ ∑ x : Fin n → X, ∑ _x' ∈ Finset.univ.filter (fun x' => f x' = f x),
              ∑ y₀ : Fin n → Y, ∑ _y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀), B4 :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' hx' =>
              Finset.sum_le_sum fun y₀ _ => Finset.sum_le_sum fun y'₀ hy'₀ => by
                split_ifs with hne
                · exact hpair_4 x x' y₀ y'₀ hne.1 (Finset.mem_filter.mp hx').2 hne.2 (Finset.mem_filter.mp hy'₀).2
                · positivity
          _ ≤ ∑ _x : Fin n → X, S₁ * ((Fintype.card Y : ℝ) ^ n * S₂ * B4) :=
            Finset.sum_le_sum fun x _ => by
              have hinner : ∀ x' : Fin n → X,
                  (∑ y₀ : Fin n → Y, ∑ _y'₀ ∈ Finset.univ.filter (fun y'₀ => g y'₀ = g y₀), B4) ≤
                    (Fintype.card Y : ℝ) ^ n * S₂ * B4 := fun _ => by
                calc _ = ∑ y₀ : Fin n → Y, ((Finset.univ.filter (fun y'₀ => g y'₀ = g y₀)).card : ℝ) * B4 := by
                      simp_rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ _y₀ : Fin n → Y, S₂ * B4 := Finset.sum_le_sum fun y₀ _ => mul_le_mul_of_nonneg_right (hg_cap y₀) (by positivity)
                  _ = (Fintype.card Y : ℝ) ^ n * S₂ * B4 := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
              calc _ ≤ ∑ _x' ∈ Finset.univ.filter (fun x' => f x' = f x), ((Fintype.card Y : ℝ) ^ n * S₂ * B4) :=
                    Finset.sum_le_sum fun x' _ => hinner x'
                _ = ((Finset.univ.filter (fun x' => f x' = f x)).card : ℝ) * ((Fintype.card Y : ℝ) ^ n * S₂ * B4) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ S₁ * ((Fintype.card Y : ℝ) ^ n * S₂ * B4) := mul_le_mul_of_nonneg_right (hf_cap x) (by positivity)
          _ = ((Fintype.card X : ℝ) ^ n * S₁) * ((Fintype.card Y : ℝ) ^ n * S₂) * B4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      refine le_trans hsum4 ?_
      have hcancel : ((Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n) *
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) = 1 := by
        rw [← mul_pow, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero n (mul_pos hXpos hYpos).ne')]
      have hE12_ge : E_tgt ≤ E12Star P - ε / 4 - 2 * r := by
        have : E_min ≤ E12Star P := le_trans (min_le_right _ _) (min_le_right _ _)
        dsimp [E_tgt]; linarith
      have hpref_3 : 1024 * ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
          Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y + Fintype.card X + Fintype.card Y + 2) *
          (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hpow : ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
            Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y + Fintype.card X + Fintype.card Y + 2) ≤
            ((n : ℝ) + 1) ^ D_tot := pow_le_pow_right₀ hge1 (by dsimp [D_tot]; omega)
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * γ) by positivity]
      have hlhs_eq : ((Fintype.card X : ℝ) ^ n * S₁) * ((Fintype.card Y : ℝ) ^ n * S₂) * B4 =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ((1024 * ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
            Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y + Fintype.card X + Fintype.card Y + 2) *
            (2 : ℝ) ^ (-(n : ℝ) * γ)) *
           (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4 - 2 * r - γ))) := by
        dsimp only [S₁, S₂, B4]
        have hpow_n : ((n : ℝ) + 1) ^ (Fintype.card X + 1) * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) *
            ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
              Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) =
            ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
              Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y + Fintype.card X + Fintype.card Y + 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hpow_2 : (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4)) =
            (2 : ℝ) ^ (-(n : ℝ) * γ) * (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4 - 2 * r - γ)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
        calc ((Fintype.card X : ℝ) ^ n * (32 * ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ ((n : ℝ) * r))) *
              ((Fintype.card Y : ℝ) ^ n * (32 * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) * (2 : ℝ) ^ ((n : ℝ) * r))) *
              ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
                (((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
                  Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ)) *
                (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4))))
            = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              (((Fintype.card X : ℝ) ^ n * (Fintype.card Y : ℝ) ^ n) *
                ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ^ (-(n : ℤ))) *
              (1024 * (((n : ℝ) + 1) ^ (Fintype.card X + 1) * ((n : ℝ) + 1) ^ (Fintype.card Y + 1) *
                ((n : ℝ) + 1) ^ (Fintype.card X * Fintype.card X * Fintype.card Y * Fintype.card Y +
                  Fintype.card X * Fintype.card X + Fintype.card Y * Fintype.card Y)) *
               ((2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ (-(n : ℝ) * (E12Star P - ε / 4)))) := by ring
          _ = _ := by rw [hcancel, mul_one, hpow_n, hpow_2]; ring
      rw [hlhs_eq]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) :=
            mul_le_mul hpref_3 (Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)) (by positivity) zero_le_one
        _ = _ := one_mul _
    -- Pick `πStar` with `T3 πStar ≤ 2^(-n * (E_tgt - γ))` by pigeonhole
    obtain ⟨πStar, hπStar⟩ : ∃ π : Equiv.Perm (Fin n), T3 π ≤ (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
      by_contra hall; push Not at hall
      have hgt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) (fun π _ => hall π)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
      linarith
    -- Apply MAP decoder bound `swCodeError_mapDecoder_le` to `(f, fun y => g (y ∘ πStar))`
    let gStar : (Fin n → Y) → Fin M₂ := fun y => g (y ∘ πStar)
    have hinf_le : swMinError P n M₁ M₂ ≤ swCodeError P n M₁ M₂ f gStar (swMapDecoder P f gStar) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact swCodeError_nonneg P n M₁ M₂ _ _ _⟩ ⟨f, gStar, swMapDecoder P f gStar, rfl⟩
    have hmap := swCodeError_mapDecoder_le P f gStar
    have hmap_S1 : (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∏ i : Fin n, bhattKernelX P (x i) (x' i)) =
        ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun x' => x' ≠ x ∧ f x' = f x) =
          (Finset.univ.filter fun x' => f x' = f x).filter fun x' => x' ≠ x := by ext x'; simp [and_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun x' _ => ?_
      unfold bhattKernelX
      rw [Fintype.prod_sum (fun i (yi : Y) => Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi)))]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold prodProb
      rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
    have hmap_S2 : (∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ gStar y' = gStar y),
        ∏ i : Fin n, bhattKernelY P (y i) (y' i)) =
        ∑ y : Fin n → Y, ∑ y' ∈ Finset.univ.filter (fun y' => gStar y' = gStar y),
          if y' ≠ y then ∑ x : Fin n → X, Real.sqrt (prodProb P x y * prodProb P x y') else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun y' => y' ≠ y ∧ gStar y' = gStar y) =
          (Finset.univ.filter fun y' => gStar y' = gStar y).filter fun y' => y' ≠ y := by ext y'; simp [and_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun y' _ => ?_
      unfold bhattKernelY bhattKernelX swapDist
      rw [Fintype.prod_sum (fun i (xi : X) => Real.sqrt (P.pmf (xi, y i) * P.pmf (xi, y' i)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold prodProb
      rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
    have hmap_S3 : (∑ x : Fin n → X, ∑ y : Fin n → Y,
        ∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
        ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ gStar y' = gStar y),
          Real.sqrt (prodProb P x y * prodProb P x' y')) = T3 πStar := by
      dsimp only [T3, gStar]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ y : Fin n → Y,
          (∑ x' ∈ Finset.univ.filter (fun x' => x' ≠ x ∧ f x' = f x),
           ∑ y' ∈ Finset.univ.filter (fun y' => y' ≠ y ∧ g (y' ∘ πStar) = g (y ∘ πStar)),
             Real.sqrt (prodProb P x y * prodProb P x' y')) =
          ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          ∑ y' ∈ Finset.univ.filter (fun y' => g (y' ∘ πStar) = g (y ∘ πStar)),
            if x' ≠ x ∧ y' ≠ y then Real.sqrt (prodProb P x y * prodProb P x' y') else 0 := fun y => by
        have hfx : (Finset.univ.filter fun x' => x' ≠ x ∧ f x' = f x) =
            (Finset.univ.filter fun x' => f x' = f x).filter fun x' => x' ≠ x := by ext x'; simp [and_comm]
        have hgy : (Finset.univ.filter fun y' => y' ≠ y ∧ g (y' ∘ πStar) = g (y ∘ πStar)) =
            (Finset.univ.filter fun y' => g (y' ∘ πStar) = g (y ∘ πStar)).filter fun y' => y' ≠ y := by ext y'; simp [and_comm]
        rw [hfx, hgy, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases hx : x' ≠ x
        · rw [if_pos hx, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y' _ => by simp [hx]
        · simp [hx]
      simp_rw [h1]; exact Finset.sum_comm
    rw [hmap_S1, hmap_S2, hmap_S3] at hmap
    have hT2 := hT2_le πStar
    linarith [le_trans hinf_le hmap]
  -- Conclude via `swCornerLimit P = sSup {slepianWolfErrorExponent P r₁ r₂ | ...}`
  have hle_cor : slepianWolfErrorExponent P R₁ R₂ ≤ swCornerLimit P := by
    unfold swCornerLimit
    have hbdd : BddAbove {v : ℝ | ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ r₁ < log2 (Fintype.card X : ℝ) ∧
        0 ≤ r₂ ∧ r₂ < log2 (Fintype.card Y : ℝ) ∧ v = slepianWolfErrorExponent P r₁ r₂} := by
      set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)
      refine ⟨-log2 pmin, ?_⟩
      rintro _ ⟨r₁, r₂, hr₁0, hr₁lt, _, _, rfl⟩
      exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hpos hr₁0 hr₁lt)
        (siErrorExponent_le_neg_log_min P hpos hr₁0 hr₁lt)
    exact le_csSup hbdd ⟨R₁, R₂, hR₁0, hR₁lt, hR₂0, hR₂lt, rfl⟩
  dsimp only [E_tgt] at hE_exp
  linarith

/-- **Theorem 3 Exactness Corollary (Binary `X`, Unconditional):**
    Whenever `|X| = 2`, `2 ≤ |Y|`, and `E1Star P ≤ min (E2Star P) (E12Star P)`,
    the high-rate corner limit is resolved unconditionally: `swCornerLimit P = E1Star P`. -/
theorem thm3_exact_corner_binary_X [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : Fintype.card X = 2) (hcardY : 2 ≤ Fintype.card Y)
    (hdom : E1Star P ≤ min (E2Star P) (E12Star P)) :
    swCornerLimit P = E1Star P := by
  have hlb : E1Star P ≤ swCornerLimit P := by
    have h1 := thm3_sinkhorn_lower_bound P hpos (by omega) hcardY
    have h2 : E1Star P ≤ min (E1Star P) (min (E2Star P) (E12Star P)) := le_min le_rfl hdom
    linarith
  have hub : swCornerLimit P ≤ E1Star P := by
    unfold swCornerLimit
    have hXpos : 0 < log2 (Fintype.card X : ℝ) := by
      rw [hcardX]; norm_cast; rw [log2_two]; norm_num
    have hYpos : 0 < log2 (Fintype.card Y : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hcardY
      unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
    refine csSup_le ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, hXpos, le_rfl, hYpos, rfl⟩ ?_
    rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, _, _, rfl⟩
    exact thm1a_binary_sw P hpos hcardX hR₁0 hR₁lt
  exact le_antisymm hub hlb

/-- **Theorem 3 Exactness Corollary (General Alphabet):**
    Whenever `E12Star P ≥ min (E1Star P) (E2Star P)` and `hatE1 P = E1Star P` on an attaining
    side `X` (with `ZeroRateCCConverse`), `swCornerLimit P = min (E1Star P) (E2Star P)`. -/
theorem thm3_exact_corner_general [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X) (hcardY : 2 ≤ Fintype.card Y)
    (hcc : ZeroRateCCConverse (condChannelYgivenX P hpos) ProbDist.uniform)
    (hconc : hatE1 P = E1Star P) (hdom : E1Star P ≤ min (E2Star P) (E12Star P)) :
    swCornerLimit P = min (E1Star P) (E2Star P) := by
  have hlb : min (E1Star P) (E2Star P) ≤ swCornerLimit P := by
    have h1 := thm3_sinkhorn_lower_bound P hpos hcardX hcardY
    have h2 : E1Star P ≤ E2Star P := le_trans hdom (min_le_left _ _)
    have h3 : E1Star P ≤ E12Star P := le_trans hdom (min_le_right _ _)
    rw [min_eq_left h2]
    have h4 : E1Star P ≤ min (E1Star P) (min (E2Star P) (E12Star P)) := le_min le_rfl hdom
    linarith
  have hub : swCornerLimit P ≤ min (E1Star P) (E2Star P) := by
    have h2 : E1Star P ≤ E2Star P := le_trans hdom (min_le_left _ _)
    rw [min_eq_left h2, ← hconc]
    unfold swCornerLimit
    have hXpos : 0 < log2 (Fintype.card X : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcardX
      unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
    have hYpos : 0 < log2 (Fintype.card Y : ℝ) := by
      have : (2 : ℝ) ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hcardY
      unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
    refine csSup_le ⟨slepianWolfErrorExponent P 0 0, 0, 0, le_rfl, hXpos, le_rfl, hYpos, rfl⟩ ?_
    rintro _ ⟨R₁, R₂, hR₁0, hR₁lt, _, _, rfl⟩
    exact le_trans (slepianWolfErrorExponent_le_siErrorExponent P hpos hR₁0 hR₁lt)
      (thm1a_general_si P hpos hcc hR₁0 hR₁lt)
  exact le_antisymm hub hlb

omit [DecidableEq X] [DecidableEq Y] in
/-- Coordinate-swap invariance of `E12Star`. -/
lemma E12Star_swap [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y)) :
    E12Star (swapDist P) = E12Star P := by
  have hmi_swap : ∀ Q : ProbDist (X × Y), mutualInfo (swapDist Q) = mutualInfo Q := fun Q => by
    unfold mutualInfo
    have hH : shannonEntropy (swapDist Q) = shannonEntropy Q := by
      unfold shannonEntropy
      exact Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun ⟨_, _⟩ => rfl)
    rw [swapDist_fst, swapDist_snd, hH]; ring
  have hkl_swap : ∀ Q : ProbDist (X × Y), klDivergence (swapDist Q) (swapDist P) = klDivergence Q P := fun Q => by
    unfold klDivergence
    exact Fintype.sum_equiv (Equiv.prodComm Y X) _ _ (fun ⟨_, _⟩ => rfl)
  unfold E12Star
  congr 1; ext v; constructor
  · rintro ⟨Q', hQ'1, hQ'2, rfl⟩
    refine ⟨swapDist Q', by simpa using hQ'2, by simpa using hQ'1, ?_⟩
    rw [← hmi_swap (swapDist Q'), ← hkl_swap (swapDist Q'), swapDist_swapDist]
  · rintro ⟨Q, hQ1, hQ2, rfl⟩
    refine ⟨swapDist Q, by simpa using hQ2, by simpa using hQ1, ?_⟩
    rw [hmi_swap Q, hkl_swap Q]

/-- **Theorem 3 Exactness Corollary (Symmetric Binary `Y`, Unconditional):**
    Whenever `2 ≤ |X|`, `|Y| = 2`, and `E2Star P ≤ min (E1Star P) (E12Star P)`,
    the high-rate corner limit is resolved unconditionally: `swCornerLimit P = E2Star P`. -/
theorem thm3_exact_corner_binary_Y [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X) (hcardY : Fintype.card Y = 2)
    (hdom : E2Star P ≤ min (E1Star P) (E12Star P)) :
    swCornerLimit P = E2Star P := by
  have h := thm3_exact_corner_binary_X (swapDist P) (fun y x => hpos x y) hcardY hcardX (by
    change E2Star P ≤ min (E1Star (swapDist (swapDist P))) (E12Star (swapDist P))
    rw [swapDist_swapDist, E12Star_swap]
    exact hdom)
  rw [swCornerLimit_swap] at h
  exact h

/-- **Theorem 3 Exactness Corollary (Symmetric General Alphabet, `i = 2`):**
    Whenever `E12Star P ≥ min (E1Star P) (E2Star P)` and `hatE2 P = E2Star P` on an attaining
    side `Y` (with `ZeroRateCCConverse` on `P_{X|Y}`), `swCornerLimit P = min (E1Star P) (E2Star P)`. -/
theorem thm3_exact_corner_general_Y [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X) (hcardY : 2 ≤ Fintype.card Y)
    (hcc : ZeroRateCCConverse (condChannelXgivenY P hpos) ProbDist.uniform)
    (hconc : hatE2 P = E2Star P) (hdom : E2Star P ≤ min (E1Star P) (E12Star P)) :
    swCornerLimit P = min (E1Star P) (E2Star P) := by
  have h := thm3_exact_corner_general (swapDist P) (fun y x => hpos x y) hcardY hcardX hcc hconc (by
    change E2Star P ≤ min (E1Star (swapDist (swapDist P))) (E12Star (swapDist P))
    rw [swapDist_swapDist, E12Star_swap]
    exact hdom)
  rw [swCornerLimit_swap] at h
  have hE2 : E2Star (swapDist P) = E1Star P := by unfold E2Star; rw [swapDist_swapDist]
  rw [hE2, min_comm] at h
  exact h

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
