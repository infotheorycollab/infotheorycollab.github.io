import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Hull

/-!
# Covert Broadcast Square-Root Region — Basic Definitions & Lemma 1

Core finite-alphabet definitions in natural logarithms (nats), standing assumptions
(Definition 1), channel preorders (`StochDegraded`, `LessNoisy`, `MoreCapable`),
KL and χ² divergence identities, and Lemma 1 (divergence consequences of channel preorders).
-/

open scoped BigOperators Topology
open InfoTheory InfoTheory.Bridge Filter

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section BasicMeasures

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

lemma dmc_ext {W1 W2 : DMC α β} (h : ∀ x y, W1.trans x y = W2.trans x y) : W1 = W2 := by
  cases W1; cases W2; congr; funext x y; exact h x y

/-- Active (non-silent) input symbols `𝒳₊ := 𝒳 \ {0}`. -/
abbrev Active (X : Type*) (x0 : X) := { x : X // x ≠ x0 }

/-- Point mass distribution `δ_a` on a finite type. -/
def pointMass [DecidableEq α] (a : α) : ProbDist α where
  pmf x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

@[simp]
lemma pointMass_pmf [DecidableEq α] (a x : α) :
    (pointMass a).pmf x = if x = a then 1 else 0 := rfl

/-- Convex combination `(1 - t) P + t Q` of two finite distributions. -/
def mixDist (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P Q : ProbDist α) : ProbDist α where
  pmf x := (1 - t) * P.pmf x + t * Q.pmf x
  nonneg x := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (P.nonneg x)) (mul_nonneg ht0 (Q.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    ring

@[simp]
lemma mixDist_pmf (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (P Q : ProbDist α) (x : α) :
    (mixDist t ht0 ht1 P Q).pmf x = (1 - t) * P.pmf x + t * Q.pmf x := rfl

/-- Embed a distribution on `Active X x0` into `ProbDist X` by assigning mass `0` to `x0`. -/
def embedActive [DecidableEq α] (x0 : α) (r : ProbDist (Active α x0)) : ProbDist α where
  pmf x := if h : x = x0 then 0 else r.pmf ⟨x, h⟩
  nonneg x := by split_ifs with h; exact le_rfl; exact r.nonneg ⟨x, h⟩
  sum_one := by
    have h1 : (∑ x : α, if h : x = x0 then (0 : ℝ) else r.pmf ⟨x, h⟩) =
        ∑ x : Active α x0, r.pmf x := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ x0)]
      have hzero : (∑ x ∈ Finset.univ.filter (fun x => ¬ x ≠ x0),
          if h : x = x0 then (0 : ℝ) else r.pmf ⟨x, h⟩) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        simp [hx]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun x _ => x.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => by simp [x.2])
    rw [h1, r.sum_one]

/-- Active mixture `(1 - t) δ_{x0} + t r` for `t ∈ [0, 1]` and `r ∈ Δ(𝒳₊)`. -/
def activeMix [DecidableEq α] (x0 : α) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (r : ProbDist (Active α x0)) : ProbDist α :=
  mixDist t ht0 ht1 (pointMass x0) (embedActive x0 r)

/-- KL divergence `D(P ‖ Q)` in nats. -/
noncomputable def klNats (P Q : ProbDist α) : ℝ :=
  Real.log 2 * klDivergence P Q

/-- Shannon entropy `H(P)` in nats. -/
noncomputable def entNats (P : ProbDist α) : ℝ :=
  Real.log 2 * shannonEntropy P

/-- Mutual information `I(X; Y)` in nats. -/
noncomputable def miNats (P : ProbDist (α × β)) : ℝ :=
  Real.log 2 * mutualInfo P

/-- Conditional mutual information `I(X; Y | Z)` in nats. -/
noncomputable def condMiNats (P : ProbDist (α × β × γ)) : ℝ :=
  Real.log 2 * condMutualInfo P

/-- Pearson `χ²`-divergence `χ²(P ‖ Q)`. -/
noncomputable def chi2 (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if Q.pmf a ≤ 0 then 0 else (P.pmf a - Q.pmf a) ^ 2 / Q.pmf a

lemma klNats_eq_sum (P Q : ProbDist α) :
    klNats P Q = ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
  unfold klNats klDivergence log2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp
  · have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]

lemma klNats_eq_uncond_sum (P Q : ProbDist α) :
    klNats P Q = ∑ a : α, P.pmf a * Real.log (P.pmf a / Q.pmf a) := by
  rw [klNats_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [le_antisymm h (P.nonneg a), zero_mul]
  · rfl

lemma klNats_nonneg (P Q : ProbDist α) (hac : AbsCont P Q) : 0 ≤ klNats P Q :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.klDivergence_nonneg P Q hac)

lemma klNats_eq_zero_iff (P Q : ProbDist α) (hac : AbsCont P Q) :
    klNats P Q = 0 ↔ P = Q := by
  unfold klNats
  rw [mul_eq_zero, or_iff_right (Real.log_pos (by norm_num)).ne']
  exact Bridge.klDivergence_eq_zero_iff P Q hac

lemma klNats_self (P : ProbDist α) : klNats P P = 0 :=
  (klNats_eq_zero_iff P P (fun _ h => h)).mpr rfl

lemma entNats_eq_sum (P : ProbDist α) :
    entNats P = ∑ a : α, if P.pmf a ≤ 0 then 0 else -P.pmf a * Real.log (P.pmf a) := by
  unfold entNats shannonEntropy negPLogP log2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp
  · have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]

lemma entNats_nonneg (P : ProbDist α) : 0 ≤ entNats P :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.shannonEntropy_nonneg P)

lemma entNats_le_log_card [Nonempty α] (P : ProbDist α) :
    entNats P ≤ Real.log (Fintype.card α : ℝ) := by
  have h := Bridge.shannonEntropy_le_log2_card P
  unfold entNats
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := mul_le_mul_of_nonneg_left h hlog2.le
  unfold log2 at h1
  rwa [mul_div_cancel₀ _ hlog2.ne'] at h1

lemma miNats_nonneg (P : ProbDist (α × β)) : 0 ≤ miNats P :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.mutualInfo_nonneg P)

lemma condMiNats_nonneg (P : ProbDist (α × β × γ)) : 0 ≤ condMiNats P :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Bridge.condMutualInfo_nonneg P)

lemma chi2_nonneg (P Q : ProbDist α) : 0 ≤ chi2 P Q := by
  apply Finset.sum_nonneg
  intro a _
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (Q.nonneg a)

lemma chi2_eq_zero_iff (P Q : ProbDist α) (hac : AbsCont P Q) :
    chi2 P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    cases P with | mk pmfP hP0 hP1 =>
    cases Q with | mk pmfQ hQ0 hQ1 =>
    congr
    funext a
    have hterm : ∀ b ∈ Finset.univ,
        (if pmfQ b ≤ 0 then (0 : ℝ) else (pmfP b - pmfQ b) ^ 2 / pmfQ b) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
        split_ifs with hb; exact le_rfl; exact div_nonneg (sq_nonneg _) (hQ0 b)).mp h
    have ha := hterm a (Finset.mem_univ a)
    by_cases hQa : pmfQ a ≤ 0
    · have hQzero : pmfQ a = 0 := le_antisymm hQa (hQ0 a)
      have hPzero : pmfP a = 0 := hac a hQzero
      rw [hPzero, hQzero]
    · simp only [hQa, ↓reduceIte, div_eq_zero_iff, sq_eq_zero_iff] at ha
      rcases ha with hsub | hQzero
      · linarith
      · exact absurd hQzero (ne_of_gt (lt_of_not_ge hQa))
  · rintro rfl
    apply Finset.sum_eq_zero
    intro a _
    split_ifs <;> simp

end BasicMeasures

section ChannelsAndPreorders

variable {X Y Y1 Y2 Z A B U : Type*}
  [Fintype X] [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]
  [Fintype A] [Fintype B] [Fintype U]

/-- Output distribution `p W` induced by input `p : ProbDist X` through `W : DMC X Y`. -/
def outDist (W : DMC X Y) (p : ProbDist X) : ProbDist Y :=
  (W.joint p).snd

@[simp]
lemma outDist_pmf (W : DMC X Y) (p : ProbDist X) (y : Y) :
    (outDist W p).pmf y = ∑ x : X, p.pmf x * W.trans x y := rfl

lemma outDist_pointMass [DecidableEq X] (W : DMC X Y) (x : X) :
    outDist W (pointMass x) = dmcRow W x := by
  apply probDist_ext; intro y
  simp [outDist, ProbDist.snd, DMC.joint, dmcRow]

lemma outDist_mix (W : DMC X Y) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist X) :
    outDist W (mixDist t ht0 ht1 p q) = mixDist t ht0 ht1 (outDist W p) (outDist W q) := by
  apply probDist_ext; intro y
  simp only [outDist_pmf, mixDist_pmf, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]

lemma absCont_outDist_of_rows (W : DMC X Y) (x0 : X)
    (hac : ∀ x : X, AbsCont (dmcRow W x) (dmcRow W x0)) (p : ProbDist X) :
    AbsCont (outDist W p) (dmcRow W x0) := by
  intro y hy
  simp only [outDist_pmf]
  apply Finset.sum_eq_zero
  intro x _
  have hxy : W.trans x y = 0 := hac x y hy
  rw [hxy, mul_zero]

/-- Output KL divergence functional `D_W(p) := D(p W ‖ W(· | x0))` in nats. -/
noncomputable def divFunc (W : DMC X Y) (x0 : X) (p : ProbDist X) : ℝ :=
  klNats (outDist W p) (dmcRow W x0)

/-- Single-letter divergence `d_W(x) := D(W(· | x) ‖ W(· | x0))` in nats. -/
noncomputable def dFunc (W : DMC X Y) (x0 : X) (x : X) : ℝ :=
  klNats (dmcRow W x) (dmcRow W x0)

lemma dFunc_eq_divFunc_pointMass [DecidableEq X] (W : DMC X Y) (x0 x : X) :
    dFunc W x0 x = divFunc W x0 (pointMass x) := by
  rw [divFunc, outDist_pointMass, dFunc]

lemma dFunc_self (W : DMC X Y) (x0 : X) : dFunc W x0 x0 = 0 :=
  klNats_self (dmcRow W x0)

lemma divFunc_pointMass_self [DecidableEq X] (W : DMC X Y) (x0 : X) :
    divFunc W x0 (pointMass x0) = 0 := by
  rw [← dFunc_eq_divFunc_pointMass, dFunc_self]

lemma divFunc_nonneg (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) (p : ProbDist X) :
    0 ≤ divFunc W x0 p :=
  klNats_nonneg _ _ (absCont_outDist_of_rows W x0 hac p)

lemma dFunc_nonneg (W : DMC X Y) (x0 : X)
    (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) (x : X) :
    0 ≤ dFunc W x0 x :=
  klNats_nonneg _ _ (hac x)

/-- Serial composition `W1 ∘ W2` of two DMCs: `(W1.comp W2)(c | a) = ∑ b, W1(b | a) W2(c | b)`. -/
def dmcComp (W1 : DMC X A) (W2 : DMC A B) : DMC X B where
  trans x b := ∑ a : A, W1.trans x a * W2.trans a b
  nonneg x b := Finset.sum_nonneg fun a _ => mul_nonneg (W1.nonneg x a) (W2.nonneg a b)
  sum_one x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, W2.sum_one, mul_one, W1.sum_one]

@[simp]
lemma dmcComp_trans (W1 : DMC X A) (W2 : DMC A B) (x : X) (b : B) :
    (dmcComp W1 W2).trans x b = ∑ a : A, W1.trans x a * W2.trans a b := rfl

lemma outDist_dmcComp (W1 : DMC X A) (W2 : DMC A B) (p : ProbDist X) :
    outDist (dmcComp W1 W2) p = outDist W2 (outDist W1 p) := by
  apply probDist_ext; intro b
  simp only [outDist_pmf, dmcComp_trans, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Definition 1 (Standing Assumptions) for a two-receiver covert broadcast channel. -/
structure StandingAssumptions [DecidableEq X] (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z)
    (x0 : X) : Prop where
  active_nonempty : Nonempty (Active X x0)
  warden_absCont : ∀ x : X, AbsCont (dmcRow WZ x) (dmcRow WZ x0)
  warden_nonRedundant :
    (dmcRow WZ x0).pmf ∉ convexHull ℝ (Set.range fun x : Active X x0 => (dmcRow WZ x.1).pmf)
  user1_absCont : ∀ x : X, AbsCont (dmcRow W1 x) (dmcRow W1 x0)
  user2_absCont : ∀ x : X, AbsCont (dmcRow W2 x) (dmcRow W2 x0)

/-- Standing assumptions for a single-user covert channel `(W_Y, W_Z)`. -/
structure SingleUserStanding [DecidableEq X] (WY : DMC X Y) (WZ : DMC X Z) (x0 : X) : Prop where
  active_nonempty : Nonempty (Active X x0)
  warden_absCont : ∀ x : X, AbsCont (dmcRow WZ x) (dmcRow WZ x0)
  warden_nonRedundant :
    (dmcRow WZ x0).pmf ∉ convexHull ℝ (Set.range fun x : Active X x0 => (dmcRow WZ x.1).pmf)
  user_absCont : ∀ x : X, AbsCont (dmcRow WY x) (dmcRow WY x0)

/-- Stochastically degraded channel preorder `X → A → B`. -/
def StochDegraded (WA : DMC X A) (WB : DMC X B) : Prop :=
  ∃ M : DMC A B, WB = dmcComp WA M

/-- Less-noisy channel preorder `A ⪰_ln B`: `I(U; A) ≥ I(U; B)` for every finite Markov chain `U → X → (A, B)`. -/
def LessNoisy (WA : DMC X A) (WB : DMC X B) : Prop :=
  ∀ (k : ℕ) (PU : ProbDist (Fin k)) (K : DMC (Fin k) X),
    miNats ((dmcComp K WB).joint PU) ≤ miNats ((dmcComp K WA).joint PU)

/-- More-capable channel preorder `A ⪰_mc B`: `I(X; A) ≥ I(X; B)` for every `p ∈ Δ(𝒳)`. -/
def MoreCapable (WA : DMC X A) (WB : DMC X B) : Prop :=
  ∀ p : ProbDist X, miNats (WB.joint p) ≤ miNats (WA.joint p)

lemma StochDegraded.lessNoisy {WA : DMC X A} {WB : DMC X B} (h : StochDegraded WA WB) :
    LessNoisy WA WB := by
  rcases h with ⟨M, rfl⟩
  intro k PU K
  have hcomp : dmcComp K (dmcComp WA M) = dmcComp (dmcComp K WA) M := by
    apply dmc_ext; intro u b
    simp only [dmcComp_trans, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hcomp]
  have hdpi := Bridge.mutualInfo_channel_right_le ((dmcComp K WA).joint PU) M
  have heq : ((Bridge.dmcLiftRight M).joint ((dmcComp K WA).joint PU)).snd =
      (dmcComp (dmcComp K WA) M).joint PU := by
    apply probDist_ext; rintro ⟨u, b⟩
    simp only [ProbDist.snd, DMC.joint, Bridge.dmcLiftRight, dmcComp_trans, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp [← Finset.mul_sum, mul_assoc]
    · intro u' _ hu'
      apply Finset.sum_eq_zero
      intro a _
      simp [hu']
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold miNats
  apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
  rwa [heq] at hdpi

private lemma miNats_equiv_input {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C]
    (e : X ≃ Fin (Fintype.card X)) (p : ProbDist X) (WC : DMC X C) :
    let PU : ProbDist (Fin (Fintype.card X)) := p.map e
    let K : DMC (Fin (Fintype.card X)) X :=
      { trans := fun u x => if e.symm u = x then 1 else 0
        nonneg := fun u x => by split_ifs <;> norm_num
        sum_one := fun u => by simp }
    miNats ((dmcComp K WC).joint PU) = miNats (WC.joint p) := by
  classical
  intro PU K
  have hmap : (WC.joint p).map (fun xc => (e xc.1, xc.2)) = (dmcComp K WC).joint PU := by
    apply probDist_ext; rintro ⟨u, c⟩
    simp only [ProbDist.map, DMC.joint, dmcComp_trans, K, PU]
    have h1 : (∑ x : X, (if e.symm u = x then (1 : ℝ) else 0) * WC.trans x c) =
        WC.trans (e.symm u) c := by simp
    rw [h1]
    trans (p.pmf (e.symm u) * WC.trans (e.symm u) c)
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (e.symm u)]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hc'; simp [hc']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro c' _
        have : e x ≠ u := fun h => hx (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · symm
      congr 1
      rw [Finset.sum_eq_single (e.symm u)]
      · simp
      · intro x _ hx
        have : e x ≠ u := fun h => hx (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  unfold miNats
  congr 1
  rw [← hmap]
  unfold mutualInfo
  have hfst : ((WC.joint p).map (fun xc => (e xc.1, xc.2))).fst = (WC.joint p).fst.map e := by
    apply probDist_ext; intro u
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : e x = u
    · simp [hx]
    · simp [hx]
  have hsnd : ((WC.joint p).map (fun xc => (e xc.1, xc.2))).snd = (WC.joint p).snd := by
    apply probDist_ext; intro c
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (e x)]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      apply Finset.sum_eq_zero
      intro c' _
      simp [hu.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmap_equiv : (WC.joint p).map (fun xc => (e xc.1, xc.2)) =
      (WC.joint p).map (Equiv.prodCongr e (Equiv.refl C)) := rfl
  rw [hfst, hsnd, Bridge.shannonEntropy_map_equiv e, hmap_equiv,
    Bridge.shannonEntropy_map_equiv (Equiv.prodCongr e (Equiv.refl C))]

lemma LessNoisy.moreCapable {WA : DMC X A} {WB : DMC X B} (h : LessNoisy WA WB) :
    MoreCapable WA WB := by
  classical
  intro p
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let PU : ProbDist (Fin (Fintype.card X)) := p.map e
  let K : DMC (Fin (Fintype.card X)) X :=
    { trans := fun u x => if e.symm u = x then 1 else 0
      nonneg := fun u x => by split_ifs <;> norm_num
      sum_one := fun u => by simp }
  have hln := h (Fintype.card X) PU K
  have hA := miNats_equiv_input e p WA
  have hB := miNats_equiv_input e p WB
  linarith

/-- Equation (4): `I_p(X; Y) = p · d_W - D_W(p)` in nats. -/
theorem miNats_eq_dot_sub_divFunc (W : DMC X Y) (x0 : X)
    (hac : ∀ x : X, AbsCont (dmcRow W x) (dmcRow W x0)) (p : ProbDist X) :
    miNats (W.joint p) = (∑ x : X, p.pmf x * dFunc W x0 x) - divFunc W x0 p := by
  have hmi : miNats (W.joint p) = klNats (W.joint p) ((W.joint p).fst.prod (W.joint p).snd) := by
    unfold miNats klNats
    rw [Bridge.mutualInfo_eq_klDivergence]
  rw [hmi, klNats_eq_uncond_sum]
  have hfst : (W.joint p).fst = p := by
    apply probDist_ext; intro x; simp [ProbDist.fst, DMC.joint, ← Finset.mul_sum, W.sum_one]
  have hsnd : (W.joint p).snd = outDist W p := rfl
  rw [hfst, hsnd]
  have hdot : ∑ x : X, p.pmf x * dFunc W x0 x =
      ∑ x : X, ∑ y : Y, (p.pmf x * W.trans x y) * Real.log (W.trans x y / W.trans x0 y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dFunc, klNats_eq_uncond_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change p.pmf x * (W.trans x y * Real.log (W.trans x y / W.trans x0 y)) = _
    ring
  have hdiv : divFunc W x0 p =
      ∑ x : X, ∑ y : Y, (p.pmf x * W.trans x y) * Real.log ((outDist W p).pmf y / W.trans x0 y) := by
    rw [divFunc, klNats_eq_uncond_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [hdot, hdiv, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [DMC.joint, ProbDist.prod]
  by_cases hpx : p.pmf x = 0
  · simp [hpx]
  by_cases hWxy : W.trans x y = 0
  · simp [hWxy]
  have hpx_pos : 0 < p.pmf x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hpx)
  have hWxy_pos : 0 < W.trans x y := lt_of_le_of_ne (W.nonneg x y) (Ne.symm hWxy)
  have hW0_pos : 0 < W.trans x0 y := by
    by_contra h0
    have hW0 : W.trans x0 y = 0 := le_antisymm (not_lt.mp h0) (W.nonneg x0 y)
    exact hWxy (hac x y hW0)
  have hout_pos : 0 < (outDist W p).pmf y := by
    have hle : p.pmf x * W.trans x y ≤ (outDist W p).pmf y :=
      Finset.single_le_sum (f := fun x' => p.pmf x' * W.trans x' y)
        (fun x' _ => mul_nonneg (p.nonneg x') (W.nonneg x' y)) (Finset.mem_univ x)
    exact (mul_pos hpx_pos hWxy_pos).trans_le hle
  have hratio : p.pmf x * W.trans x y / (p.pmf x * (outDist W p).pmf y) =
      W.trans x y / (outDist W p).pmf y := by field_simp [hpx_pos.ne']
  rw [hratio, Real.log_div hWxy_pos.ne' hout_pos.ne', Real.log_div hWxy_pos.ne' hW0_pos.ne',
    Real.log_div hout_pos.ne' hW0_pos.ne']
  ring

/-- Standard divergence identity for a Markov chain `U → X → Y`:
    `I(U; Y) = ∑_u P_U(u) D_W(P_{X|U=u}) - D_W(P_X)`. -/
theorem miNats_markov_eq_exp_divFunc_sub (W : DMC X Y) (x0 : X)
    (hac : ∀ x : X, AbsCont (dmcRow W x) (dmcRow W x0))
    (PU : ProbDist U) (K : DMC U X) :
    miNats ((dmcComp K W).joint PU) =
      (∑ u : U, PU.pmf u * divFunc W x0 (dmcRow K u)) - divFunc W x0 (outDist K PU) := by
  have hmi : miNats ((dmcComp K W).joint PU) =
      klNats ((dmcComp K W).joint PU) (((dmcComp K W).joint PU).fst.prod ((dmcComp K W).joint PU).snd) := by
    unfold miNats klNats
    rw [Bridge.mutualInfo_eq_klDivergence]
  rw [hmi, klNats_eq_uncond_sum]
  have hfst : ((dmcComp K W).joint PU).fst = PU := by
    apply probDist_ext; intro u
    simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum]
    rw [(dmcComp K W).sum_one, mul_one]
  have hsnd : ((dmcComp K W).joint PU).snd = outDist W (outDist K PU) := by
    change outDist (dmcComp K W) PU = _
    exact outDist_dmcComp K W PU
  rw [hfst, hsnd]
  have hrow : ∀ u : U, dmcRow (dmcComp K W) u = outDist W (dmcRow K u) := by
    intro u; congr
  have h1 : ∑ u : U, PU.pmf u * divFunc W x0 (dmcRow K u) =
      ∑ u : U, ∑ y : Y, (PU.pmf u * (dmcComp K W).trans u y) *
        Real.log ((dmcComp K W).trans u y / W.trans x0 y) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [divFunc, klNats_eq_uncond_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hpy : (outDist W (dmcRow K u)).pmf y = (dmcComp K W).trans u y := rfl
    rw [hpy]
    change PU.pmf u * ((dmcComp K W).trans u y * Real.log ((dmcComp K W).trans u y / W.trans x0 y)) = _
    ring
  have h2 : divFunc W x0 (outDist K PU) =
      ∑ u : U, ∑ y : Y, (PU.pmf u * (dmcComp K W).trans u y) *
        Real.log ((outDist W (outDist K PU)).pmf y / W.trans x0 y) := by
    rw [divFunc, klNats_eq_uncond_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    have hpy : (outDist W (outDist K PU)).pmf y = ∑ u : U, PU.pmf u * (dmcComp K W).trans u y := by
      rw [← outDist_dmcComp]; rfl
    rw [hpy]
    rfl
  rw [h1, h2, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [DMC.joint, ProbDist.prod]
  by_cases hpu : PU.pmf u = 0
  · simp [hpu]
  by_cases hKW : (dmcComp K W).trans u y = 0
  · simp only [dmcComp_trans] at hKW
    simp [hKW]
  have hpu_pos : 0 < PU.pmf u := lt_of_le_of_ne (PU.nonneg u) (Ne.symm hpu)
  have hKW_pos : 0 < (dmcComp K W).trans u y := lt_of_le_of_ne ((dmcComp K W).nonneg u y) (Ne.symm hKW)
  have hW0_pos : 0 < W.trans x0 y := by
    by_contra h0
    have hW0 : W.trans x0 y = 0 := le_antisymm (not_lt.mp h0) (W.nonneg x0 y)
    have hzero : (dmcComp K W).trans u y = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hxy : W.trans x y = 0 := hac x y hW0
      rw [hxy, mul_zero]
    exact hKW hzero
  have hout_pos : 0 < (outDist W (outDist K PU)).pmf y := by
    rw [← outDist_dmcComp]
    have hle : PU.pmf u * (dmcComp K W).trans u y ≤ (outDist (dmcComp K W) PU).pmf y :=
      Finset.single_le_sum (f := fun u' => PU.pmf u' * (dmcComp K W).trans u' y)
        (fun u' _ => mul_nonneg (PU.nonneg u') ((dmcComp K W).nonneg u' y)) (Finset.mem_univ u)
    exact (mul_pos hpu_pos hKW_pos).trans_le hle
  have hratio : PU.pmf u * (dmcComp K W).trans u y /
      (PU.pmf u * (outDist W (outDist K PU)).pmf y) =
      (dmcComp K W).trans u y / (outDist W (outDist K PU)).pmf y := by field_simp [hpu_pos.ne']
  rw [hratio, Real.log_div hKW_pos.ne' hout_pos.ne', Real.log_div hKW_pos.ne' hW0_pos.ne',
    Real.log_div hout_pos.ne' hW0_pos.ne']
  ring

/-- Elementary inequality `(1 + u) log(1 + u) - u ≤ u^2` for `u ≥ -1/2`. -/
lemma one_add_mul_log_sub_le_sq {u : ℝ} (hu : -(1 : ℝ) / 2 ≤ u) :
    (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith
  have hlog : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  by_cases hu0 : 0 ≤ u
  · have := mul_le_mul_of_nonneg_left hlog hpos.le
    nlinarith
  · have hlog' : Real.log (1 + u) ≥ u / (1 + u) := by
      have hinv : 0 < (1 + u)⁻¹ := inv_pos.mpr hpos
      have := Real.log_le_sub_one_of_pos hinv
      rw [Real.log_inv] at this
      have h1 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hpos.ne']; ring
      linarith
    -- Actually for `-1/2 ≤ u < 0`, `(1 + u) log(1 + u) - u ≤ (1 + u) u - u = u^2`!
    -- Wait: `(1 + u) > 0` and `log(1 + u) ≤ u`, so `(1 + u) log(1 + u) ≤ (1 + u) u = u + u^2` ALWAYS!
    have := mul_le_mul_of_nonneg_left hlog hpos.le
    nlinarith

/-- Even simpler: `(1 + u) log(1 + u) - u ≤ u^2` holds for ALL `u > -1`! -/
lemma one_add_mul_log_sub_le_sq_of_gt {u : ℝ} (hu : -1 < u) :
    (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 := by
  have hpos : 0 < 1 + u := by linarith
  have hlog : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have := mul_le_mul_of_nonneg_left hlog hpos.le
  nlinarith

/-- Upper bound `D((1-t)Q_0 + t P ‖ Q_0) ≤ t^2 χ²(P ‖ Q_0)` for all `t ∈ [0, 1]` when `P ≪ Q_0`! -/
theorem klNats_mix_le_sq_mul_chi2 (P Q : ProbDist Y) (hac : AbsCont P Q)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klNats (mixDist t ht0 ht1 Q P) Q ≤ t ^ 2 * chi2 P Q := by
  by_cases ht : t = 0
  · subst ht
    have hmix : mixDist 0 le_rfl (by norm_num) Q P = Q := by
      apply probDist_ext; intro y; simp
    rw [hmix, klNats_self]
    simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  rw [klNats_eq_sum]
  have hsub : (∑ y : Y, ((mixDist t ht0 ht1 Q P).pmf y - Q.pmf y)) = 0 := by
    rw [Finset.sum_sub_distrib, (mixDist t ht0 ht1 Q P).sum_one, Q.sum_one, sub_self]
  have hkl : (∑ y : Y, if (mixDist t ht0 ht1 Q P).pmf y ≤ 0 then 0 else
      (mixDist t ht0 ht1 Q P).pmf y * Real.log ((mixDist t ht0 ht1 Q P).pmf y / Q.pmf y)) =
      ∑ y : Y, ((if (mixDist t ht0 ht1 Q P).pmf y ≤ 0 then 0 else
        (mixDist t ht0 ht1 Q P).pmf y * Real.log ((mixDist t ht0 ht1 Q P).pmf y / Q.pmf y)) -
        ((mixDist t ht0 ht1 Q P).pmf y - Q.pmf y)) := by
    rw [Finset.sum_sub_distrib, hsub, sub_zero]
  rw [hkl, chi2, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hQy : Q.pmf y ≤ 0
  · have hQ0 : Q.pmf y = 0 := le_antisymm hQy (Q.nonneg y)
    have hP0 : P.pmf y = 0 := hac y hQ0
    simp [hQ0, hP0]
  · have hQpos : 0 < Q.pmf y := lt_of_not_ge hQy
    simp only [hQy, ↓reduceIte]
    set u : ℝ := t * ((P.pmf y - Q.pmf y) / Q.pmf y)
    have hmix_eq : (mixDist t ht0 ht1 Q P).pmf y = Q.pmf y * (1 + u) := by
      simp only [mixDist_pmf, u]
      field_simp [hQpos.ne']
      ring
    have hu_ge : -1 ≤ u := by
      have h1 : 0 ≤ (mixDist t ht0 ht1 Q P).pmf y := (mixDist t ht0 ht1 Q P).nonneg y
      rw [hmix_eq] at h1
      nlinarith
    have hsq : t ^ 2 * ((P.pmf y - Q.pmf y) ^ 2 / Q.pmf y) = Q.pmf y * u ^ 2 := by
      simp only [u]; field_simp [hQpos.ne']
    rw [hsq]
    by_cases hmix0 : (mixDist t ht0 ht1 Q P).pmf y ≤ 0
    · have hm0 : (mixDist t ht0 ht1 Q P).pmf y = 0 :=
        le_antisymm hmix0 ((mixDist t ht0 ht1 Q P).nonneg y)
      have hu1 : u = -1 := by
        rw [hmix_eq] at hm0
        have := (mul_eq_zero.mp hm0).resolve_left hQpos.ne'
        linarith
      simp only [hm0, le_refl, ↓reduceIte, zero_sub, neg_neg, hu1]
      nlinarith
    · have hmpos : 0 < (mixDist t ht0 ht1 Q P).pmf y := lt_of_not_ge hmix0
      have hu_gt : -1 < u := by
        rw [hmix_eq] at hmpos
        nlinarith
      simp only [hmix0, ↓reduceIte]
      have hratio : (mixDist t ht0 ht1 Q P).pmf y / Q.pmf y = 1 + u := by
        rw [hmix_eq]; field_simp [hQpos.ne']
      rw [hratio, hmix_eq]
      have hineq := one_add_mul_log_sub_le_sq_of_gt hu_gt
      have hmul := mul_le_mul_of_nonneg_left hineq hQpos.le
      nlinarith

/-- **Lemma 1, Part 1 (Convexity):** If `A ⪰_ln B`, then `p ↦ D_A(p) - D_B(p)` is convex on `Δ(𝒳)`. -/
theorem lemma1_lessNoisy_convex (WA : DMC X A) (WB : DMC X B) (x0 : X)
    (hacA : ∀ x, AbsCont (dmcRow WA x) (dmcRow WA x0))
    (hacB : ∀ x, AbsCont (dmcRow WB x) (dmcRow WB x0))
    (hln : LessNoisy WA WB)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist X) :
    divFunc WA x0 (mixDist t ht0 ht1 p q) - divFunc WB x0 (mixDist t ht0 ht1 p q) ≤
      (1 - t) * (divFunc WA x0 p - divFunc WB x0 p) + t * (divFunc WA x0 q - divFunc WB x0 q) := by
  let PU : ProbDist (Fin 2) :=
    { pmf := fun i => if i = 0 then 1 - t else t
      nonneg := fun i => by fin_cases i <;> simp <;> linarith
      sum_one := by simp [Fin.sum_univ_two] }
  let K : DMC (Fin 2) X :=
    { trans := fun i x => if i = 0 then p.pmf x else q.pmf x
      nonneg := fun i x => by fin_cases i <;> simp [p.nonneg, q.nonneg]
      sum_one := fun i => by fin_cases i <;> simp [p.sum_one, q.sum_one] }
  have hout : outDist K PU = mixDist t ht0 ht1 p q := by
    apply probDist_ext; intro x
    simp [outDist_pmf, Fin.sum_univ_two, PU, K, mixDist_pmf]
  have hrow0 : dmcRow K 0 = p := by congr
  have hrow1 : dmcRow K 1 = q := by congr
  have hA := miNats_markov_eq_exp_divFunc_sub WA x0 hacA PU K
  have hB := miNats_markov_eq_exp_divFunc_sub WB x0 hacB PU K
  rw [Fin.sum_univ_two, hrow0, hrow1, hout] at hA hB
  simp only [PU, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hA hB
  have hI := hln 2 PU K
  linarith

/-- **Lemma 1, Part 1 (Nonnegativity):** If `A ⪰_ln B`, then `D_A(p) ≥ D_B(p)` for all `p ∈ Δ(𝒳)`. -/
theorem lemma1_lessNoisy_nonneg [DecidableEq X] (WA : DMC X A) (WB : DMC X B) (x0 : X)
    (hacA : ∀ x, AbsCont (dmcRow WA x) (dmcRow WA x0))
    (hacB : ∀ x, AbsCont (dmcRow WB x) (dmcRow WB x0))
    (hln : LessNoisy WA WB) (p : ProbDist X) :
    divFunc WB x0 p ≤ divFunc WA x0 p := by
  by_contra hlt
  push Not at hlt
  set gap : ℝ := divFunc WB x0 p - divFunc WA x0 p
  have hgap : 0 < gap := sub_pos.mpr hlt
  set C : ℝ := chi2 (outDist WB p) (dmcRow WB x0) + 1
  have hC : 0 < C := by
    have := chi2_nonneg (outDist WB p) (dmcRow WB x0)
    linarith
  set ε : ℝ := min (1 / 2) (gap / (2 * C))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hgap (by positivity))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hconv := lemma1_lessNoisy_convex WA WB x0 hacA hacB hln ε hε0.le hε1 (pointMass x0) p
  rw [divFunc_pointMass_self WA x0, divFunc_pointMass_self WB x0, sub_self, mul_zero, zero_add] at hconv
  have hA0 : 0 ≤ divFunc WA x0 (mixDist ε hε0.le hε1 (pointMass x0) p) :=
    divFunc_nonneg WA x0 hacA _
  have hBup : divFunc WB x0 (mixDist ε hε0.le hε1 (pointMass x0) p) ≤
      ε ^ 2 * chi2 (outDist WB p) (dmcRow WB x0) := by
    rw [divFunc, outDist_mix, outDist_pointMass]
    exact klNats_mix_le_sq_mul_chi2 (outDist WB p) (dmcRow WB x0)
      (absCont_outDist_of_rows WB x0 hacB p) ε hε0.le hε1
  have hεle : ε ≤ gap / (2 * C) := min_le_right _ _
  have h1 : ε * gap ≤ ε ^ 2 * chi2 (outDist WB p) (dmcRow WB x0) := by
    have : ε * (divFunc WA x0 p - divFunc WB x0 p) = -(ε * gap) := by simp [gap]; ring
    linarith
  have h2 : gap ≤ ε * chi2 (outDist WB p) (dmcRow WB x0) := by
    exact le_of_mul_le_mul_left (by nlinarith : ε * gap ≤ ε * (ε * chi2 (outDist WB p) (dmcRow WB x0))) hε0
  have h3 : ε * chi2 (outDist WB p) (dmcRow WB x0) ≤ gap / 2 := by
    have hchi : chi2 (outDist WB p) (dmcRow WB x0) ≤ C := by simp [C]
    calc ε * chi2 (outDist WB p) (dmcRow WB x0)
        ≤ (gap / (2 * C)) * C := mul_le_mul hεle hchi (chi2_nonneg _ _) (by positivity)
      _ = gap / 2 := by field_simp [hC.ne']
  linarith

/-- **Lemma 1, Part 2:** If `A ⪰_mc B`, then `p · d_A - D_A(p) ≥ p · d_B - D_B(p)` for all `p ∈ Δ(𝒳)`. -/
theorem lemma1_moreCapable (WA : DMC X A) (WB : DMC X B) (x0 : X)
    (hacA : ∀ x, AbsCont (dmcRow WA x) (dmcRow WA x0))
    (hacB : ∀ x, AbsCont (dmcRow WB x) (dmcRow WB x0))
    (hmc : MoreCapable WA WB) (p : ProbDist X) :
    (∑ x : X, p.pmf x * dFunc WB x0 x) - divFunc WB x0 p ≤
      (∑ x : X, p.pmf x * dFunc WA x0 x) - divFunc WA x0 p := by
  rw [← miNats_eq_dot_sub_divFunc WA x0 hacA p, ← miNats_eq_dot_sub_divFunc WB x0 hacB p]
  exact hmc p

end ChannelsAndPreorders

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
