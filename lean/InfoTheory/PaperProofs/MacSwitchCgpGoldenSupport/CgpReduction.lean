import InfoTheory.PaperProofs.MacSwitchCgpGoldenSupport.IgpBound

/-!
# Reduction of CGP and IGP Sum-Rate Bounds to the Slice Inequalities

Formalizes Steps 1–3 of the CGP upper bound and the IGP upper bound for arbitrary finite
auxiliary alphabets `(U₀, U₁, U₂)`:
- Step 1 (functional representation): replacing randomized encoders by deterministic encoders
  on `U₁' = U₁ × Bool × Bool` and `U₂' = U₂ × Bool × Bool` preserves `I(·; S)` and does not
  decrease `I(·; Y)`, hence does not decrease `a3Bound` or `a4Bound`.
- Step 2 (slices): for deterministic encoders, `a3Bound ≤ H(Y|U₀) - H(S|U₀) + H(S|U₀,V₁,V₂,Y)`
  and `a4Bound ≤ H(Y) - H(S) + H(S|U₀,V₁,V₂,Y)`.
- Step 3 (averaging & disintegration): `(a3Bound + a4Bound) / 2 ≤ log₂ φ` for every `CgpLaw`,
  and `a3Bound ≤ log₂(3/2)` when `U₀` is constant (`[Subsingleton U₀]`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.MacSwitchCgpGolden

/-! ### General `ProbDist` and entropy helpers -/

lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) :
    P = Q := by
  cases P; cases Q; congr; exact funext h

lemma probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  apply probDist_ext
  intro c
  simp only [ProbDist.map, Function.comp_apply]
  have h1 : ∀ b : β,
      (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
      ∑ a : α, if g b = c ∧ f a = b then P.pmf a else 0 := by
    intro b
    by_cases hgb : g b = c
    · simp [hgb]
    · simp [hgb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map id = P := by
  classical
  apply probDist_ext
  intro a
  simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_fst_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.fst = P.map Prod.fst := by
  classical
  apply probDist_ext
  intro a
  simp only [ProbDist.fst, ProbDist.map]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) :
    P.snd = P.map Prod.snd := by
  classical
  apply probDist_ext
  intro b
  simp only [ProbDist.snd, ProbDist.map]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shannonEntropy_map_pair_det {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (g : α → β) :
    shannonEntropy (P.map (fun a => (a, g a))) = shannonEntropy P := by
  classical
  unfold shannonEntropy ProbDist.map
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a)]
  · congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hne
    rw [Finset.sum_eq_zero fun a' _ => by
      split_ifs with h
      · exact absurd ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2) hne.symm
      · rfl, negPLogP_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma shannonEntropy_map_det_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    shannonEntropy (P.map (fun a => (f a, g (f a)))) = shannonEntropy (P.map f) := by
  have hcomp : P.map (fun a => (f a, g (f a))) = (P.map f).map (fun b => (b, g b)) :=
    (probDist_map_comp P f (fun b => (b, g b))).symm
  rw [hcomp, shannonEntropy_map_pair_det]

/-- Conditioning on a finer variable reduces entropy: `H(X | Z) ≤ H(X | f(Z))`. -/
lemma condEntropy_le_of_map {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist α) (X : α → β) (Z : α → γ) (f : γ → δ) :
    condEntropy (P.map (fun a => (X a, Z a))) ≤ condEntropy (P.map (fun a => (X a, f (Z a)))) := by
  let Q : ProbDist (β × γ × δ) := P.map (fun a => (X a, Z a, f (Z a)))
  have hcmi := condMutualInfo_nonneg Q
  unfold condMutualInfo at hcmi
  dsimp only at hcmi
  have h1 : Q.map (fun t => (t.1, t.2.2)) = P.map (fun a => (X a, f (Z a))) := by
    rw [probDist_map_comp]; rfl
  have h2 : Q.map (fun t => (t.2.1, t.2.2)) = P.map (fun a => (Z a, f (Z a))) := by
    rw [probDist_map_comp]; rfl
  have h3 : Q.map (fun t => t.2.2) = P.map (fun a => f (Z a)) := by
    rw [probDist_map_comp]; rfl
  have hQ_ent : shannonEntropy Q = shannonEntropy (P.map (fun a => (X a, Z a))) := by
    let e : (β × γ × δ) ≃ ((β × γ) × δ) := (Equiv.prodAssoc β γ δ).symm
    have hQe : Q.map e = P.map (fun a => ((X a, Z a), f (Z a))) := by
      rw [probDist_map_comp]; rfl
    rw [← shannonEntropy_map_equiv e Q, hQe]
    exact shannonEntropy_map_det_right P (fun a => (X a, Z a)) (fun p => f p.2)
  have h2_ent : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = shannonEntropy (P.map Z) := by
    rw [h2]
    exact shannonEntropy_map_det_right P Z f
  rw [h1, h2_ent, hQ_ent, h3] at hcmi
  unfold condEntropy
  rw [probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]
  change shannonEntropy (P.map fun a => (X a, Z a)) - shannonEntropy (P.map Z) ≤
    shannonEntropy (P.map fun a => (X a, f (Z a))) - shannonEntropy (P.map fun a => f (Z a))
  linarith

/-- Key `negMulLog` scaling identity:
    `∑ c, negMulLog (p * Q(c)) = negMulLog p + p * ∑ c, negMulLog (Q(c))`. -/
lemma sum_negMulLog_mul {γ : Type*} [Fintype γ] {p : ℝ} (hp : 0 ≤ p) (Q : ProbDist γ) :
    ∑ c : γ, Real.negMulLog (p * Q.pmf c) =
      Real.negMulLog p + p * ∑ c : γ, Real.negMulLog (Q.pmf c) := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · have hterm : ∀ c : γ,
        Real.negMulLog (p * Q.pmf c) =
          Real.negMulLog p * Q.pmf c + p * Real.negMulLog (Q.pmf c) := by
      intro c
      rcases (Q.nonneg c).eq_or_lt with hc0 | hc_pos
      · rw [← hc0]; simp
      · unfold Real.negMulLog
        rw [Real.log_mul hp_pos.ne' hc_pos.ne']
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Q.sum_one, mul_one]

/-- Adding conditionally independent noise `K(b, ·)` does not change `H(A | B)`. -/
lemma condEntropy_add_indep_noise {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (K : β → ProbDist γ)
    (Pext : ProbDist (α × β × γ))
    (hpmf : ∀ a b c, Pext.pmf (a, b, c) = P.pmf (a, b) * (K b).pmf c) :
    shannonEntropy Pext - shannonEntropy (Pext.map (fun t => (t.2.1, t.2.2))) =
      shannonEntropy P - shannonEntropy P.snd := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : (shannonEntropy Pext - shannonEntropy (Pext.map (fun t => (t.2.1, t.2.2)))) * Real.log 2 =
      (shannonEntropy P - shannonEntropy P.snd) * Real.log 2 by
    exact mul_right_cancel₀ hlog2.ne' h
  rw [sub_mul, sub_mul, shannonEntropy_mul_log_two, shannonEntropy_mul_log_two,
    shannonEntropy_mul_log_two, shannonEntropy_mul_log_two]
  have hPext : ∑ t : α × β × γ, Real.negMulLog (Pext.pmf t) =
      (∑ ab : α × β, Real.negMulLog (P.pmf ab)) +
      ∑ b : β, P.snd.pmf b * ∑ c : γ, Real.negMulLog ((K b).pmf c) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpmf]
    have hinner : ∀ a : α, ∀ b : β,
        ∑ c : γ, Real.negMulLog (P.pmf (a, b) * (K b).pmf c) =
          Real.negMulLog (P.pmf (a, b)) + P.pmf (a, b) * ∑ c : γ, Real.negMulLog ((K b).pmf c) :=
      fun a b => sum_negMulLog_mul (P.nonneg (a, b)) (K b)
    simp_rw [hinner, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]; rfl
  have hBC_pmf : ∀ b : β, ∀ c : γ,
      (Pext.map (fun t => (t.2.1, t.2.2))).pmf (b, c) = P.snd.pmf b * (K b).pmf c := by
    classical
    intro b c
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hpmf]
    have hinner : ∀ a : α,
        ∑ b' : β, ∑ c' : γ, (if (b', c') = (b, c) then P.pmf (a, b') * (K b').pmf c' else 0) =
          P.pmf (a, b) * (K b).pmf c := by
      intro a
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_mul]
    rfl
  have hBC : ∑ bc : β × γ, Real.negMulLog ((Pext.map (fun t => (t.2.1, t.2.2))).pmf bc) =
      (∑ b : β, Real.negMulLog (P.snd.pmf b)) +
      ∑ b : β, P.snd.pmf b * ∑ c : γ, Real.negMulLog ((K b).pmf c) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hBC_pmf]
    have hinner : ∀ b : β,
        ∑ c : γ, Real.negMulLog (P.snd.pmf b * (K b).pmf c) =
          Real.negMulLog (P.snd.pmf b) + P.snd.pmf b * ∑ c : γ, Real.negMulLog ((K b).pmf c) :=
      fun b => sum_negMulLog_mul (P.snd.nonneg b) (K b)
    simp_rw [hinner, Finset.sum_add_distrib]
  linarith

/-- Conditional distribution of `α` given `b : β` (when `P.snd.pmf b > 0`). -/
noncomputable def condDist {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (b : β) (hb : 0 < P.snd.pmf b) : ProbDist α where
  pmf := fun a => P.pmf (a, b) / P.snd.pmf b
  nonneg := fun a => div_nonneg (P.nonneg (a, b)) hb.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self hb.ne'

/-- Disintegration of conditional entropy: `H(A | B) = ∑_b P(b) H(A | B = b)`. -/
lemma condEntropy_disintegrate {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    condEntropy P =
      ∑ b : β, if hb : 0 < P.snd.pmf b then P.snd.pmf b * shannonEntropy (condDist P b hb) else 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : condEntropy P * Real.log 2 =
      (∑ b : β, if hb : 0 < P.snd.pmf b then P.snd.pmf b * shannonEntropy (condDist P b hb) else 0) *
        Real.log 2 by
    exact mul_right_cancel₀ hlog2.ne' h
  unfold condEntropy
  rw [sub_mul, shannonEntropy_mul_log_two, shannonEntropy_mul_log_two,
    Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < P.snd.pmf b
  · simp only [hb, ↓reduceDIte]
    rw [mul_assoc, shannonEntropy_mul_log_two]
    have hmul : ∀ a : α, P.pmf (a, b) = P.snd.pmf b * (condDist P b hb).pmf a := fun a => by
      simp [condDist, mul_div_cancel₀ _ hb.ne']
    simp_rw [hmul]
    rw [sum_negMulLog_mul hb.le (condDist P b hb)]
    ring
  · simp only [hb, ↓reduceDIte, zero_mul]
    have hb0 : P.snd.pmf b = 0 := le_antisymm (not_lt.mp hb) (P.snd.nonneg b)
    have ha0 : ∀ a : α, P.pmf (a, b) = 0 := fun a => by
      have hle : P.pmf (a, b) ≤ P.snd.pmf b :=
        Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
      linarith [P.nonneg (a, b)]
    simp [hb0, ha0]

/-! ### Step 1: Functional representation (deterministic encoders) -/

/-- Conditional distribution of `X` given `u` for a joint distribution `P : ProbDist (U × Bool)`. -/
noncomputable def condBoolOfPair {U : Type*} [Fintype U]
    (P : ProbDist (U × Bool)) (u : U) : ProbDist Bool :=
  if h : 0 < P.fst.pmf u then
    { pmf := fun x => P.pmf (u, x) / P.fst.pmf u
      nonneg := fun x => div_nonneg (P.nonneg (u, x)) h.le
      sum_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else
    ProbDist.bernoulli 0 le_rfl (by norm_num)

lemma fst_mul_condBoolOfPair {U : Type*} [Fintype U]
    (P : ProbDist (U × Bool)) (u : U) (x : Bool) :
    P.fst.pmf u * (condBoolOfPair P u).pmf x = P.pmf (u, x) := by
  unfold condBoolOfPair
  split_ifs with h
  · dsimp only; exact mul_div_cancel₀ _ h.ne'
  · have hu0 : P.fst.pmf u = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg u)
    have hux0 : P.pmf (u, x) = 0 := by
      have hle : P.pmf (u, x) ≤ P.fst.pmf u :=
        Finset.single_le_sum (fun x' _ => P.nonneg (u, x')) (Finset.mem_univ x)
      linarith [P.nonneg (u, x)]
    rw [hu0, zero_mul, hux0]

/-- Deterministic-encoder lift of a `CgpLaw U₀ U₁ U₂` onto `U₁' = U₁ × Bool × Bool` and
    `U₂' = U₂ × Bool × Bool`, where `X₁ = if s then w₁ else w₀` and `X₂ = if s then z₁ else z₀`. -/
noncomputable def CgpLaw.detLift {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) : CgpLaw U₀ (U₁ × Bool × Bool) (U₂ × Bool × Bool) where
  pU0 := L.pU0
  pU1X1 := fun u0 s =>
    { pmf := fun ⟨⟨u1, w0, w1⟩, x1⟩ =>
        if x1 = (if s then w1 else w0) then
          (L.pU1X1 u0 s).fst.pmf u1 *
          (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
          (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1
        else 0
      nonneg := fun ⟨⟨u1, w0, w1⟩, x1⟩ => by
        dsimp only
        by_cases hx : x1 = (if s then w1 else w0)
        · simp only [hx, ↓reduceIte]
          exact mul_nonneg (mul_nonneg ((L.pU1X1 u0 s).fst.nonneg u1)
            ((condBoolOfPair (L.pU1X1 u0 false) u1).nonneg w0))
            ((condBoolOfPair (L.pU1X1 u0 true) u1).nonneg w1)
        · simp only [hx, ↓reduceIte, le_rfl]
      sum_one := by
        simp_rw [Fintype.sum_prod_type]
        have hinner : ∀ (u1 : U₁) (w0 w1 : Bool),
            (∑ x1 : Bool,
              if x1 = (if s then w1 else w0) then
                (L.pU1X1 u0 s).fst.pmf u1 *
                (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1
              else 0) =
            (L.pU1X1 u0 s).fst.pmf u1 *
            (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
            (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1 := by
          intro u1 w0 w1
          rw [Finset.sum_eq_single (if s then w1 else w0)]
          · simp
          · intro x1 _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one,
          ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
        exact (L.pU1X1 u0 s).fst.sum_one }
  pU2X2 := fun u0 s =>
    { pmf := fun ⟨⟨u2, z0, z1⟩, x2⟩ =>
        if x2 = (if s then z1 else z0) then
          (L.pU2X2 u0 s).fst.pmf u2 *
          (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
          (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1
        else 0
      nonneg := fun ⟨⟨u2, z0, z1⟩, x2⟩ => by
        dsimp only
        by_cases hx : x2 = (if s then z1 else z0)
        · simp only [hx, ↓reduceIte]
          exact mul_nonneg (mul_nonneg ((L.pU2X2 u0 s).fst.nonneg u2)
            ((condBoolOfPair (L.pU2X2 u0 false) u2).nonneg z0))
            ((condBoolOfPair (L.pU2X2 u0 true) u2).nonneg z1)
        · simp only [hx, ↓reduceIte, le_rfl]
      sum_one := by
        simp_rw [Fintype.sum_prod_type]
        have hinner : ∀ (u2 : U₂) (z0 z1 : Bool),
            (∑ x2 : Bool,
              if x2 = (if s then z1 else z0) then
                (L.pU2X2 u0 s).fst.pmf u2 *
                (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
                (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1
              else 0) =
            (L.pU2X2 u0 s).fst.pmf u2 *
            (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
            (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1 := by
          intro u2 z0 z1
          rw [Finset.sum_eq_single (if s then z1 else z0)]
          · simp
          · intro x2 _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one,
          ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
        exact (L.pU2X2 u0 s).fst.sum_one }

lemma detLift_marginal_proj {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    L.detLift.joint.map (fun ⟨s, u0, u1', u2', x1, x2⟩ => (s, u0, u1'.1, u2'.1, x1, x2)) =
      L.joint := by
  classical
  apply probDist_ext
  intro ⟨s, u0, u1, u2, x1, x2⟩
  simp only [ProbDist.map, CgpLaw.joint, CgpLaw.detLift]
  simp_rw [Fintype.sum_prod_type]
  have h1 : ∀ u0' : U₀, ∀ s' : Bool,
      ∑ u1' : U₁, ∑ w0 : Bool, ∑ w1 : Bool, ∑ u2' : U₂, ∑ z0 : Bool, ∑ z1 : Bool,
      ∑ x1' : Bool, ∑ x2' : Bool,
        (if (s', u0', u1', u2', x1', x2') = (s, u0, u1, u2, x1, x2) then
          (1 / 2 : ℝ) * (L.pU0 s').pmf u0' *
            (if x1' = (if s' then w1 else w0) then
              (L.pU1X1 u0' s').fst.pmf u1' *
              (condBoolOfPair (L.pU1X1 u0' false) u1').pmf w0 *
              (condBoolOfPair (L.pU1X1 u0' true) u1').pmf w1
            else 0) *
            (if x2' = (if s' then z1 else z0) then
              (L.pU2X2 u0' s').fst.pmf u2' *
              (condBoolOfPair (L.pU2X2 u0' false) u2').pmf z0 *
              (condBoolOfPair (L.pU2X2 u0' true) u2').pmf z1
            else 0)
        else 0) =
      if s' = s ∧ u0' = u0 then
        (1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).pmf (u1, x1) * (L.pU2X2 u0 s).pmf (u2, x2)
      else 0 := by
    intro u0' s'
    by_cases hs : s' = s ∧ u0' = u0
    · obtain ⟨rfl, rfl⟩ := hs
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single u1]
      · have hw1 : ∑ w0 : Bool, ∑ w1 : Bool,
            (if x1 = (if s' then w1 else w0) then
              (L.pU1X1 u0' s').fst.pmf u1 *
              (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 *
              (condBoolOfPair (L.pU1X1 u0' true) u1).pmf w1
            else 0) = (L.pU1X1 u0' s').pmf (u1, x1) := by
          cases s'
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Finset.sum_eq_single x1]
            · simp only [↓reduceIte, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
              exact fst_mul_condBoolOfPair (L.pU1X1 u0' false) u1 x1
            · intro w0 _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [↓reduceIte]
            rw [Finset.sum_comm, Finset.sum_eq_single x1]
            · simp only [↓reduceIte]
              have : ∀ w0 : Bool,
                  (L.pU1X1 u0' true).fst.pmf u1 *
                    (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 *
                    (condBoolOfPair (L.pU1X1 u0' true) u1).pmf x1 =
                  ((L.pU1X1 u0' true).fst.pmf u1 *
                    (condBoolOfPair (L.pU1X1 u0' true) u1).pmf x1) *
                    (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 := fun _ => by ring
              simp_rw [this, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
              exact fst_mul_condBoolOfPair (L.pU1X1 u0' true) u1 x1
            · intro w1 _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hw2 : ∑ z0 : Bool, ∑ z1 : Bool,
            (if x2 = (if s' then z1 else z0) then
              (L.pU2X2 u0' s').fst.pmf u2 *
              (condBoolOfPair (L.pU2X2 u0' false) u2).pmf z0 *
              (condBoolOfPair (L.pU2X2 u0' true) u2).pmf z1
            else 0) = (L.pU2X2 u0' s').pmf (u2, x2) := by
          cases s'
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [Finset.sum_eq_single x2]
            · simp only [↓reduceIte, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
              exact fst_mul_condBoolOfPair (L.pU2X2 u0' false) u2 x2
            · intro z0 _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [↓reduceIte]
            rw [Finset.sum_comm, Finset.sum_eq_single x2]
            · simp only [↓reduceIte]
              have : ∀ z0 : Bool,
                  (L.pU2X2 u0' true).fst.pmf u2 *
                    (condBoolOfPair (L.pU2X2 u0' false) u2).pmf z0 *
                    (condBoolOfPair (L.pU2X2 u0' true) u2).pmf x2 =
                  ((L.pU2X2 u0' true).fst.pmf u2 *
                    (condBoolOfPair (L.pU2X2 u0' true) u2).pmf x2) *
                    (condBoolOfPair (L.pU2X2 u0' false) u2).pmf z0 := fun _ => by ring
              simp_rw [this, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
              exact fst_mul_condBoolOfPair (L.pU2X2 u0' true) u2 x2
            · intro z1 _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hstep : ∀ w0 w1 : Bool,
            (∑ u2' : U₂, ∑ z0 : Bool, ∑ z1 : Bool, ∑ x1' : Bool, ∑ x2' : Bool,
              if (s', u0', u1, u2', x1', x2') = (s', u0', u1, u2, x1, x2) then
                (1 / 2 : ℝ) * (L.pU0 s').pmf u0' *
                  (if x1' = (if s' then w1 else w0) then
                    (L.pU1X1 u0' s').fst.pmf u1 *
                    (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 *
                    (condBoolOfPair (L.pU1X1 u0' true) u1).pmf w1
                  else 0) *
                  (if x2' = (if s' then z1 else z0) then
                    (L.pU2X2 u0' s').fst.pmf u2' *
                    (condBoolOfPair (L.pU2X2 u0' false) u2').pmf z0 *
                    (condBoolOfPair (L.pU2X2 u0' true) u2').pmf z1
                  else 0)
              else 0) =
            (1 / 2 : ℝ) * (L.pU0 s').pmf u0' *
              (if x1 = (if s' then w1 else w0) then
                (L.pU1X1 u0' s').fst.pmf u1 *
                (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 *
                (condBoolOfPair (L.pU1X1 u0' true) u1).pmf w1
              else 0) *
              (L.pU2X2 u0' s').pmf (u2, x2) := by
          intro w0 w1
          rw [Finset.sum_eq_single u2]
          · simp_rw [Prod.mk.injEq, true_and]
            have hcollapse : ∀ z0 z1 : Bool,
                (∑ x1' : Bool, ∑ x2' : Bool,
                  if x1' = x1 ∧ x2' = x2 then
                    (1 / 2 : ℝ) * (L.pU0 s').pmf u0' *
                      (if x1' = (if s' then w1 else w0) then
                        (L.pU1X1 u0' s').fst.pmf u1 *
                        (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 *
                        (condBoolOfPair (L.pU1X1 u0' true) u1).pmf w1
                      else 0) *
                      (if x2' = (if s' then z1 else z0) then
                        (L.pU2X2 u0' s').fst.pmf u2 *
                        (condBoolOfPair (L.pU2X2 u0' false) u2).pmf z0 *
                        (condBoolOfPair (L.pU2X2 u0' true) u2).pmf z1
                      else 0)
                  else 0) =
                ((1 / 2 : ℝ) * (L.pU0 s').pmf u0' *
                  (if x1 = (if s' then w1 else w0) then
                    (L.pU1X1 u0' s').fst.pmf u1 *
                    (condBoolOfPair (L.pU1X1 u0' false) u1).pmf w0 *
                    (condBoolOfPair (L.pU1X1 u0' true) u1).pmf w1
                  else 0)) *
                  (if x2 = (if s' then z1 else z0) then
                    (L.pU2X2 u0' s').fst.pmf u2 *
                    (condBoolOfPair (L.pU2X2 u0' false) u2).pmf z0 *
                    (condBoolOfPair (L.pU2X2 u0' true) u2).pmf z1
                  else 0) := by
              intro z0 z1
              rw [Finset.sum_eq_single x1]
              · rw [Finset.sum_eq_single x2]
                · simp
                · intro x2' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x1' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hcollapse, ← Finset.mul_sum, hw2]
          · intro u2' _ hne
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum, hw1]
      · intro u1' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun u1' _ => Finset.sum_eq_zero fun w0 _ =>
        Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun u2' _ =>
        Finset.sum_eq_zero fun z0 _ => Finset.sum_eq_zero fun z1 _ =>
        Finset.sum_eq_zero fun x1' _ => Finset.sum_eq_zero fun x2' _ => ?_
      have hne : (s', u0', u1', u2', x1', x2') ≠ (s, u0, u1, u2, x1, x2) := by
        intro h; simp only [Prod.mk.injEq] at h; exact hs ⟨h.1, h.2.1⟩
      simp only [hne, ↓reduceIte]
  simp_rw [h1]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single u0]
    · simp
    · intro u0' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Step 1: `detLift` preserves `H(S | U₀, U₁, U₂)`. -/
lemma detLift_condEnt_S_eq {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    shannonEntropy (L.detLift.joint.map fun ⟨s, u0, u1', u2', _, _⟩ => (s, (u0, u1', u2'))) -
      shannonEntropy (L.detLift.joint.map fun ⟨_, u0, u1', u2', _, _⟩ => (u0, u1', u2')) =
    shannonEntropy (L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) -
      shannonEntropy (L.joint.map fun ⟨_, u0, u1, u2, _, _⟩ => (u0, u1, u2)) := by
  classical
  -- Re-index `(s, (u0, (u1, w0, w1), (u2, z0, z1)))` as `(s, (u0, u1, u2), (w0, w1, z0, z1))`
  let e1 : (Bool × (U₀ × (U₁ × Bool × Bool) × (U₂ × Bool × Bool))) ≃
      (Bool × (U₀ × U₁ × U₂) × (Bool × Bool × Bool × Bool)) :=
    { toFun := fun ⟨s, u0, ⟨u1, w0, w1⟩, ⟨u2, z0, z1⟩⟩ => (s, (u0, u1, u2), (w0, w1, z0, z1))
      invFun := fun ⟨s, ⟨u0, u1, u2⟩, ⟨w0, w1, z0, z1⟩⟩ => (s, u0, (u1, w0, w1), (u2, z0, z1))
      left_inv := fun ⟨_, _, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  let e2 : (U₀ × (U₁ × Bool × Bool) × (U₂ × Bool × Bool)) ≃
      ((U₀ × U₁ × U₂) × (Bool × Bool × Bool × Bool)) :=
    { toFun := fun ⟨u0, ⟨u1, w0, w1⟩, ⟨u2, z0, z1⟩⟩ => ((u0, u1, u2), (w0, w1, z0, z1))
      invFun := fun ⟨⟨u0, u1, u2⟩, ⟨w0, w1, z0, z1⟩⟩ => (u0, (u1, w0, w1), (u2, z0, z1))
      left_inv := fun ⟨_, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  let P := L.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))
  let Pext := (L.detLift.joint.map fun ⟨s, u0, u1', u2', _, _⟩ => (s, (u0, u1', u2'))).map e1
  let K : (U₀ × U₁ × U₂) → ProbDist (Bool × Bool × Bool × Bool) := fun ⟨u0, u1, u2⟩ =>
    ((condBoolOfPair (L.pU1X1 u0 false) u1).prod (condBoolOfPair (L.pU1X1 u0 true) u1)).prod
      ((condBoolOfPair (L.pU2X2 u0 false) u2).prod (condBoolOfPair (L.pU2X2 u0 true) u2))
      |>.map fun ⟨⟨w0, w1⟩, ⟨z0, z1⟩⟩ => (w0, w1, z0, z1)
  have hP_pmf : ∀ s u0 u1 u2,
      P.pmf (s, (u0, u1, u2)) =
        (1 / 2 : ℝ) * (L.pU0 s).pmf u0 * (L.pU1X1 u0 s).fst.pmf u1 * (L.pU2X2 u0 s).fst.pmf u2 := by
    intro s u0 u1 u2
    simp only [P, ProbDist.map, CgpLaw.joint]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single u0]
      · rw [Finset.sum_eq_single u1]
        · rw [Finset.sum_eq_single u2]
          · simp only [↓reduceIte]
            simp_rw [← Finset.mul_sum]
            have h2 : ∑ x2 : Bool, (L.pU2X2 u0 s).pmf (u2, x2) = (L.pU2X2 u0 s).fst.pmf u2 := rfl
            have h1 : ∑ x1 : Bool, (L.pU1X1 u0 s).pmf (u1, x1) = (L.pU1X1 u0 s).fst.pmf u1 := rfl
            simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum, h1]
          · intro u2' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u1' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u0' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hK_pmf : ∀ u0 u1 u2 w0 w1 z0 z1,
      (K (u0, u1, u2)).pmf (w0, w1, z0, z1) =
        (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
        (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1 *
        (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
        (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1 := by
    intro u0 u1 u2 w0 w1 z0 z1
    simp only [K, ProbDist.map, ProbDist.prod]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w0]
    · rw [Finset.sum_eq_single w1]
      · rw [Finset.sum_eq_single z0]
        · rw [Finset.sum_eq_single z1]
          · simp; ring
          · intro z1' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z0' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w1' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w0' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPext_pmf : ∀ s b c, Pext.pmf (s, b, c) = P.pmf (s, b) * (K b).pmf c := by
    intro s ⟨u0, u1, u2⟩ ⟨w0, w1, z0, z1⟩
    rw [hP_pmf, hK_pmf]
    simp only [Pext, probDist_map_comp, Function.comp_apply, e1, Equiv.coe_fn_mk,
      ProbDist.map, CgpLaw.joint, CgpLaw.detLift]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single u0]
      · rw [Finset.sum_eq_single u1]
        · rw [Finset.sum_eq_single w0]
          · rw [Finset.sum_eq_single w1]
            · rw [Finset.sum_eq_single u2]
              · rw [Finset.sum_eq_single z0]
                · rw [Finset.sum_eq_single z1]
                  · simp only [↓reduceIte]
                    rw [Finset.sum_eq_single (if s then w1 else w0)]
                    · rw [Finset.sum_eq_single (if s then z1 else z0)]
                      · simp; ring
                      · intro x2' _ hne; simp [hne]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    · intro x1' _ hne; simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro z1' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro z0' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u2' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro w1' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro w0' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u1' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u0' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnoise := condEntropy_add_indep_noise P K Pext hPext_pmf
  have hlhs1 : shannonEntropy Pext =
      shannonEntropy (L.detLift.joint.map fun ⟨s, u0, u1', u2', _, _⟩ => (s, (u0, u1', u2'))) :=
    shannonEntropy_map_equiv e1 _
  have hlhs2 : shannonEntropy (Pext.map fun t => (t.2.1, t.2.2)) =
      shannonEntropy (L.detLift.joint.map fun ⟨_, u0, u1', u2', _, _⟩ => (u0, u1', u2')) := by
    have hcomp : Pext.map (fun t => (t.2.1, t.2.2)) =
        (L.detLift.joint.map fun ⟨_, u0, u1', u2', _, _⟩ => (u0, u1', u2')).map e2 := by
      simp only [Pext, probDist_map_comp]; rfl
    rw [hcomp, shannonEntropy_map_equiv e2]
  have hrhs2 : P.snd = L.joint.map fun ⟨_, u0, u1, u2, _, _⟩ => (u0, u1, u2) := by
    rw [probDist_snd_eq_map, probDist_map_comp]; rfl
  rw [hlhs1, hlhs2, hrhs2] at hnoise
  exact hnoise

private lemma cgpLaw_a3Bound_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (M : CgpLaw A B C) :
    M.a3Bound =
      (shannonEntropy (M.joint.map fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) -
       shannonEntropy (M.joint.map fun ⟨s, u0, _, _, _, _⟩ => (s, u0))) +
      (shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) -
       shannonEntropy (M.joint.map fun ⟨_, u0, u1, u2, _, _⟩ => (u0, u1, u2))) -
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (switchOut s x1 x2, (u0, u1, u2))) := by
  unfold CgpLaw.a3Bound condMutualInfo condEntropy
  simp only [probDist_snd_eq_map, probDist_map_comp, Function.comp_def]
  have eU12U0 : shannonEntropy (M.joint.map fun ⟨_, u0, u1, u2, _, _⟩ => ((u1, u2), u0)) =
      shannonEntropy (M.joint.map fun ⟨_, u0, u1, u2, _, _⟩ => (u0, u1, u2)) := by
    let e : ((B × C) × A) ≃ (A × B × C) :=
      { toFun := fun ⟨⟨u1, u2⟩, u0⟩ => (u0, u1, u2)
        invFun := fun ⟨u0, u1, u2⟩ => ((u1, u2), u0)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have eU12YU0 : shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
      ((u1, u2), switchOut s x1 x2, u0)) =
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (switchOut s x1 x2, (u0, u1, u2))) := by
    let e : ((B × C) × Bool × A) ≃ (Bool × (A × B × C)) :=
      { toFun := fun ⟨⟨u1, u2⟩, y, u0⟩ => (y, (u0, u1, u2))
        invFun := fun ⟨y, u0, u1, u2⟩ => ((u1, u2), y, u0)
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  have eU12SU0 : shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => ((u1, u2), s, u0)) =
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) := by
    let e : ((B × C) × Bool × A) ≃ (Bool × (A × B × C)) :=
      { toFun := fun ⟨⟨u1, u2⟩, s, u0⟩ => (s, (u0, u1, u2))
        invFun := fun ⟨s, u0, u1, u2⟩ => ((u1, u2), s, u0)
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  rw [eU12U0, eU12YU0, eU12SU0]
  ring

private lemma cgpLaw_a4Bound_eq {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (M : CgpLaw A B C) :
    M.a4Bound =
      (shannonEntropy (M.joint.map fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2) -
       shannonEntropy (M.joint.map fun ⟨s, _, _, _, _, _⟩ => s)) +
      (shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) -
       shannonEntropy (M.joint.map fun ⟨_, u0, u1, u2, _, _⟩ => (u0, u1, u2))) -
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (switchOut s x1 x2, (u0, u1, u2))) := by
  unfold CgpLaw.a4Bound mutualInfo condEntropy
  simp only [probDist_fst_eq_map, probDist_snd_eq_map, probDist_map_comp, Function.comp_def]
  have eY : shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
      ((u0, u1, u2), switchOut s x1 x2)) =
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (switchOut s x1 x2, (u0, u1, u2))) := by
    rw [← shannonEntropy_swap, probDist_map_comp]; congr 1
  have eS : shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => ((u0, u1, u2), s)) =
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) := by
    rw [← shannonEntropy_swap, probDist_map_comp]; congr 1
  rw [eY, eS]
  ring

/-- Step 1 summary: `L.a3Bound ≤ L.detLift.a3Bound` and `L.a4Bound ≤ L.detLift.a4Bound`. -/
lemma detLift_a3_a4_ge {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    L.a3Bound ≤ L.detLift.a3Bound ∧ L.a4Bound ≤ L.detLift.a4Bound := by
  have hproj := detLift_marginal_proj L
  have hS_cond := detLift_condEnt_S_eq L
  have hU0Y : L.detLift.joint.map (fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) =
      L.joint.map (fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) := by
    rw [← hproj, probDist_map_comp]; congr 1
  have hU0S : L.detLift.joint.map (fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) =
      L.joint.map (fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) := by
    rw [← hproj, probDist_map_comp]; congr 1
  have hY : L.detLift.joint.map (fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2) =
      L.joint.map (fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2) := by
    rw [← hproj, probDist_map_comp]; congr 1
  have hS : L.detLift.joint.map (fun ⟨s, _, _, _, _, _⟩ => s) =
      L.joint.map (fun ⟨s, _, _, _, _, _⟩ => s) := by
    rw [← hproj, probDist_map_comp]; congr 1
  have hY_cond :
      condEntropy (L.detLift.joint.map fun ⟨s, u0, u1', u2', x1, x2⟩ =>
        (switchOut s x1 x2, (u0, u1', u2'))) ≤
      condEntropy (L.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (switchOut s x1 x2, (u0, u1, u2))) := by
    have h1 := condEntropy_le_of_map L.detLift.joint
      (fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2)
      (fun ⟨_, u0, u1', u2', _, _⟩ => (u0, u1', u2'))
      (fun ⟨u0, u1', u2'⟩ => (u0, u1'.1, u2'.1))
    have h2 : L.detLift.joint.map (fun ⟨s, u0, u1', u2', x1, x2⟩ =>
        (switchOut s x1 x2, (u0, u1'.1, u2'.1))) =
      L.joint.map (fun ⟨s, u0, u1, u2, x1, x2⟩ => (switchOut s x1 x2, (u0, u1, u2))) := by
      rw [← hproj, probDist_map_comp]; congr 1
    rw [h2] at h1
    exact h1
  rw [cgpLaw_a3Bound_eq L, cgpLaw_a3Bound_eq L.detLift,
    cgpLaw_a4Bound_eq L, cgpLaw_a4Bound_eq L.detLift, hU0Y, hU0S, hY, hS, hS_cond]
  constructor <;> linarith

/-! ### Steps 2 & 3: Slices, averaging, and disintegration -/

/-- For `L.detLift`, `Y = switchOut S V₁ V₂` a.s. where `V₁ = u1'.2.1` and `V₂ = u2'.2.2`. -/
lemma detLift_Y_eq_switch_V {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    ∀ t : Bool × U₀ × (U₁ × Bool × Bool) × (U₂ × Bool × Bool) × Bool × Bool,
      L.detLift.joint.pmf t ≠ 0 →
      switchOut t.1 t.2.2.2.2.1 t.2.2.2.2.2 = switchOut t.1 t.2.2.1.2.1 t.2.2.2.1.2.2 := by
  intro ⟨s, u0, ⟨u1, w0, w1⟩, ⟨u2, z0, z1⟩, x1, x2⟩ hne
  simp only [CgpLaw.joint, CgpLaw.detLift] at hne
  have hx1 : x1 = (if s then w1 else w0) := by
    by_contra h; simp [h] at hne
  have hx2 : x2 = (if s then z1 else z0) := by
    by_contra h; simp [h] at hne
  cases s <;> simp [switchOut, hx1, hx2]

/-- Map equality when two functions agree on the support of `P`. -/
lemma probDist_map_congr {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) {f g : α → β} (h : ∀ a, P.pmf a ≠ 0 → f a = g a) :
    P.map f = P.map g := by
  classical
  apply probDist_ext
  intro b
  simp only [ProbDist.map]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P.pmf a = 0
  · simp [ha]
  · rw [h a ha]

/-- Extract the slice parameters for a fixed `u0` with positive probability in `L.detLift`. -/
noncomputable def detLiftSlice {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) (u0 : U₀) : SliceLaw :=
  let pS0 := (1 / 2 : ℝ) * (L.pU0 false).pmf u0
  let pS1 := (1 / 2 : ℝ) * (L.pU0 true).pmf u0
  let pU0 := pS0 + pS1
  let σ := if pU0 = 0 then 0 else pS1 / pU0
  let v1Prob : Bool → ℝ := fun s =>
    ∑ u1 : U₁, (L.pU1X1 u0 s).fst.pmf u1 * (condBoolOfPair (L.pU1X1 u0 false) u1).pmf true
  let v2Prob : Bool → ℝ := fun s =>
    ∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf true
  have hv1 : ∀ s : Bool, v1Prob s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
    constructor
    · exact Finset.sum_nonneg fun u1 _ =>
        mul_nonneg ((L.pU1X1 u0 s).fst.nonneg u1) ((condBoolOfPair _ _).nonneg true)
    · calc v1Prob s
          ≤ ∑ u1 : U₁, (L.pU1X1 u0 s).fst.pmf u1 * 1 :=
            Finset.sum_le_sum fun u1 _ =>
              mul_le_mul_of_nonneg_left (pmf_le_one _ true) ((L.pU1X1 u0 s).fst.nonneg u1)
        _ = 1 := by simp [(L.pU1X1 u0 s).fst.sum_one]
  have hv2 : ∀ s : Bool, v2Prob s ∈ Set.Icc (0 : ℝ) 1 := fun s => by
    constructor
    · exact Finset.sum_nonneg fun u2 _ =>
        mul_nonneg ((L.pU2X2 u0 s).fst.nonneg u2) ((condBoolOfPair _ _).nonneg true)
    · calc v2Prob s
          ≤ ∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * 1 :=
            Finset.sum_le_sum fun u2 _ =>
              mul_le_mul_of_nonneg_left (pmf_le_one _ true) ((L.pU2X2 u0 s).fst.nonneg u2)
        _ = 1 := by simp [(L.pU2X2 u0 s).fst.sum_one]
  { σ := σ
    α := v1Prob false
    β := v2Prob false
    γ := v1Prob true
    δ := v2Prob true
    hσ := by
      dsimp only [σ, pU0, pS0, pS1]
      split_ifs with h0
      · exact ⟨le_rfl, by norm_num⟩
      · have hp0 : 0 ≤ (1 / 2 : ℝ) * (L.pU0 false).pmf u0 :=
          mul_nonneg (by norm_num) ((L.pU0 false).nonneg u0)
        have hp1 : 0 ≤ (1 / 2 : ℝ) * (L.pU0 true).pmf u0 :=
          mul_nonneg (by norm_num) ((L.pU0 true).nonneg u0)
        have hpos : 0 < (1 / 2 : ℝ) * (L.pU0 false).pmf u0 + (1 / 2 : ℝ) * (L.pU0 true).pmf u0 :=
          lt_of_le_of_ne (add_nonneg hp0 hp1) (Ne.symm h0)
        exact ⟨div_nonneg hp1 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
    hα := hv1 false
    hβ := hv2 false
    hγ := hv1 true
    hδ := hv2 true }

/-- The `(S, V₁, V₂, U₀)` marginal of `L.detLift.joint` matches `P(u₀) * (detLiftSlice L u₀).joint`. -/
lemma detLift_SV1V2U0_pmf {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) (s v1 v2 : Bool) (u0 : U₀) :
    (L.detLift.joint.map fun ⟨s, u0, u1', u2', _, _⟩ => ((s, u1'.2.1, u2'.2.2), u0)).pmf
        ((s, v1, v2), u0) =
      ((1 / 2 : ℝ) * (L.pU0 false).pmf u0 + (1 / 2 : ℝ) * (L.pU0 true).pmf u0) *
        (detLiftSlice L u0).joint.pmf (s, v1, v2) := by
  classical
  set pS0 := (1 / 2 : ℝ) * (L.pU0 false).pmf u0
  set pS1 := (1 / 2 : ℝ) * (L.pU0 true).pmf u0
  set pU0 := pS0 + pS1
  have hU0_s : pU0 * (if s then (detLiftSlice L u0).σ else 1 - (detLiftSlice L u0).σ) =
      (1 / 2 : ℝ) * (L.pU0 s).pmf u0 := by
    dsimp only [detLiftSlice, pU0, pS0, pS1]
    have hp0 : 0 ≤ (1 / 2 : ℝ) * (L.pU0 false).pmf u0 :=
      mul_nonneg (by norm_num) ((L.pU0 false).nonneg u0)
    have hp1 : 0 ≤ (1 / 2 : ℝ) * (L.pU0 true).pmf u0 :=
      mul_nonneg (by norm_num) ((L.pU0 true).nonneg u0)
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (1 / 2 : ℝ) * (L.pU0 false).pmf u0 + (1 / 2 : ℝ) * (L.pU0 true).pmf u0 = 0
      · simp only [h0, ↓reduceIte]; linarith
      · simp only [h0, ↓reduceIte]
        have h0' : (L.pU0 false).pmf u0 + (L.pU0 true).pmf u0 ≠ 0 := by
          intro heq; apply h0; linarith
        field_simp [h0, h0']; ring
    · simp only [↓reduceIte]
      by_cases h0 : (1 / 2 : ℝ) * (L.pU0 false).pmf u0 + (1 / 2 : ℝ) * (L.pU0 true).pmf u0 = 0
      · simp only [h0, ↓reduceIte]; linarith
      · simp only [h0, ↓reduceIte]
        have h0' : (L.pU0 false).pmf u0 + (L.pU0 true).pmf u0 ≠ 0 := by
          intro heq; apply h0; linarith
        field_simp [h0, h0']
  have hv1_eq : (if s then (if v1 then (detLiftSlice L u0).γ else 1 - (detLiftSlice L u0).γ)
      else (if v1 then (detLiftSlice L u0).α else 1 - (detLiftSlice L u0).α)) =
      ∑ u1 : U₁, (L.pU1X1 u0 s).fst.pmf u1 * (condBoolOfPair (L.pU1X1 u0 false) u1).pmf v1 := by
    have hcomp : ∀ s' : Bool,
        1 - ∑ u1 : U₁, (L.pU1X1 u0 s').fst.pmf u1 * (condBoolOfPair (L.pU1X1 u0 false) u1).pmf true =
        ∑ u1 : U₁, (L.pU1X1 u0 s').fst.pmf u1 * (condBoolOfPair (L.pU1X1 u0 false) u1).pmf false := by
      intro s'
      have h1 : (1 : ℝ) = ∑ u1 : U₁, (L.pU1X1 u0 s').fst.pmf u1 *
          ((condBoolOfPair (L.pU1X1 u0 false) u1).pmf true +
           (condBoolOfPair (L.pU1X1 u0 false) u1).pmf false) := by
        have hsum : ∀ u1 : U₁, (condBoolOfPair (L.pU1X1 u0 false) u1).pmf true +
            (condBoolOfPair (L.pU1X1 u0 false) u1).pmf false = 1 := fun u1 => by
          simpa [Fintype.sum_bool] using (condBoolOfPair (L.pU1X1 u0 false) u1).sum_one
        simp_rw [hsum, mul_one]
        exact (L.pU1X1 u0 s').fst.sum_one.symm
      rw [h1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    cases s <;> cases v1 <;> simp [detLiftSlice, hcomp]
  have hv2_eq : (if s then (if v2 then (detLiftSlice L u0).δ else 1 - (detLiftSlice L u0).δ)
      else (if v2 then (detLiftSlice L u0).β else 1 - (detLiftSlice L u0).β)) =
      ∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2 := by
    have hcomp : ∀ s' : Bool,
        1 - ∑ u2 : U₂, (L.pU2X2 u0 s').fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf true =
        ∑ u2 : U₂, (L.pU2X2 u0 s').fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf false := by
      intro s'
      have h1 : (1 : ℝ) = ∑ u2 : U₂, (L.pU2X2 u0 s').fst.pmf u2 *
          ((condBoolOfPair (L.pU2X2 u0 true) u2).pmf true +
           (condBoolOfPair (L.pU2X2 u0 true) u2).pmf false) := by
        have hsum : ∀ u2 : U₂, (condBoolOfPair (L.pU2X2 u0 true) u2).pmf true +
            (condBoolOfPair (L.pU2X2 u0 true) u2).pmf false = 1 := fun u2 => by
          simpa [Fintype.sum_bool] using (condBoolOfPair (L.pU2X2 u0 true) u2).sum_one
        simp_rw [hsum, mul_one]
        exact (L.pU2X2 u0 s').fst.sum_one.symm
      rw [h1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring
    cases s <;> cases v2 <;> simp [detLiftSlice, hcomp]
  -- Now evaluate LHS directly
  simp only [SliceLaw.joint]
  rw [← mul_assoc, ← mul_assoc, hU0_s, hv1_eq, hv2_eq]
  simp only [ProbDist.map, CgpLaw.joint, CgpLaw.detLift]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single u0]
    · simp_rw [Prod.mk.injEq, true_and, and_true]
      have hstep : ∀ (u1 : U₁) (w0 w1 : Bool),
          (∑ u2 : U₂, ∑ z0 : Bool, ∑ z1 : Bool, ∑ x1 : Bool, ∑ x2 : Bool,
            if w0 = v1 ∧ z1 = v2 then
              (1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                (if x1 = (if s then w1 else w0) then
                  (L.pU1X1 u0 s).fst.pmf u1 *
                  (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                  (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1
                else 0) *
                (if x2 = (if s then z1 else z0) then
                  (L.pU2X2 u0 s).fst.pmf u2 *
                  (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
                  (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1
                else 0)
            else 0) =
          if w0 = v1 then
            (1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
              ((L.pU1X1 u0 s).fst.pmf u1 *
               (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
               (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1) *
              (∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2)
          else 0 := by
        intro u1 w0 w1
        by_cases hw : w0 = v1
        · subst hw
          simp only [true_and, ↓reduceIte]
          have hx : ∀ (u2 : U₂) (z0 z1 : Bool),
              (∑ x1 : Bool, ∑ x2 : Bool,
                if z1 = v2 then
                  (1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                    (if x1 = (if s then w1 else w0) then
                      (L.pU1X1 u0 s).fst.pmf u1 *
                      (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                      (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1
                    else 0) *
                    (if x2 = (if s then z1 else z0) then
                      (L.pU2X2 u0 s).fst.pmf u2 *
                      (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
                      (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1
                    else 0)
                else 0) =
              if z1 = v2 then
                ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                  ((L.pU1X1 u0 s).fst.pmf u1 *
                   (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                   (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1)) *
                  ((L.pU2X2 u0 s).fst.pmf u2 *
                   (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
                   (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1)
              else 0 := by
            intro u2 z0 z1
            by_cases hz : z1 = v2
            · subst hz
              simp only [↓reduceIte]
              rw [Finset.sum_eq_single (if s then w1 else w0)]
              · rw [Finset.sum_eq_single (if s then z1 else z0)]
                · simp
                · intro x2 _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x1 _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hz]
          simp_rw [hx]
          have hz_sum : ∀ u2 : U₂,
              (∑ z0 : Bool, ∑ z1 : Bool,
                if z1 = v2 then
                  ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                    ((L.pU1X1 u0 s).fst.pmf u1 *
                     (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                     (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1)) *
                    ((L.pU2X2 u0 s).fst.pmf u2 *
                     (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
                     (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1)
                else 0) =
              ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                ((L.pU1X1 u0 s).fst.pmf u1 *
                 (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                 (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1)) *
                ((L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2) := by
            intro u2
            have hinner : ∀ z0 : Bool,
                (∑ z1 : Bool,
                  if z1 = v2 then
                    ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                      ((L.pU1X1 u0 s).fst.pmf u1 *
                       (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                       (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1)) *
                      ((L.pU2X2 u0 s).fst.pmf u2 *
                       (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 *
                       (condBoolOfPair (L.pU2X2 u0 true) u2).pmf z1)
                  else 0) =
                (((1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                  ((L.pU1X1 u0 s).fst.pmf u1 *
                   (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                   (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1)) *
                  ((L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2)) *
                  (condBoolOfPair (L.pU2X2 u0 false) u2).pmf z0 := by
              intro z0
              rw [Finset.sum_eq_single v2]
              · simp; ring
              · intro z1 _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [hinner, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
          simp_rw [hz_sum, ← Finset.mul_sum]
        · simp [hw]
      simp_rw [hstep]
      have hw_sum : ∀ u1 : U₁,
          (∑ w0 : Bool, ∑ w1 : Bool,
            if w0 = v1 then
              (1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                ((L.pU1X1 u0 s).fst.pmf u1 *
                 (condBoolOfPair (L.pU1X1 u0 false) u1).pmf w0 *
                 (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1) *
                (∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2)
            else 0) =
          (1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
            ((L.pU1X1 u0 s).fst.pmf u1 * (condBoolOfPair (L.pU1X1 u0 false) u1).pmf v1) *
            (∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2) := by
        intro u1
        rw [Finset.sum_eq_single v1]
        · simp only [↓reduceIte]
          have : ∀ w1 : Bool,
              (1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                ((L.pU1X1 u0 s).fst.pmf u1 *
                 (condBoolOfPair (L.pU1X1 u0 false) u1).pmf v1 *
                 (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1) *
                (∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2) =
              ((1 / 2 : ℝ) * (L.pU0 s).pmf u0 *
                ((L.pU1X1 u0 s).fst.pmf u1 * (condBoolOfPair (L.pU1X1 u0 false) u1).pmf v1) *
                (∑ u2 : U₂, (L.pU2X2 u0 s).fst.pmf u2 * (condBoolOfPair (L.pU2X2 u0 true) u2).pmf v2)) *
                (condBoolOfPair (L.pU1X1 u0 true) u1).pmf w1 := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, (condBoolOfPair _ _).sum_one, mul_one]
        · intro w0 _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hw_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    · intro u0' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro s' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal probability of `U₀ = u0` in `L.detLift.joint`. -/
lemma detLift_U0_pmf {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) (u0 : U₀) :
    (L.detLift.joint.map fun ⟨_, u0, _, _, _, _⟩ => u0).pmf u0 =
      (1 / 2 : ℝ) * (L.pU0 false).pmf u0 + (1 / 2 : ℝ) * (L.pU0 true).pmf u0 := by
  have h1 : (L.detLift.joint.map fun ⟨_, u0, _, _, _, _⟩ => u0) =
      (L.detLift.joint.map fun ⟨s, u0, u1', u2', _, _⟩ => ((s, u1'.2.1, u2'.2.2), u0)).snd := by
    rw [probDist_snd_eq_map, probDist_map_comp]; rfl
  rw [h1]
  unfold ProbDist.snd
  simp_rw [Fintype.sum_prod_type]
  have hpmf : ∀ s v1 v2 : Bool,
      (L.detLift.joint.map fun ⟨s, u0, u1', u2', _, _⟩ => ((s, u1'.2.1, u2'.2.2), u0)).pmf
        ((s, v1, v2), u0) =
      ((1 / 2 : ℝ) * (L.pU0 false).pmf u0 + (1 / 2 : ℝ) * (L.pU0 true).pmf u0) *
        (detLiftSlice L u0).joint.pmf (s, v1, v2) := fun s v1 v2 =>
    detLift_SV1V2U0_pmf L s v1 v2 u0
  simp_rw [hpmf, ← Finset.mul_sum]
  have hsum : (∑ s : Bool, ∑ v1 : Bool, ∑ v2 : Bool, (detLiftSlice L u0).joint.pmf (s, v1, v2)) = 1 := by
    simpa [Fintype.sum_prod_type] using (detLiftSlice L u0).joint.sum_one
  rw [hsum, mul_one]

/-- Generic disintegration of `H(f(X) | U₀)` when conditional laws given `U₀ = u0` are `S u0`. -/
private lemma condEntropy_map_fst_disintegrate {α β U₀ : Type*}
    [Fintype α] [Fintype β] [Fintype U₀]
    (R : ProbDist (β × U₀)) (S : U₀ → ProbDist β)
    (hcond : ∀ (u0 : U₀) (hu : 0 < R.snd.pmf u0), condDist R u0 hu = S u0)
    (f : β → α) :
    condEntropy (R.map fun ⟨sv, u0⟩ => (f sv, u0)) =
      ∑ u0 : U₀, R.snd.pmf u0 * shannonEntropy ((S u0).map f) := by
  let Rf := R.map fun ⟨sv, u0⟩ => (f sv, u0)
  change condEntropy Rf = _
  rw [condEntropy_disintegrate]
  have hsnd : Rf.snd = R.snd := by
    dsimp only [Rf]
    rw [probDist_snd_eq_map, probDist_map_comp, probDist_snd_eq_map]; congr 1
  refine Finset.sum_congr rfl fun u0 _ => ?_
  by_cases hu : 0 < Rf.snd.pmf u0
  · simp only [hu, ↓reduceDIte]
    have hu' : 0 < R.snd.pmf u0 := by rwa [hsnd] at hu
    have hcd : condDist Rf u0 hu = (S u0).map f := by
      classical
      apply probDist_ext
      intro a
      rw [← hcond u0 hu']
      simp only [condDist]
      rw [hsnd]
      simp only [Rf, ProbDist.map]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single u0]
      · simp only [Prod.mk.injEq, and_true]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun sv _ => ?_
        split_ifs <;> simp
      · intro u0' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcd, hsnd]
  · simp only [hu, ↓reduceDIte]
    have h0 : R.snd.pmf u0 = 0 := by
      rw [← hsnd]; exact le_antisymm (not_lt.mp hu) (Rf.snd.nonneg u0)
    rw [h0, zero_mul]

/-- Disintegration of `H(S | U₀, V₁, V₂, Y)`, `H(Y | U₀)`, `H(S | U₀)` over `u₀ : U₀`. -/
lemma detLift_slice_disintegration {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    let P := L.detLift.joint
    let P_U0 := P.map fun ⟨_, u0, _, _, _, _⟩ => u0
    condEntropy (P.map fun ⟨s, u0, u1', u2', x1, x2⟩ =>
      (s, (u0, u1'.2.1, u2'.2.2, switchOut s x1 x2))) =
      ∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).condEntS ∧
    condEntropy (P.map fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) =
      ∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entY ∧
    condEntropy (P.map fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) =
      ∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entS := by
  intro P P_U0
  have hY_eq := detLift_Y_eq_switch_V L
  let Q : ProbDist ((Bool × Bool × Bool) × U₀) :=
    P.map fun ⟨s, u0, u1', u2', _, _⟩ => ((s, u1'.2.1, u2'.2.2), u0)
  have hQ_snd : Q.snd = P_U0 := by
    rw [probDist_snd_eq_map, probDist_map_comp]; congr 1
  have hcond_Q : ∀ (u0 : U₀) (hu : 0 < Q.snd.pmf u0),
      condDist Q u0 hu = (detLiftSlice L u0).joint := by
    intro u0 hu
    apply probDist_ext
    intro ⟨s, v1, v2⟩
    simp only [condDist]
    rw [hQ_snd, detLift_U0_pmf L u0] at hu ⊢
    rw [detLift_SV1V2U0_pmf L s v1 v2 u0, mul_div_cancel_left₀ _ hu.ne']
  have hdis : ∀ {α : Type} [Fintype α] (f : (Bool × Bool × Bool) → α),
      condEntropy (Q.map fun ⟨sv, u0⟩ => (f sv, u0)) =
        ∑ u0 : U₀, P_U0.pmf u0 * shannonEntropy ((detLiftSlice L u0).joint.map f) := by
    intro α _ f
    rw [← hQ_snd]
    exact condEntropy_map_fst_disintegrate Q (fun u0 => (detLiftSlice L u0).joint) hcond_Q f
  have hEntY : condEntropy (P.map fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) =
      ∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entY := by
    let fY : Bool × Bool × Bool → Bool := fun ⟨s, v1, v2⟩ => switchOut s v1 v2
    have hmap : P.map (fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) =
        Q.map (fun ⟨sv, u0⟩ => (fY sv, u0)) := by
      rw [probDist_map_comp]
      exact probDist_map_congr P fun t ht => by
        simp only [Function.comp_apply, fY, Prod.mk.injEq, and_true]
        exact hY_eq t ht
    rw [hmap, hdis fY]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    unfold SliceLaw.entY
    congr 2
  have hEntS : condEntropy (P.map fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) =
      ∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entS := by
    let fS : Bool × Bool × Bool → Bool := fun ⟨s, _, _⟩ => s
    have hmap : P.map (fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) =
        Q.map (fun ⟨sv, u0⟩ => (fS sv, u0)) := by
      rw [probDist_map_comp]; congr 1
    rw [hmap, hdis fS]
    refine Finset.sum_congr rfl fun u0 _ => ?_
    unfold SliceLaw.entS
    congr 2
  have hCondS : condEntropy (P.map fun ⟨s, u0, u1', u2', x1, x2⟩ =>
      (s, (u0, u1'.2.1, u2'.2.2, switchOut s x1 x2))) =
      ∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).condEntS := by
    have hmap1 : P.map (fun ⟨s, u0, u1', u2', x1, x2⟩ =>
        (s, (u0, u1'.2.1, u2'.2.2, switchOut s x1 x2))) =
        Q.map (fun ⟨⟨s, v1, v2⟩, u0⟩ => (s, (u0, v1, v2, switchOut s v1 v2))) := by
      rw [probDist_map_comp]
      exact probDist_map_congr P fun t ht => by
        simp only [Function.comp_apply, Prod.mk.injEq, true_and]
        exact hY_eq t ht
    rw [hmap1]
    have h1 := hdis (fun ⟨s, v1, v2⟩ => (s, (v1, v2, switchOut s v1 v2)))
    have h2 := hdis (fun ⟨s, v1, v2⟩ => (v1, v2, switchOut s v1 v2))
    unfold SliceLaw.condEntS condEntropy at h1 h2 ⊢
    simp only [probDist_snd_eq_map, probDist_map_comp, Function.comp_def] at h1 h2 ⊢
    have e1 : shannonEntropy (Q.map fun ⟨⟨s, v1, v2⟩, u0⟩ => (s, u0, v1, v2, switchOut s v1 v2)) =
        shannonEntropy (Q.map fun ⟨⟨s, v1, v2⟩, u0⟩ => ((s, v1, v2, switchOut s v1 v2), u0)) := by
      let e : (Bool × U₀ × Bool × Bool × Bool) ≃ ((Bool × Bool × Bool × Bool) × U₀) :=
        { toFun := fun ⟨s, u0, v1, v2, y⟩ => ((s, v1, v2, y), u0)
          invFun := fun ⟨⟨s, v1, v2, y⟩, u0⟩ => (s, u0, v1, v2, y)
          left_inv := fun ⟨_, _, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
    have e2 : shannonEntropy (Q.map fun ⟨⟨s, v1, v2⟩, u0⟩ => (u0, v1, v2, switchOut s v1 v2)) =
        shannonEntropy (Q.map fun ⟨⟨s, v1, v2⟩, u0⟩ => ((v1, v2, switchOut s v1 v2), u0)) := by
      let e : (U₀ × Bool × Bool × Bool) ≃ ((Bool × Bool × Bool) × U₀) :=
        { toFun := fun ⟨u0, v1, v2, y⟩ => ((v1, v2, y), u0)
          invFun := fun ⟨⟨v1, v2, y⟩, u0⟩ => (u0, v1, v2, y)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
    have hsub : ∑ u0 : U₀, P_U0.pmf u0 *
        (shannonEntropy ((detLiftSlice L u0).joint.map fun ⟨s, v1, v2⟩ => (s, v1, v2, switchOut s v1 v2)) -
         shannonEntropy ((detLiftSlice L u0).joint.map fun ⟨s, v1, v2⟩ => (v1, v2, switchOut s v1 v2))) =
      (∑ u0 : U₀, P_U0.pmf u0 *
        shannonEntropy ((detLiftSlice L u0).joint.map fun ⟨s, v1, v2⟩ => (s, v1, v2, switchOut s v1 v2))) -
      (∑ u0 : U₀, P_U0.pmf u0 *
        shannonEntropy ((detLiftSlice L u0).joint.map fun ⟨s, v1, v2⟩ => (v1, v2, switchOut s v1 v2))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [e1, e2, hsub]
    linarith [h1, h2]
  exact ⟨hCondS, hEntY, hEntS⟩

/-- Generic Step 2 bounds for any `CgpLaw M` whose output `Y = switchOut S (V₁ U₁) (V₂ U₂)` a.s. -/
private lemma cgpLaw_det_a3_a4_le {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (M : CgpLaw U₀ U₁ U₂) (V₁ : U₁ → Bool) (V₂ : U₂ → Bool)
    (hY_eq : ∀ t : Bool × U₀ × U₁ × U₂ × Bool × Bool,
      M.joint.pmf t ≠ 0 →
      switchOut t.1 t.2.2.2.2.1 t.2.2.2.2.2 = switchOut t.1 (V₁ t.2.2.1) (V₂ t.2.2.2.1)) :
    M.a3Bound ≤
      condEntropy (M.joint.map fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) -
      condEntropy (M.joint.map fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) +
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (s, (u0, V₁ u1, V₂ u2, switchOut s x1 x2))) ∧
    M.a4Bound ≤
      shannonEntropy (M.joint.map fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2) -
      shannonEntropy (M.joint.map fun ⟨s, _, _, _, _, _⟩ => s) +
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (s, (u0, V₁ u1, V₂ u2, switchOut s x1 x2))) := by
  have hSY_det : shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
      (s, (u0, u1, u2, switchOut s x1 x2))) =
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) := by
    have hmap : M.joint.map (fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, (u0, u1, u2, switchOut s x1 x2))) =
        M.joint.map (fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2, switchOut s (V₁ u1) (V₂ u2)))) :=
      probDist_map_congr M.joint fun t ht => by
        simp only [Prod.mk.injEq, true_and]; exact hY_eq t ht
    rw [hmap]
    let e : (Bool × U₀ × U₁ × U₂ × Bool) ≃ ((Bool × U₀ × U₁ × U₂) × Bool) :=
      { toFun := fun ⟨s, u0, u1, u2, y⟩ => ((s, u0, u1, u2), y)
        invFun := fun ⟨⟨s, u0, u1, u2⟩, y⟩ => (s, u0, u1, u2, y)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]
    let f1 : Bool × U₀ × U₁ × U₂ × Bool × Bool → Bool × U₀ × U₁ × U₂ :=
      fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))
    let g1 : Bool × U₀ × U₁ × U₂ → Bool :=
      fun ⟨s, _, u1, u2⟩ => switchOut s (V₁ u1) (V₂ u2)
    have hcomp : M.joint.map (e ∘ fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2, switchOut s (V₁ u1) (V₂ u2)))) =
        M.joint.map (fun t => (f1 t, g1 (f1 t))) := by
      congr 1
    rw [hcomp]
    exact shannonEntropy_map_det_right M.joint f1 g1
  have hcond_le :
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (s, (u0, u1, u2, switchOut s x1 x2))) ≤
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ =>
        (s, (u0, V₁ u1, V₂ u2, switchOut s x1 x2))) := by
    have h := condEntropy_le_of_map M.joint
      (fun ⟨s, _, _, _, _, _⟩ => s)
      (fun ⟨s, u0, u1, u2, x1, x2⟩ => (u0, u1, u2, switchOut s x1 x2))
      (fun ⟨u0, u1, u2, y⟩ => (u0, V₁ u1, V₂ u2, y))
    have hl : (M.joint.map fun a => ((fun ⟨s, _, _, _, _, _⟩ => s) a,
        (fun ⟨s, u0, u1, u2, x1, x2⟩ => (u0, u1, u2, switchOut s x1 x2)) a)) =
        M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, (u0, u1, u2, switchOut s x1 x2)) := by
      congr 1
    have hr : (M.joint.map fun a => ((fun ⟨s, _, _, _, _, _⟩ => s) a,
        (fun ⟨u0, u1, u2, y⟩ => (u0, V₁ u1, V₂ u2, y))
          ((fun ⟨s, u0, u1, u2, x1, x2⟩ => (u0, u1, u2, switchOut s x1 x2)) a))) =
        M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, (u0, V₁ u1, V₂ u2, switchOut s x1 x2)) := by
      congr 1
    rw [hl, hr] at h
    exact h
  have hdiff :
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, _, _⟩ => (s, (u0, u1, u2))) -
      shannonEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (switchOut s x1 x2, (u0, u1, u2))) =
      condEntropy (M.joint.map fun ⟨s, u0, u1, u2, x1, x2⟩ => (s, (u0, u1, u2, switchOut s x1 x2))) := by
    unfold condEntropy
    rw [hSY_det, probDist_snd_eq_map, probDist_map_comp]
    congr 1
    let e : (Bool × U₀ × U₁ × U₂) ≃ (U₀ × U₁ × U₂ × Bool) :=
      { toFun := fun ⟨y, u0, u1, u2⟩ => (u0, u1, u2, y)
        invFun := fun ⟨u0, u1, u2, y⟩ => (y, u0, u1, u2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← shannonEntropy_map_equiv e, probDist_map_comp]; congr 1
  rw [cgpLaw_a3Bound_eq M, cgpLaw_a4Bound_eq M]
  unfold condEntropy at hdiff hcond_le ⊢
  simp only [probDist_snd_eq_map, probDist_map_comp, Function.comp_def] at hdiff hcond_le ⊢
  constructor <;> linarith [hdiff, hcond_le]

/-- Step 2 bounds for `L.detLift`:
    `a3Bound ≤ H(Y|U₀) - H(S|U₀) + H(S|U₀,V₁,V₂,Y)` and
    `a4Bound ≤ H(Y) - H(S) + H(S|U₀,V₁,V₂,Y)`. -/
lemma detLift_a3_a4_le_slice {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    let P := L.detLift.joint
    L.detLift.a3Bound ≤
      condEntropy (P.map fun ⟨s, u0, _, _, x1, x2⟩ => (switchOut s x1 x2, u0)) -
      condEntropy (P.map fun ⟨s, u0, _, _, _, _⟩ => (s, u0)) +
      condEntropy (P.map fun ⟨s, u0, u1', u2', x1, x2⟩ =>
        (s, (u0, u1'.2.1, u2'.2.2, switchOut s x1 x2))) ∧
    L.detLift.a4Bound ≤
      shannonEntropy (P.map fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2) -
      shannonEntropy (P.map fun ⟨s, _, _, _, _, _⟩ => s) +
      condEntropy (P.map fun ⟨s, u0, u1', u2', x1, x2⟩ =>
        (s, (u0, u1'.2.1, u2'.2.2, switchOut s x1 x2))) :=
  cgpLaw_det_a3_a4_le L.detLift (fun u1' => u1'.2.1) (fun u2' => u2'.2.2) (detLift_Y_eq_switch_V L)

/-- `H(S) = 1` for any `CgpLaw` (since `S ~ Bern(1/2)`). -/
lemma cgpLaw_entS_eq_one {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    shannonEntropy (L.joint.map fun ⟨s, _, _, _, _, _⟩ => s) = 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices h : shannonEntropy (L.joint.map fun ⟨s, _, _, _, _, _⟩ => s) * Real.log 2 = 1 * Real.log 2 by
    exact mul_right_cancel₀ hlog2.ne' h
  rw [shannonEntropy_bool_mul_log_two]
  have htrue : (L.joint.map fun ⟨s, _, _, _, _, _⟩ => s).pmf true = 1 / 2 := by
    classical
    simp only [ProbDist.map, CgpLaw.joint]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single true]
    · simp only [↓reduceIte]
      have hinner : ∀ u0 : U₀,
          (∑ u1 : U₁, ∑ u2 : U₂, ∑ x1 : Bool, ∑ x2 : Bool,
            (1 / 2 : ℝ) * (L.pU0 true).pmf u0 * (L.pU1X1 u0 true).pmf (u1, x1) *
              (L.pU2X2 u0 true).pmf (u2, x2)) = (1 / 2 : ℝ) * (L.pU0 true).pmf u0 := by
        intro u0
        have hsum2 : (∑ u2 : U₂, ∑ x2 : Bool, (L.pU2X2 u0 true).pmf (u2, x2)) = 1 := by
          simpa [Fintype.sum_prod_type] using (L.pU2X2 u0 true).sum_one
        have hsum1 : (∑ u1 : U₁, ∑ x1 : Bool, (L.pU1X1 u0 true).pmf (u1, x1)) = 1 := by
          simpa [Fintype.sum_prod_type] using (L.pU1X1 u0 true).sum_one
        calc
          ∑ u1 : U₁, ∑ u2 : U₂, ∑ x1 : Bool, ∑ x2 : Bool,
              (1 / 2 : ℝ) * (L.pU0 true).pmf u0 * (L.pU1X1 u0 true).pmf (u1, x1) *
                (L.pU2X2 u0 true).pmf (u2, x2)
            = ∑ u1 : U₁, ∑ x1 : Bool, ∑ u2 : U₂, ∑ x2 : Bool,
                ((1 / 2 : ℝ) * (L.pU0 true).pmf u0 * (L.pU1X1 u0 true).pmf (u1, x1)) *
                  (L.pU2X2 u0 true).pmf (u2, x2) := by
                refine Finset.sum_congr rfl fun u1 _ => Finset.sum_comm
          _ = ∑ u1 : U₁, ∑ x1 : Bool,
                ((1 / 2 : ℝ) * (L.pU0 true).pmf u0 * (L.pU1X1 u0 true).pmf (u1, x1)) * 1 := by
                refine Finset.sum_congr rfl fun u1 _ => Finset.sum_congr rfl fun x1 _ => ?_
                simp_rw [← Finset.mul_sum, hsum2]
          _ = (1 / 2 : ℝ) * (L.pU0 true).pmf u0 * 1 := by
                simp_rw [mul_one, ← Finset.mul_sum, hsum1, mul_one]
          _ = (1 / 2 : ℝ) * (L.pU0 true).pmf u0 := mul_one _
      simp_rw [hinner, ← Finset.mul_sum, (L.pU0 true).sum_one, mul_one]
    · intro s _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htrue, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  norm_num [Real.negMulLog]
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring

/-- `H(Y) ≤ 1` for any `CgpLaw` (since `Y : Bool`). -/
lemma cgpLaw_entY_le_one {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    shannonEntropy (L.joint.map fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2) ≤ 1 := by
  have h := shannonEntropy_le_log2_card (L.joint.map fun ⟨s, _, _, _, x1, x2⟩ => switchOut s x1 x2)
  have hcard : log2 (Fintype.card Bool : ℝ) = 1 := by
    simp only [Fintype.card_bool, Nat.cast_ofNat, log2]
    exact div_self (Real.log_pos (by norm_num)).ne'
  linarith

/-- **CGP sum-rate upper bound (for arbitrary finite auxiliaries):**
    `(A₃ + A₄) / 2 ≤ log₂ φ` for every `CgpLaw U₀ U₁ U₂`. -/
theorem cgp_avg_bound_le {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) :
    (L.a3Bound + L.a4Bound) / 2 ≤ log2 Real.goldenRatio := by
  have h1 := detLift_a3_a4_ge L
  have h2 := detLift_a3_a4_le_slice L
  obtain ⟨hCondS, hEntY, hEntS⟩ := detLift_slice_disintegration L
  have hY_le := cgpLaw_entY_le_one L.detLift
  have hS_eq := cgpLaw_entS_eq_one L.detLift
  set P_U0 := L.detLift.joint.map fun ⟨_, u0, _, _, _, _⟩ => u0
  have hsum_le :
      ∑ u0 : U₀, P_U0.pmf u0 *
        ((detLiftSlice L u0).condEntS + ((detLiftSlice L u0).entY - (detLiftSlice L u0).entS) / 2) ≤
      log2 Real.goldenRatio := by
    calc ∑ u0 : U₀, P_U0.pmf u0 *
          ((detLiftSlice L u0).condEntS + ((detLiftSlice L u0).entY - (detLiftSlice L u0).entS) / 2)
        ≤ ∑ u0 : U₀, P_U0.pmf u0 * log2 Real.goldenRatio :=
          Finset.sum_le_sum fun u0 _ =>
            mul_le_mul_of_nonneg_left (slice_bits_le_log2_goldenRatio (detLiftSlice L u0))
              (P_U0.nonneg u0)
      _ = log2 Real.goldenRatio := by rw [← Finset.sum_mul, P_U0.sum_one, one_mul]
  have hcomb :
      ∑ u0 : U₀, P_U0.pmf u0 *
        ((detLiftSlice L u0).condEntS + ((detLiftSlice L u0).entY - (detLiftSlice L u0).entS) / 2) =
      (∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).condEntS) +
      ((∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entY) -
       (∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entS)) / 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
      Finset.sum_sub_distrib]
  linarith [h1.1, h1.2, h2.1, h2.2, hCondS, hEntY, hEntS, hY_le, hS_eq, hsum_le, hcomb]

/-- **CGP sum-rate upper bound for any rate pair in `R(p)`:**
    `R₁ + R₂ ≤ log₂ φ` for arbitrary finite auxiliary alphabets `(U₀, U₁, U₂)`. -/
theorem cgp_sum_rate_le {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    (L : CgpLaw U₀ U₁ U₂) {R₁ R₂ : ℝ} (h : L.InRegion R₁ R₂) :
    R₁ + R₂ ≤ log2 Real.goldenRatio := by
  have havg := cgp_avg_bound_le L
  linarith [h.2.2.2.2.1, h.2.2.2.2.2]

/-- **IGP sum-rate upper bound (for constant `U₀` and arbitrary finite `U₁, U₂`):**
    `A₃ ≤ log₂(3/2)` whenever `[Subsingleton U₀]`. -/
theorem igp_a3_bound_le {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    [Subsingleton U₀] (L : CgpLaw U₀ U₁ U₂) :
    L.a3Bound ≤ log2 (3 / 2) := by
  have h1 := detLift_a3_a4_ge L
  have h2 := detLift_a3_a4_le_slice L
  obtain ⟨hCondS, hEntY, hEntS⟩ := detLift_slice_disintegration L
  set P_U0 := L.detLift.joint.map fun ⟨_, u0, _, _, _, _⟩ => u0
  -- For every `u0 : U₀`, since `U₀` is a subsingleton, `(L.pU0 s).pmf u0 = 1`, so `σ = 1/2`
  have hpmf1 : ∀ (s : Bool) (u0 : U₀), (L.pU0 s).pmf u0 = 1 := fun s u0 => by
    have hsum := (L.pU0 s).sum_one
    rw [Finset.sum_eq_single u0] at hsum
    · exact hsum
    · intro u0' _ hne; exact absurd (Subsingleton.elim u0' u0) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsigma : ∀ u0 : U₀, (detLiftSlice L u0).σ = 1 / 2 := fun u0 => by
    simp only [detLiftSlice, hpmf1]
    norm_num
  have hS1 : ∀ u0 : U₀, (detLiftSlice L u0).entS = 1 := fun u0 => by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := slice_entS_mul_log_two (detLiftSlice L u0)
    rw [hsigma u0, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at h
    norm_num [Real.negMulLog] at h
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one] at h
    nlinarith
  have hsum_le :
      ∑ u0 : U₀, P_U0.pmf u0 *
        ((detLiftSlice L u0).entY - (detLiftSlice L u0).entS + (detLiftSlice L u0).condEntS) ≤
      log2 (3 / 2) := by
    calc ∑ u0 : U₀, P_U0.pmf u0 *
          ((detLiftSlice L u0).entY - (detLiftSlice L u0).entS + (detLiftSlice L u0).condEntS)
        ≤ ∑ u0 : U₀, P_U0.pmf u0 * log2 (3 / 2) :=
          Finset.sum_le_sum fun u0 _ => by
            rw [hS1 u0]
            exact mul_le_mul_of_nonneg_left (slice_fair_igp_le (detLiftSlice L u0) (hsigma u0))
              (P_U0.nonneg u0)
      _ = log2 (3 / 2) := by rw [← Finset.sum_mul, P_U0.sum_one, one_mul]
  have hcomb :
      ∑ u0 : U₀, P_U0.pmf u0 *
        ((detLiftSlice L u0).entY - (detLiftSlice L u0).entS + (detLiftSlice L u0).condEntS) =
      (∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entY) -
      (∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).entS) +
      (∑ u0 : U₀, P_U0.pmf u0 * (detLiftSlice L u0).condEntS) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [h1.1, h2.1, hCondS, hEntY, hEntS, hsum_le, hcomb]

/-- **IGP sum-rate upper bound for any rate pair in `R(p)` with constant `U₀`:**
    `R₁ + R₂ ≤ log₂(3/2)` for arbitrary finite auxiliary alphabets `(U₁, U₂)`. -/
theorem igp_sum_rate_le {U₀ U₁ U₂ : Type*} [Fintype U₀] [Fintype U₁] [Fintype U₂]
    [Subsingleton U₀] (L : CgpLaw U₀ U₁ U₂) {R₁ R₂ : ℝ} (h : L.InRegion R₁ R₂) :
    R₁ + R₂ ≤ log2 (3 / 2) := by
  have ha3 := igp_a3_bound_le L
  linarith [h.2.2.2.2.1]

end InfoTheory.PaperProofs.MacSwitchCgpGolden
