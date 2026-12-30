import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Dual
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.EntropyRatio

/-!
# Uncoded-First Functional `Ψ(R)` and Nonasymptotic Phase-2 Converse

Formalizes the functional `Ψ(R)` from Section V and the entire Shannon-type / genie-aided
Phase-2 converse (eqs. (11)–(12) and the `Φ_1, Φ_2` bounds) from Appendix C of
*The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast
Erasure Channels With Feedback and Four or More Receivers*.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ErasureBcPeSuboptimality

/-! ### The Uncoded-First Converse Functional `Ψ(R)` -/

section PsiFunctional

/-- Rate `q_{i|S} = P(S) R_i / p(C)` of session-`i` packets whose first reception set is `S`. -/
noncomputable def qRate (P : ReceptionLaw 4) (R : Fin 4 → ℝ) (i : Fin 4) (S : Finset (Fin 4)) : ℝ :=
  P.pmf S * R i / pRec P Finset.univ

noncomputable def c3Term (P : ReceptionLaw 4) (R : Fin 4 → ℝ) : ℝ :=
  (1 - pRec P {2} / pRec P Finset.univ) * R 2

noncomputable def c4Term (P : ReceptionLaw 4) (R : Fin 4 → ℝ) : ℝ :=
  (1 - pRec P {3} / pRec P Finset.univ) * R 3

noncomputable def bTerm (P : ReceptionLaw 4) (R : Fin 4 → ℝ) : ℝ :=
  qRate P R 1 {0} + qRate P R 1 {2} + qRate P R 1 {0, 2} + qRate P R 1 {3} + qRate P R 1 {0, 3}

noncomputable def Phi1 (P : ReceptionLaw 4) (R : Fin 4 → ℝ) : ℝ :=
  (pRec P {1, 2, 3} / pRec P Finset.univ) * qRate P R 0 {1} +
  (pRec P {1} / pRec P {0, 1, 3}) * qRate P R 0 {2} +
  (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * qRate P R 0 {3}

noncomputable def Phi2 (P : ReceptionLaw 4) (R : Fin 4 → ℝ) : ℝ :=
  (pRec P {1, 2, 3} / pRec P Finset.univ) * qRate P R 0 {1} +
  (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * qRate P R 0 {2} +
  (pRec P {1} / pRec P {0, 1, 2}) * qRate P R 0 {3}

/-- The uncoded-first converse functional `Ψ(R)` of Section V. -/
noncomputable def Psi (P : ReceptionLaw 4) (R : Fin 4 → ℝ) : ℝ :=
  (R 0 + R 1 + R 2 + R 3) / pRec P Finset.univ +
  (pRec P {1, 2} / (D4 P * pRec P {2})) * c3Term P R +
  (pRec P {1, 3} / (D4 P * pRec P {3})) * c4Term P R +
  (bTerm P R + max (Phi1 P R) (Phi2 P R)) / D4 P

lemma Psi_smul (P : ReceptionLaw 4) {t : ℝ} (ht : 0 ≤ t) (R : Fin 4 → ℝ) :
    Psi P (t • R) = t * Psi P R := by
  have hq : ∀ i S, qRate P (t • R) i S = t * qRate P R i S := fun i S => by
    unfold qRate; simp [Pi.smul_apply]; ring
  have hc3 : c3Term P (t • R) = t * c3Term P R := by
    unfold c3Term; simp [Pi.smul_apply]; ring
  have hc4 : c4Term P (t • R) = t * c4Term P R := by
    unfold c4Term; simp [Pi.smul_apply]; ring
  have hb : bTerm P (t • R) = t * bTerm P R := by
    unfold bTerm; simp only [hq]; ring
  have hP1 : Phi1 P (t • R) = t * Phi1 P R := by
    unfold Phi1; simp only [hq]; ring
  have hP2 : Phi2 P (t • R) = t * Phi2 P R := by
    unfold Phi2; simp only [hq]; ring
  unfold Psi
  rw [hc3, hc4, hb, hP1, hP2, ← mul_max_of_nonneg _ _ ht]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end PsiFunctional

/-! ### Entropy Calculus Helpers for the Phase-2 Converse -/

section ConverseEntropyHelpers

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Base-2 entropy of a uniform distribution on `α` is `log₂ |α|`. -/
lemma shannonEntropy_uniform [Nonempty α] :
    shannonEntropy (ProbDist.uniform (α := α)) = log2 (Fintype.card α : ℝ) := by
  unfold shannonEntropy ProbDist.uniform negPLogP
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := div_pos zero_lt_one hcard
  simp only [not_le.mpr hpos, ite_false]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, log2_div_pos zero_lt_one hcard]
  have hlog1 : log2 1 = 0 := by unfold log2; simp
  rw [hlog1, zero_sub]
  field_simp [ne_of_gt hcard]

/-- `binaryEntropy p ≤ 1` for all `p ∈ [0, 1]`. -/
lemma binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binaryEntropy p ≤ 1 := by
  have h := condEntropy_le_log2_card (α := Bool) (β := Unit)
    ((ProbDist.bernoulli p hp0 hp1).prod (ProbDist.uniform (α := Unit)))
  have hce : condEntropy ((ProbDist.bernoulli p hp0 hp1).prod (ProbDist.uniform (α := Unit))) =
      binaryEntropy p := by
    unfold condEntropy
    rw [shannonEntropy_prod]
    have hsnd : ((ProbDist.bernoulli p hp0 hp1).prod (ProbDist.uniform (α := Unit))).snd =
        ProbDist.uniform := by
      unfold ProbDist.snd ProbDist.prod
      congr 1; funext u; dsimp only
      rw [← Finset.sum_mul, (ProbDist.bernoulli p hp0 hp1).sum_one, one_mul]; rfl
    rw [hsnd]
    have hbern : shannonEntropy (ProbDist.bernoulli p hp0 hp1) = binaryEntropy p := by
      unfold shannonEntropy binaryEntropy ProbDist.bernoulli
      rw [Fintype.sum_bool]
      simp
    linarith
  have hcard : log2 (Fintype.card Bool : ℝ) = 1 := by
    have : Fintype.card Bool = 2 := by decide
    rw [this]; unfold log2; simp [div_self (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))]
  linarith

/-- Convenient notation for conditional entropy of `(f(ω) | g(ω))` under `P : ProbDist Ω`. -/
noncomputable def condH (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  condEntropy (P.map (fun ω => (f ω, g ω)))

/-- Base-`q` conditional entropy `H_q(f(ω) | g(ω))`. -/
noncomputable def condHQ (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  condH P f g / log2 (q : ℝ)

lemma condH_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : 0 ≤ condH P f g :=
  condEntropy_nonneg _

lemma condHQ_nonneg {q : ℕ} (hq : 2 ≤ q) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    0 ≤ condHQ q P f g :=
  div_nonneg (condH_nonneg P f g) (le_of_lt (log2_nat_pos hq))

/-- Helper: `(Q.map (eA.prodCongr eB)).snd = Q.snd.map eB`. -/
private lemma snd_map_prodCongr' {α' α'' β' β'' : Type*}
    [Fintype α'] [Fintype α''] [Fintype β'] [Fintype β'']
    (Q : ProbDist (α' × β')) (eA : α' ≃ α'') (eB : β' ≃ β'') :
    (Q.map (eA.prodCongr eB)).snd = Q.snd.map eB := by
  classical
  unfold ProbDist.snd ProbDist.map
  congr 1; funext w
  dsimp only
  rw [Finset.sum_comm]
  have hinner : ∀ ab : α' × β',
      (∑ a'' : α'', if (eA ab.1, eB ab.2) = (a'', w) then Q.pmf ab else 0) =
      if eB ab.2 = w then Q.pmf ab else 0 := by
    intro ab
    rw [Finset.sum_eq_single (eA ab.1)]
    · by_cases h : eB ab.2 = w <;> simp [h]
    · intro a'' _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hdec : (∑ ab : α' × β', ∑ a'' : α'',
      @ite ℝ ((eA.prodCongr eB) ab = (a'', w)) (Classical.propDecidable _) (Q.pmf ab) 0) =
      ∑ ab : α' × β', ∑ a'' : α'', if (eA ab.1, eB ab.2) = (a'', w) then Q.pmf ab else 0 :=
    Finset.sum_congr rfl fun ⟨a, b⟩ _ => Finset.sum_congr rfl fun a'' _ => by
      have hEq : (eA.prodCongr eB) (a, b) = (eA a, eB b) := rfl
      rw [hEq]
      by_cases h : (eA a, eB b) = (a'', w)
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
  rw [hdec]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => by by_cases h : eB b = w <;> simp only [h, ite_true, ite_false, Finset.sum_const_zero]

/-- Bijection invariance in the conditioned variable: `H(e(X) | Y) = H(X | Y)`. -/
lemma condH_map_fst_equiv (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (e : α ≃ γ) :
    condH P (fun ω => e (f ω)) g = condH P f g := by
  unfold condH condEntropy
  have h1 : P.map (fun ω => (e (f ω), g ω)) = (P.map (fun ω => (f ω, g ω))).map (e.prodCongr (Equiv.refl β)) := by
    rw [map_comp_eq]; rfl
  rw [h1, shannonEntropy_map_equiv (e.prodCongr (Equiv.refl β)),
    snd_map_prodCongr' _ e (Equiv.refl β), shannonEntropy_map_equiv (Equiv.refl β)]

/-- Bijection invariance in the conditioning variable: `H(X | e(Y)) = H(X | Y)`. -/
lemma condH_map_snd_equiv (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (e : β ≃ γ) :
    condH P f (fun ω => e (g ω)) = condH P f g := by
  unfold condH condEntropy
  have h1 : P.map (fun ω => (f ω, e (g ω))) = (P.map (fun ω => (f ω, g ω))).map ((Equiv.refl α).prodCongr e) := by
    rw [map_comp_eq]; rfl
  rw [h1, shannonEntropy_map_equiv ((Equiv.refl α).prodCongr e),
    snd_map_prodCongr' _ (Equiv.refl α) e, shannonEntropy_map_equiv e]

/-- Data processing / conditioning reduces entropy: `H(X | Y) ≤ H(X | h(Y))`. -/
lemma condH_le_comp_snd (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : β → γ) :
    condH P f g ≤ condH P f (h ∘ g) := by
  unfold condH
  have heq : P.map (fun ω => (f ω, (h ∘ g) ω)) = (P.map (fun ω => (f ω, g ω))).map (fun ab => (ab.1, h ab.2)) := by
    rw [map_comp_eq]; rfl
  rw [heq]
  exact condEntropy_le_map_snd _ h

/-- Chain rule: `H(X, Y | Z) = H(X | Z) + H(Y | X, Z)`. -/
lemma condH_chain (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condH P (fun ω => (f ω, g ω)) h = condH P f h + condH P g (fun ω => (f ω, h ω)) := by
  unfold condH
  rw [condEntropy_pair_fst_snd, map_comp_eq, map_comp_eq]
  rfl

/-- Symmetry of conditional chain rule: `H(X | Z) + H(Y | X, Z) = H(Y | Z) + H(X | Y, Z)`. -/
lemma condH_chain_swap (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    condH P f h + condH P g (fun ω => (f ω, h ω)) =
    condH P g h + condH P f (fun ω => (g ω, h ω)) := by
  rw [← condH_chain, ← condH_chain]
  exact (condH_map_fst_equiv P (fun ω => (f ω, g ω)) h (Equiv.prodComm α β)).symm

/-- Submodularity under conditional independence: if `H(A, B | Z) = H(A | Z) + H(B | Z)`, then
`H(Y | A, Z) + H(Y | B, Z) ≥ H(Y | Z) + H(Y | A, B, Z)`. -/
lemma condH_submod_of_indep (P : ProbDist Ω) (Y : Ω → α) (A : Ω → β) (B : Ω → γ) (Z : Ω → δ)
    (hind : condH P (fun ω => (A ω, B ω)) Z = condH P A Z + condH P B Z) :
    condH P Y Z + condH P Y (fun ω => ((A ω, B ω), Z ω)) ≤
      condH P Y (fun ω => (A ω, Z ω)) + condH P Y (fun ω => (B ω, Z ω)) := by
  -- Use `I(A; B | Y, Z) = H(A | Y, Z) - H(A | B, Y, Z) ≥ 0`.
  have h1 : condH P A (fun ω => (B ω, (Y ω, Z ω))) ≤ condH P A (fun ω => (Y ω, Z ω)) :=
    condH_le_comp_snd P A (fun ω => (B ω, (Y ω, Z ω))) Prod.snd
  have h2 : condH P A (fun ω => (Y ω, Z ω)) =
      condH P A Z + condH P Y (fun ω => (A ω, Z ω)) - condH P Y Z := by
    have := condH_chain_swap P A Y Z; linarith
  have h3 : condH P A (fun ω => (B ω, (Y ω, Z ω))) =
      condH P A (fun ω => (B ω, Z ω)) + condH P Y (fun ω => (A ω, (B ω, Z ω))) -
        condH P Y (fun ω => (B ω, Z ω)) := by
    have hsw := condH_chain_swap P A Y (fun ω => (B ω, Z ω))
    have heq1 : condH P A (fun ω => (Y ω, (B ω, Z ω))) = condH P A (fun ω => (B ω, (Y ω, Z ω))) :=
      (condH_map_snd_equiv P A (fun ω => (Y ω, (B ω, Z ω)))
        ((Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))).symm
    linarith
  have h4 : condH P Y (fun ω => (A ω, (B ω, Z ω))) = condH P Y (fun ω => ((A ω, B ω), Z ω)) :=
    (condH_map_snd_equiv P Y (fun ω => (A ω, (B ω, Z ω))) (Equiv.prodAssoc _ _ _).symm).symm
  have h5 : condH P A (fun ω => (B ω, Z ω)) = condH P A Z := by
    have hc := condH_chain P B A Z
    have hcomm := condH_map_fst_equiv P (fun ω => (A ω, B ω)) Z (Equiv.prodComm β γ)
    change condH P (fun ω => (B ω, A ω)) Z = condH P (fun ω => (A ω, B ω)) Z at hcomm
    linarith
  linarith

/-- If `X = (f(ω))` is independent of `Z = (g(ω))` (i.e. `(f, g)` pushes `P` to `PX.prod PZ`),
then `H(f | g) = H(PX)`. -/
lemma condH_of_indep (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (PX : ProbDist α) (PZ : ProbDist β)
    (hprod : P.map (fun ω => (f ω, g ω)) = PX.prod PZ) :
    condH P f g = shannonEntropy PX := by
  unfold condH condEntropy
  rw [hprod, shannonEntropy_prod]
  have hsnd : (PX.prod PZ).snd = PZ := by
    unfold ProbDist.snd ProbDist.prod
    congr 1; funext b; simp [← Finset.sum_mul, PX.sum_one]
  rw [hsnd]; ring

/-- `H(f(ω) | f(ω)) = 0` for any random variable `f`. -/
private lemma condH_self_zero (P : ProbDist Ω) (f : Ω → α) :
    condH P f f = 0 := by
  classical
  unfold condH condEntropy
  have heq : shannonEntropy (P.map fun ω => (f ω, f ω)) = shannonEntropy (P.map f) := by
    have h1' : P.map (fun ω => (f ω, f ω)) = (P.map f).map (fun x => (x, x)) := by
      rw [map_comp_eq]; rfl
    rw [h1']
    unfold shannonEntropy ProbDist.map; dsimp only
    have hterm : ∀ p : α × α,
        (∑ a' : α, @ite ℝ ((a', a') = p) (Classical.propDecidable _) ((P.map f).pmf a') 0) =
        if p.1 = p.2 then (P.map f).pmf p.1 else 0 := by
      intro ⟨a, b⟩
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, Finset.sum_eq_single a]
        · simp
        · intro a' _ hne
          have : (a', a') ≠ (a, a) := fun h => hne (congrArg Prod.fst h)
          simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun a' _ => by
          have : (a', a') ≠ (a, b) := fun h => hab ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
          simp [this]
    have hsum_eq :
        (∑ p : α × α, negPLogP (∑ a' : α, @ite ℝ ((a', a') = p) (Classical.propDecidable _) ((P.map f).pmf a') 0)) =
        ∑ p : α × α, negPLogP (if p.1 = p.2 then (P.map f).pmf p.1 else 0) :=
      Finset.sum_congr rfl fun p _ => congrArg negPLogP (hterm p)
    change (∑ p : α × α, negPLogP (∑ a' : α, @ite ℝ ((a', a') = p) (Classical.propDecidable _) ((P.map f).pmf a') 0)) = _
    rw [hsum_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp; rfl
    · intro b _ hne; simp [hne.symm, negPLogP_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsnd : (P.map fun ω => (f ω, f ω)).snd = P.map f := by
    unfold ProbDist.snd ProbDist.map; congr 1; funext a; dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (f ω)]
    · by_cases h : f ω = a <;> simp [h]
    · intro b _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [heq, hsnd, sub_self]

/-- Fano's inequality in base `q`: for any decoder `dec : β → α` on `Fin m → Fq` (`2 ≤ |Fq|`),
`H_q(X | Y) ≤ 1 + P_e * m`. -/
lemma condHQ_fano_vec {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ProbDist Ω) (m : ℕ) (f : Ω → (Fin m → Fq)) (g : Ω → β) (dec : β → (Fin m → Fq)) :
    condHQ (Fintype.card Fq) P f g ≤
      1 + estErrorProb (P.map (fun ω => (f ω, g ω))) dec * (m : ℝ) := by
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  have hlog : 0 < log2 (Fintype.card Fq : ℝ) := log2_nat_pos hq
  have hlog1 : 1 ≤ log2 (Fintype.card Fq : ℝ) := by
    unfold log2
    have h2 : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by exact_mod_cast hq
    rw [one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact Real.log_le_log (by norm_num) h2
  have hfano := fano_inequality_card (P.map (fun ω => (f ω, g ω))) dec
  have hbin : binaryEntropy (estErrorProb (P.map (fun ω => (f ω, g ω))) dec) ≤ 1 :=
    binaryEntropy_le_one (estErrorProb_nonneg _ _) (estErrorProb_le_one _ _)
  have hcard : log2 (Fintype.card (Fin m → Fq) : ℝ) = (m : ℝ) * log2 (Fintype.card Fq : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    unfold log2
    rw [Real.log_pow, mul_div_assoc]
  rw [hcard] at hfano
  unfold condHQ condH
  rw [div_le_iff₀ hlog]
  nlinarith

end ConverseEntropyHelpers

/-! ### Nonasymptotic Phase-2 Converse (Appendix C, Eqs. (11)–(12)) -/

section Phase2Converse

/-- Eight residual message blocks in the genie-aided Phase-2 problem of Appendix C. -/
abbrev ResidualMsg (Fq : Type*) (a12 a13 a14 b21 b23 b24 c3 c4 : ℕ) :=
  ((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) ×
   (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq))) ×
  ((Fin c3 → Fq) × (Fin c4 → Fq))

/-- Explicit Fano slack term in the nonasymptotic Phase-2 converse.
Notice it is linear in `(1 + e_k * block_size_k)` with coefficients depending only on `P`. -/
noncomputable def phase2FanoSlack (P : ReceptionLaw 4)
    (a12 a13 a14 b21 b23 b24 c3 c4 : ℕ) (e1 e2 e3 e4 : ℝ) : ℝ :=
  let d1 := 1 + e1 * (a12 + a13 + a14 : ℝ)
  let d2 := 1 + e2 * (b21 + b23 + b24 : ℝ)
  let d3 := 1 + e3 * (c3 : ℝ)
  let d4 := 1 + e4 * (c4 : ℝ)
  (pRec P {1, 2} / (D4 P * pRec P {2})) * d3 +
  (pRec P {1, 3} / (D4 P * pRec P {3})) * d4 +
  (1 / D4 P) * (d2 + (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) * d1)

/-- Helper: `H_q(Fin m → Fq | independent) = m` for a projection of a uniform product distribution. -/
private lemma condHQ_uniform_coord {Fq β : Type*} [Fintype Fq] [Nonempty Fq] [Fintype β] [Nonempty β]
    (hq : 2 ≤ Fintype.card Fq) (m : ℕ) :
    condHQ (Fintype.card Fq) (ProbDist.uniform (α := (Fin m → Fq) × β)) Prod.fst Prod.snd =
      (m : ℝ) := by
  have hprod : (ProbDist.uniform (α := (Fin m → Fq) × β)).map (fun p => (p.1, p.2)) =
      (ProbDist.uniform (α := Fin m → Fq)).prod (ProbDist.uniform (α := β)) := by
    classical
    unfold ProbDist.uniform ProbDist.map ProbDist.prod
    congr 1; funext ⟨x, y⟩; dsimp only
    rw [Finset.sum_eq_single (x, y)]
    · simp only [ite_true, Fintype.card_prod, Nat.cast_mul]; ring
    · intro p _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold condHQ
  rw [condH_of_indep _ _ _ _ _ hprod, shannonEntropy_uniform, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  have hlogq : Real.log (Fintype.card Fq : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < Fintype.card Fq by omega)))
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold log2
  rw [Real.log_pow]
  field_simp [hlogq, hlog2]

/-- Helper: pushing forward `uniform (α := α₁ × α₂) × E` along `e : Msg ≃ α₁ × α₂` gives
`H_q(proj1 | proj2, E) = log_q |α₁|`. -/
private lemma condHQ_split_uniform {Fq Msg α₁ α₂ E : Type*}
    [Fintype Fq] [Fintype Msg] [Nonempty Msg] [Fintype α₁] [Fintype α₂] [Fintype E]
    [Nonempty α₁] [Nonempty α₂]
    (_hq : 2 ≤ Fintype.card Fq) (PE : ProbDist E)
    (e : Msg ≃ α₁ × α₂) :
    condHQ (Fintype.card Fq) ((ProbDist.uniform (α := Msg)).prod PE)
      (fun ω => (e ω.1).1) (fun ω => ((e ω.1).2, ω.2)) =
      log2 (Fintype.card α₁ : ℝ) / log2 (Fintype.card Fq : ℝ) := by
  have hprod : ((ProbDist.uniform (α := Msg)).prod PE).map
      (fun ω => ((e ω.1).1, ((e ω.1).2, ω.2))) =
      (ProbDist.uniform (α := α₁)).prod ((ProbDist.uniform (α := α₂)).prod PE) := by
    classical
    unfold ProbDist.uniform ProbDist.map ProbDist.prod
    congr 1; funext ⟨a1, a2, ev⟩; dsimp only
    rw [Finset.sum_eq_single (e.symm (a1, a2), ev)]
    · have he : e (e.symm (a1, a2)) = (a1, a2) := e.apply_symm_apply (a1, a2)
      simp only [he, ite_true]
      have hcard : Fintype.card Msg = Fintype.card α₁ * Fintype.card α₂ := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      rw [hcard, Nat.cast_mul]; ring
    · intro ⟨m, ev'⟩ _ hne
      have : ((e m).1, ((e m).2, ev')) ≠ (a1, (a2, ev)) := fun h => hne (by
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨h1, h2, rfl⟩
        have hm : e m = (a1, a2) := Prod.ext h1 h2
        rw [← hm, e.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold condHQ
  rw [condH_of_indep _ _ _ _ _ hprod, shannonEntropy_uniform]

/-- Helper: `log₂ |(Fin m → Fq)| / log₂ |Fq| = m`. -/
private lemma log2_card_vec_div {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq) (m : ℕ) :
    log2 (Fintype.card (Fin m → Fq) : ℝ) / log2 (Fintype.card Fq : ℝ) = (m : ℝ) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hlogq : Real.log (Fintype.card Fq : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < Fintype.card Fq by omega)))
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold log2
  rw [Real.log_pow]
  field_simp [hlogq, hlog2]

/-- Helper: `log₂ |(Fin m₁ → Fq) × (Fin m₂ → Fq)| / log₂ |Fq| = m₁ + m₂`. -/
private lemma log2_card_prod_vec_div {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (m₁ m₂ : ℕ) :
    log2 (Fintype.card ((Fin m₁ → Fq) × (Fin m₂ → Fq)) : ℝ) / log2 (Fintype.card Fq : ℝ) =
      (m₁ : ℝ) + (m₂ : ℝ) := by
  have hpos1 : (0 : ℝ) < (Fintype.card (Fin m₁ → Fq) : ℝ) := by
    haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hpos2 : (0 : ℝ) < (Fintype.card (Fin m₂ → Fq) : ℝ) := by
    haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, log2_mul_pos hpos1 hpos2, add_div,
    log2_card_vec_div hq m₁, log2_card_vec_div hq m₂]

private lemma prod_map_fst' {α' β' γ' : Type*} [Fintype α'] [Fintype β'] [Fintype γ']
    (Q : ProbDist α') (P : ProbDist β') (f : α' → γ') :
    (Q.map f).prod P = (Q.prod P).map (fun ab => (f ab.1, ab.2)) := by
  classical
  unfold ProbDist.prod ProbDist.map
  congr 1; funext ⟨c, e⟩
  dsimp only
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single e]
  · by_cases h : f a = c <;> simp [h]
  · intro e' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma phase2_ratio {Fq Msg ZT : Type*}
    [Fintype Fq] [Nonempty Fq] [Fintype Msg] [Nonempty Msg] [Fintype ZT]
    (hq : 2 ≤ Fintype.card Fq) (P : ReceptionLaw 4) (n2 : ℕ)
    (enc : ∀ t : Fin n2, Msg → (Fin t.1 → Finset (Fin 4)) → Fq)
    (Z : Msg → ZT) {S S' : Finset (Fin 4)} (hSS' : S ⊆ S') (hpS : 0 < pRec P S) :
    let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun T ω => obsSubset (fun t m _ => enc t m) T (ω.1, ()) ω.2
    condHQ (Fintype.card Fq) Q (Y S') (fun ω => (Z ω.1, ω.2)) / pRec P S' ≤
      condHQ (Fintype.card Fq) Q (Y S) (fun ω => (Z ω.1, ω.2)) / pRec P S ∧
    condHQ (Fintype.card Fq) Q (Y S) (fun ω => (Z ω.1, ω.2)) / pRec P S ≤ (n2 : ℝ) := by
  dsimp only
  let PMZ : ProbDist (Msg × ZT) := (ProbDist.uniform (α := Msg)).map (fun m => (m, Z m))
  have h := erasure_ratio_ineq hq P PMZ (fun t m _ => enc t m) hSS' hpS
  have heq : ∀ T : Finset (Fin 4),
      outputCondDist P PMZ (fun t m _ => enc t m) T =
      ((ProbDist.uniform (α := Msg)).prod (iidDist P n2)).map
        (fun ω => (obsSubset (fun t m _ => enc t m) T (ω.1, ()) ω.2, (Z ω.1, ω.2))) := by
    intro T
    unfold outputCondDist PMZ
    rw [prod_map_fst' (ProbDist.uniform (α := Msg)) (iidDist P n2) (fun m => (m, Z m)),
      map_comp_eq]
    rfl
  unfold condEntropyBaseQ at h
  unfold condHQ condH
  rwa [heq S', heq S] at h

/-- Helper (Steps 1–2 of Appendix C, eqs. (11)–(12)):
combines Receivers 3 & 4 with the Receiver-2 message expansion. -/
private lemma phase2_steps12 {Fq : Type*} [Fintype Fq] [Nonempty Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    (n2 a12 a13 a14 b21 b23 b24 c3 c4 : ℕ)
    (enc : ∀ t : Fin n2,
      ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 → (Fin t.1 → Finset (Fin 4)) → Fq)
    (d2 d3 d4 : ℝ)
    (hfano2 : condHQ (Fintype.card Fq)
        ((ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2))
        (fun ω => ω.1.1.2)
        (fun ω => (obsSubset (fun t m _ => enc t m) {1} (ω.1, ()) ω.2,
          ((ω.1.1.1.1.1, ω.1.2), ω.2))) ≤ d2)
    (hfano3 : condHQ (Fintype.card Fq)
        ((ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2))
        (fun ω => ω.1.2.1)
        (fun ω => (obsSubset (fun t m _ => enc t m) {2} (ω.1, ()) ω.2,
          (((ω.1.1.1.1.2, ω.1.1.2.1.2), ω.1.2.2), ω.2))) ≤ d3)
    (hfano4 : condHQ (Fintype.card Fq)
        ((ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2))
        (fun ω => ω.1.2.2)
        (fun ω => (obsSubset (fun t m _ => enc t m) {3} (ω.1, ()) ω.2,
          (((ω.1.1.1.2, ω.1.1.2.2), ω.1.2.1), ω.2))) ≤ d4) :
    let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
    let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
    let q := Fintype.card Fq
    let Phi : ℝ :=
      condHQ q Q (Y {1, 2}) (fun ω => ((ω.1.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) +
      condHQ q Q (Y {1, 3}) (fun ω => ((ω.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) -
      condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
      condHQ q Q (Y {1}) (fun ω => ((ω.1.1.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))
    (n2 : ℝ) - (pRec P {1, 2} / (D4 P * pRec P {2})) * (c3 : ℝ)
             - (pRec P {1, 3} / (D4 P * pRec P {3})) * (c4 : ℝ) ≥
      (1 / D4 P) * ((b21 + b23 + b24 : ℝ) + Phi - d2) -
      (pRec P {1, 2} / (D4 P * pRec P {2})) * d3 -
      (pRec P {1, 3} / (D4 P * pRec P {3})) * d4 := by
  dsimp only
  let q := Fintype.card Fq
  have hlog : 0 < log2 (q : ℝ) := log2_nat_pos hq
  let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
  let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
    fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
  have hp0 : 0 < pRec P {0} := hp 0
  have hp1 : 0 < pRec P {1} := hp 1
  have hp2 : 0 < pRec P {2} := hp 2
  have hp3 : 0 < pRec P {3} := hp 3
  have hp12 : 0 < pRec P {1, 2} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp13 : 0 < pRec P {1, 3} := lt_of_lt_of_le hp3 (pRec_mono P (by decide))
  have hD : 0 < D4 P := D4_pos P hp2 hp3
  let A12 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a12 → Fq) := fun ω => ω.1.1.1.1.1
  let A13 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a13 → Fq) := fun ω => ω.1.1.1.1.2
  let A14 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a14 → Fq) := fun ω => ω.1.1.1.2
  let B21 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin b21 → Fq) := fun ω => ω.1.1.2.1.1
  let B23 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin b23 → Fq) := fun ω => ω.1.1.2.1.2
  let B24 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin b24 → Fq) := fun ω => ω.1.1.2.2
  let C3  : Msg × (Fin n2 → Finset (Fin 4)) → (Fin c3 → Fq)  := fun ω => ω.1.2.1
  let C4  : Msg × (Fin n2 → Finset (Fin 4)) → (Fin c4 → Fq)  := fun ω => ω.1.2.2
  have hY_proj : ∀ {S S' : Finset (Fin 4)}, S ⊆ S' →
      ∃ f : (Fin n2 → Option Fq) → (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq),
        ∀ ω, Y S ω = f (Y S' ω) ω.2 := by
    intro S S' hSS'
    refine ⟨fun y E t => if (E t ∩ S).Nonempty then y t else none, fun ω => ?_⟩
    funext t; dsimp only [Y, obsSubset]
    by_cases hS : (ω.2 t ∩ S).Nonempty
    · have hS' : (ω.2 t ∩ S').Nonempty := hS.mono (Finset.inter_subset_inter_left hSS')
      simp [hS, hS']
    · simp [hS]
  -- Step 1 (Receivers 3 & 4, eq. (11)):
  -- `p(2) n2 ≥ H_q(Y_2 | A13, B23, C4, E) ≥ c3 + (p(2)/p(1,2)) H_q(Y_{12} | A13, B23, M34, E) - d3`
  have hC3_ent : condHQ q Q C3 (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2)) = (c3 : ℝ) := by
    have hle : condHQ q Q C3 (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2)) ≥
        condHQ q Q C3 (fun ω => ((ω.1.1, C4 ω), ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q C3 (fun ω => ((ω.1.1, C4 ω), ω.2))
          (fun p => (((p.1.1.1.1.2, p.1.1.2.1.2), p.1.2), p.2))) (le_of_lt hlog)
    have hge : condHQ q Q C3 (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2)) ≤ (c3 : ℝ) := by
      unfold condHQ condH
      rw [div_le_iff₀ hlog]
      have hc := condEntropy_le_log2_card (Q.map fun ω => (C3 ω, (((A13 ω, B23 ω), C4 ω), ω.2)))
      have hcard := log2_card_vec_div (Fq := Fq) hq c3
      have hcard' : log2 (Fintype.card (Fin c3 → Fq) : ℝ) = (c3 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hcard
      linarith
    let eC3 : Msg ≃ (Fin c3 → Fq) ×
        (((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) ×
          (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq))) × (Fin c4 → Fq)) :=
      { toFun := fun m => (m.2.1, (m.1, m.2.2))
        invFun := fun p => (p.2.1, (p.1, p.2.2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq := condHQ_split_uniform hq (iidDist P n2) eC3
    rw [log2_card_vec_div hq c3] at heq
    change condHQ q Q C3 (fun ω => ((ω.1.1, C4 ω), ω.2)) = (c3 : ℝ) at heq
    linarith
  have hC4_ent : condHQ q Q C4 (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2)) = (c4 : ℝ) := by
    have hle : condHQ q Q C4 (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2)) ≥
        condHQ q Q C4 (fun ω => ((ω.1.1, C3 ω), ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q C4 (fun ω => ((ω.1.1, C3 ω), ω.2))
          (fun p => (((p.1.1.1.2, p.1.1.2.2), p.1.2), p.2))) (le_of_lt hlog)
    have hge : condHQ q Q C4 (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2)) ≤ (c4 : ℝ) := by
      unfold condHQ condH
      rw [div_le_iff₀ hlog]
      have hc := condEntropy_le_log2_card (Q.map fun ω => (C4 ω, (((A14 ω, B24 ω), C3 ω), ω.2)))
      have hcard := log2_card_vec_div (Fq := Fq) hq c4
      have hcard' : log2 (Fintype.card (Fin c4 → Fq) : ℝ) = (c4 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hcard
      linarith
    let eC4 : Msg ≃ (Fin c4 → Fq) ×
        (((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) ×
          (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq))) × (Fin c3 → Fq)) :=
      { toFun := fun m => (m.2.2, (m.1, m.2.1))
        invFun := fun p => (p.2.1, (p.2.2, p.1))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have heq := condHQ_split_uniform hq (iidDist P n2) eC4
    rw [log2_card_vec_div hq c4] at heq
    change condHQ q Q C4 (fun ω => ((ω.1.1, C3 ω), ω.2)) = (c4 : ℝ) at heq
    linarith
  -- Receiver 3 bound:
  have hRx3 : (c3 : ℝ) + (pRec P {2} / pRec P {1, 2}) *
      condHQ q Q (Y {1, 2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) - d3 ≤
      pRec P {2} * (n2 : ℝ) := by
    have hrat1 := (phase2_ratio hq P n2 enc (fun m => ((m.1.1.1.2, m.1.2.1.2), m.2.2)) (by decide : ({2} : Finset (Fin 4)) ⊆ {2}) hp2).2
    have hrat2 := (phase2_ratio hq P n2 enc (fun m => ((m.1.1.1.2, m.1.2.1.2), m.2)) (by decide : ({2} : Finset (Fin 4)) ⊆ {1, 2}) hp2).1
    have hsw := condH_chain_swap Q C3 (Y {2}) (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2))
    have hswq : condHQ q Q C3 (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2)) +
        condHQ q Q (Y {2}) (fun ω => (C3 ω, (((A13 ω, B23 ω), C4 ω), ω.2))) =
        condHQ q Q (Y {2}) (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2)) +
        condHQ q Q C3 (fun ω => (Y {2} ω, (((A13 ω, B23 ω), C4 ω), ω.2))) := by
      unfold condHQ; rw [← add_div, ← add_div, hsw]
    have hreord : condHQ q Q (Y {2}) (fun ω => (C3 ω, (((A13 ω, B23 ω), C4 ω), ω.2))) =
        condHQ q Q (Y {2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) := by
      unfold condHQ
      congr 1
      let e : (Fin c3 → Fq) × ((((Fin a13 → Fq) × (Fin b23 → Fq)) × (Fin c4 → Fq)) × (Fin n2 → Finset (Fin 4))) ≃
          (((Fin a13 → Fq) × (Fin b23 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4)) :=
        { toFun := fun (c3v, (((a13v, b23v), c4v), ev)) => (((a13v, b23v), (c3v, c4v)), ev)
          invFun := fun (((a13v, b23v), (c3v, c4v)), ev) => (c3v, (((a13v, b23v), c4v), ev))
          left_inv := fun (_, (((_, _), _), _)) => rfl
          right_inv := fun (((_, _), (_, _)), _) => rfl }
      exact (condH_map_snd_equiv Q (Y {2}) _ e).symm
    rw [hC3_ent, hreord] at hswq
    have h1 : condHQ q Q (Y {2}) (fun ω => (((A13 ω, B23 ω), C4 ω), ω.2)) ≤ pRec P {2} * (n2 : ℝ) := by
      rw [div_le_iff₀ hp2] at hrat1; linarith
    have h2 : (pRec P {2} / pRec P {1, 2}) * condHQ q Q (Y {1, 2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) ≤
        condHQ q Q (Y {2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) := by
      have := (div_le_div_iff₀ hp12 hp2).mp hrat2
      rw [div_mul_eq_mul_div, div_le_iff₀ hp12]; linarith
    linarith
  -- Receiver 4 bound (symmetric):
  have hRx4 : (c4 : ℝ) + (pRec P {3} / pRec P {1, 3}) *
      condHQ q Q (Y {1, 3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) - d4 ≤
      pRec P {3} * (n2 : ℝ) := by
    have hrat1 := (phase2_ratio hq P n2 enc (fun m => ((m.1.1.2, m.1.2.2), m.2.1)) (by decide : ({3} : Finset (Fin 4)) ⊆ {3}) hp3).2
    have hrat2 := (phase2_ratio hq P n2 enc (fun m => ((m.1.1.2, m.1.2.2), m.2)) (by decide : ({3} : Finset (Fin 4)) ⊆ {1, 3}) hp3).1
    have hsw := condH_chain_swap Q C4 (Y {3}) (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2))
    have hswq : condHQ q Q C4 (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2)) +
        condHQ q Q (Y {3}) (fun ω => (C4 ω, (((A14 ω, B24 ω), C3 ω), ω.2))) =
        condHQ q Q (Y {3}) (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2)) +
        condHQ q Q C4 (fun ω => (Y {3} ω, (((A14 ω, B24 ω), C3 ω), ω.2))) := by
      unfold condHQ; rw [← add_div, ← add_div, hsw]
    have hreord : condHQ q Q (Y {3}) (fun ω => (C4 ω, (((A14 ω, B24 ω), C3 ω), ω.2))) =
        condHQ q Q (Y {3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) := by
      unfold condHQ
      congr 1
      let e : (Fin c4 → Fq) × ((((Fin a14 → Fq) × (Fin b24 → Fq)) × (Fin c3 → Fq)) × (Fin n2 → Finset (Fin 4))) ≃
          (((Fin a14 → Fq) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4)) :=
        { toFun := fun (c4v, (((a14v, b24v), c3v), ev)) => (((a14v, b24v), (c3v, c4v)), ev)
          invFun := fun (((a14v, b24v), (c3v, c4v)), ev) => (c4v, (((a14v, b24v), c3v), ev))
          left_inv := fun (_, (((_, _), _), _)) => rfl
          right_inv := fun (((_, _), (_, _)), _) => rfl }
      exact (condH_map_snd_equiv Q (Y {3}) _ e).symm
    rw [hC4_ent, hreord] at hswq
    have h1 : condHQ q Q (Y {3}) (fun ω => (((A14 ω, B24 ω), C3 ω), ω.2)) ≤ pRec P {3} * (n2 : ℝ) := by
      rw [div_le_iff₀ hp3] at hrat1; linarith
    have h2 : (pRec P {3} / pRec P {1, 3}) * condHQ q Q (Y {1, 3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) ≤
        condHQ q Q (Y {3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) := by
      have := (div_le_div_iff₀ hp13 hp3).mp hrat2
      rw [div_mul_eq_mul_div, div_le_iff₀ hp13]; linarith
    linarith
  -- Combine Receivers 3 and 4 into eq. (11):
  have heq11 :
      (1 / D4 P) * (condHQ q Q (Y {1, 2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) +
                    condHQ q Q (Y {1, 3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2))) -
        (pRec P {1, 2} / (D4 P * pRec P {2})) * d3 -
        (pRec P {1, 3} / (D4 P * pRec P {3})) * d4 ≤
      (n2 : ℝ) - (pRec P {1, 2} / (D4 P * pRec P {2})) * (c3 : ℝ)
               - (pRec P {1, 3} / (D4 P * pRec P {3})) * (c4 : ℝ) := by
    have w3 : 0 ≤ pRec P {1, 2} / (D4 P * pRec P {2}) := div_nonneg (le_of_lt hp12) (mul_nonneg (le_of_lt hD) (le_of_lt hp2))
    have w4 : 0 ≤ pRec P {1, 3} / (D4 P * pRec P {3}) := div_nonneg (le_of_lt hp13) (mul_nonneg (le_of_lt hD) (le_of_lt hp3))
    have hm3 := mul_le_mul_of_nonneg_left hRx3 w3
    have hm4 := mul_le_mul_of_nonneg_left hRx4 w4
    have hcoeff_n : (pRec P {1, 2} / (D4 P * pRec P {2})) * (pRec P {2} * (n2 : ℝ)) +
        (pRec P {1, 3} / (D4 P * pRec P {3})) * (pRec P {3} * (n2 : ℝ)) = (n2 : ℝ) := by
      unfold D4 at hD ⊢; field_simp [ne_of_gt hp2, ne_of_gt hp3, ne_of_gt hD]
    have hcoeff_y3 : (pRec P {1, 2} / (D4 P * pRec P {2})) * (pRec P {2} / pRec P {1, 2}) = 1 / D4 P := by
      field_simp [ne_of_gt hp2, ne_of_gt hp12, ne_of_gt hD]
    have hcoeff_y4 : (pRec P {1, 3} / (D4 P * pRec P {3})) * (pRec P {3} / pRec P {1, 3}) = 1 / D4 P := by
      field_simp [ne_of_gt hp3, ne_of_gt hp13, ne_of_gt hD]
    have hsum := add_le_add hm3 hm4
    simp only [mul_sub, mul_add, ← mul_assoc] at hsum
    rw [hcoeff_y3, hcoeff_y4] at hsum
    linarith [hsum, hcoeff_n]
  -- Step 2 (Expanding receiver 2's messages, eq. (12)):
  -- Express `H_q(Y_{12} | A13, B23, M34, E) + H_q(Y_{13} | A14, B24, M34, E) ≥ |B| + Φ - d2`.
  let Phi : ℝ :=
    condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
    condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
    condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
    condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2))
  -- Uniform entropies for `(B21, B24)`, `(B21, B23)`, and `B = (B21, B23, B24)`:
  have hB21_24_ent : condHQ q Q (fun ω => (B21 ω, B24 ω))
      (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) = (b21 : ℝ) + (b24 : ℝ) := by
    have hle : condHQ q Q (fun ω => (B21 ω, B24 ω)) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) ≥
        condHQ q Q (fun ω => (B21 ω, B24 ω)) (fun ω => (((ω.1.1.1, B23 ω), ω.1.2), ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q _ (fun ω => (((ω.1.1.1, B23 ω), ω.1.2), ω.2))
          (fun p => (((p.1.1.1.1.2, p.1.1.2), p.1.2), p.2))) (le_of_lt hlog)
    have hge : condHQ q Q (fun ω => (B21 ω, B24 ω)) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) ≤
        (b21 : ℝ) + (b24 : ℝ) := by
      unfold condHQ condH; rw [div_le_iff₀ hlog]
      have hc := condEntropy_le_log2_card (Q.map fun ω => ((B21 ω, B24 ω), (((A13 ω, B23 ω), ω.1.2), ω.2)))
      have hcard := log2_card_prod_vec_div (Fq := Fq) hq b21 b24
      have hcard' : log2 (Fintype.card ((Fin b21 → Fq) × (Fin b24 → Fq)) : ℝ) = ((b21 : ℝ) + (b24 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hcard
      linarith
    let eB14 : Msg ≃ ((Fin b21 → Fq) × (Fin b24 → Fq)) ×
        (((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) × (Fin b23 → Fq)) ×
          ((Fin c3 → Fq) × (Fin c4 → Fq))) :=
      { toFun := fun m => ((m.1.2.1.1, m.1.2.2), ((m.1.1, m.1.2.1.2), m.2))
        invFun := fun p => ((p.2.1.1, ((p.1.1, p.2.1.2), p.1.2)), p.2.2)
        left_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    have heq := condHQ_split_uniform hq (iidDist P n2) eB14
    rw [log2_card_prod_vec_div hq b21 b24] at heq
    change condHQ q Q (fun ω => (B21 ω, B24 ω)) (fun ω => (((ω.1.1.1, B23 ω), ω.1.2), ω.2)) = (b21 : ℝ) + (b24 : ℝ) at heq
    linarith
  have hB21_23_ent : condHQ q Q (fun ω => (B21 ω, B23 ω))
      (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) = (b21 : ℝ) + (b23 : ℝ) := by
    have hle : condHQ q Q (fun ω => (B21 ω, B23 ω)) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) ≥
        condHQ q Q (fun ω => (B21 ω, B23 ω)) (fun ω => (((ω.1.1.1, B24 ω), ω.1.2), ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q _ (fun ω => (((ω.1.1.1, B24 ω), ω.1.2), ω.2))
          (fun p => (((p.1.1.1.2, p.1.1.2), p.1.2), p.2))) (le_of_lt hlog)
    have hge : condHQ q Q (fun ω => (B21 ω, B23 ω)) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) ≤
        (b21 : ℝ) + (b23 : ℝ) := by
      unfold condHQ condH; rw [div_le_iff₀ hlog]
      have hc := condEntropy_le_log2_card (Q.map fun ω => ((B21 ω, B23 ω), (((A14 ω, B24 ω), ω.1.2), ω.2)))
      have hcard := log2_card_prod_vec_div (Fq := Fq) hq b21 b23
      have hcard' : log2 (Fintype.card ((Fin b21 → Fq) × (Fin b23 → Fq)) : ℝ) = ((b21 : ℝ) + (b23 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hcard
      linarith
    let eB13 : Msg ≃ ((Fin b21 → Fq) × (Fin b23 → Fq)) ×
        (((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) × (Fin b24 → Fq)) ×
          ((Fin c3 → Fq) × (Fin c4 → Fq))) :=
      { toFun := fun m => ((m.1.2.1.1, m.1.2.1.2), ((m.1.1, m.1.2.2), m.2))
        invFun := fun p => ((p.2.1.1, ((p.1.1, p.1.2), p.2.1.2)), p.2.2)
        left_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    have heq := condHQ_split_uniform hq (iidDist P n2) eB13
    rw [log2_card_prod_vec_div hq b21 b23] at heq
    change condHQ q Q (fun ω => (B21 ω, B23 ω)) (fun ω => (((ω.1.1.1, B24 ω), ω.1.2), ω.2)) = (b21 : ℝ) + (b23 : ℝ) at heq
    linarith
  have hB_ent : condHQ q Q (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.2)) = (b21 + b23 + b24 : ℝ) := by
    have hle : condHQ q Q (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.2)) ≥
        condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q _ (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) (fun p => (p.1.2, p.2))) (le_of_lt hlog)
    have hge : condHQ q Q (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.2)) ≤ (b21 + b23 + b24 : ℝ) := by
      unfold condHQ condH; rw [div_le_iff₀ hlog]
      have hc := condEntropy_le_log2_card (Q.map fun ω => (ω.1.1.2, (ω.1.2, ω.2)))
      have h1 := log2_card_prod_vec_div (Fq := Fq) hq b21 b23
      have h2 := log2_card_vec_div (Fq := Fq) hq b24
      have hp1' : (0 : ℝ) < (Fintype.card ((Fin b21 → Fq) × (Fin b23 → Fq)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hp2' : (0 : ℝ) < (Fintype.card (Fin b24 → Fq) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hcard : log2 (Fintype.card (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) : ℝ) =
          (b21 + b23 + b24 : ℝ) * log2 (q : ℝ) := by
        rw [Fintype.card_prod, Nat.cast_mul, log2_mul_pos hp1' hp2',
          (div_eq_iff (ne_of_gt hlog)).mp h1, (div_eq_iff (ne_of_gt hlog)).mp h2]; ring
      linarith
    let eB : Msg ≃ (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) ×
        ((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) :=
      { toFun := fun m => (m.1.2, (m.1.1, m.2))
        invFun := fun p => ((p.2.1, p.1), p.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have heq := condHQ_split_uniform hq (iidDist P n2) eB
    have h1 := log2_card_prod_vec_div (Fq := Fq) hq b21 b23
    have h2 := log2_card_vec_div (Fq := Fq) hq b24
    have hp1' : (0 : ℝ) < (Fintype.card ((Fin b21 → Fq) × (Fin b23 → Fq)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp2' : (0 : ℝ) < (Fintype.card (Fin b24 → Fq) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard : log2 (Fintype.card (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) : ℝ) / log2 (q : ℝ) =
        (b21 + b23 + b24 : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul, log2_mul_pos hp1' hp2', add_div, h1, h2]
    rw [hcard] at heq
    change condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) = (b21 + b23 + b24 : ℝ) at heq
    linarith
  have hB_ent_A12 : condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((A12 ω, ω.1.2), ω.2)) = (b21 + b23 + b24 : ℝ) := by
    have hle1 : condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((A12 ω, ω.1.2), ω.2)) ≤
        condHQ q Q (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q _ (fun ω => ((A12 ω, ω.1.2), ω.2)) (fun p => (p.1.2, p.2))) (le_of_lt hlog)
    have hle2 : condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) ≤
        condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((A12 ω, ω.1.2), ω.2)) := by
      unfold condHQ
      exact div_le_div_of_nonneg_right
        (condH_le_comp_snd Q _ (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) (fun p => ((p.1.1.1.1, p.1.2), p.2))) (le_of_lt hlog)
    let eB : Msg ≃ (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) ×
        ((((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) :=
      { toFun := fun m => (m.1.2, (m.1.1, m.2))
        invFun := fun p => ((p.2.1, p.1), p.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have heq := condHQ_split_uniform hq (iidDist P n2) eB
    have h1 := log2_card_prod_vec_div (Fq := Fq) hq b21 b23
    have h2 := log2_card_vec_div (Fq := Fq) hq b24
    have hp1' : (0 : ℝ) < (Fintype.card ((Fin b21 → Fq) × (Fin b23 → Fq)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hp2' : (0 : ℝ) < (Fintype.card (Fin b24 → Fq) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcard : log2 (Fintype.card (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) : ℝ) / log2 (q : ℝ) =
        (b21 + b23 + b24 : ℝ) := by
      rw [Fintype.card_prod, Nat.cast_mul, log2_mul_pos hp1' hp2', add_div, h1, h2]
    rw [hcard] at heq
    change condHQ q Q (fun ω => ω.1.1.2) (fun ω => ((ω.1.1.1, ω.1.2), ω.2)) = (b21 + b23 + b24 : ℝ) at heq
    linarith
  -- Step 2a: Expand `H_q(Y_{12} | A13, B23, M34, E)` and `H_q(Y_{13} | A14, B24, M34, E)`.
  have hexp2 :
      (b21 + b23 + b24 : ℝ) + Phi - d2 ≤
        condHQ q Q (Y {1, 2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) +
        condHQ q Q (Y {1, 3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) := by
    -- Chain rule on `Y_{12}` and `(B21, B24)`
    have hsw12 : condHQ q Q (Y {1, 2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) =
        (b21 : ℝ) + (b24 : ℝ) +
        condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
        condHQ q Q (fun ω => (B21 ω, B24 ω))
          (fun ω => (Y {1, 2} ω, (((A13 ω, B23 ω), ω.1.2), ω.2))) := by
      have hsw := condH_chain_swap Q (fun ω => (B21 ω, B24 ω)) (Y {1, 2})
        (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2))
      have hre : condH Q (Y {1, 2}) (fun ω => ((B21 ω, B24 ω), (((A13 ω, B23 ω), ω.1.2), ω.2))) =
          condH Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
        let e : ((Fin b21 → Fq) × (Fin b24 → Fq)) ×
            ((((Fin a13 → Fq) × (Fin b23 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4))) ≃
            ((Fin a13 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) ×
              (Fin n2 → Finset (Fin 4)) :=
          { toFun := fun ((v21, v24), (((v13, v23), m34), ev)) => ((v13, (((v21, v23), v24), m34)), ev)
            invFun := fun ((v13, (((v21, v23), v24), m34)), ev) => ((v21, v24), (((v13, v23), m34), ev))
            left_inv := fun ((_, _), (((_, _), _), _)) => rfl
            right_inv := fun ((_, (((_, _), _), _)), _) => rfl }
        exact (condH_map_snd_equiv Q (Y {1, 2}) _ e).symm
      unfold condHQ at hB21_24_ent ⊢
      rw [hre] at hsw
      have hswq : condH Q (fun ω => (B21 ω, B24 ω)) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) / log2 (q : ℝ) +
          condH Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) / log2 (q : ℝ) =
          condH Q (Y {1, 2}) (fun ω => (((A13 ω, B23 ω), ω.1.2), ω.2)) / log2 (q : ℝ) +
          condH Q (fun ω => (B21 ω, B24 ω)) (fun ω => (Y {1, 2} ω, (((A13 ω, B23 ω), ω.1.2), ω.2))) / log2 (q : ℝ) := by
        rw [← add_div, ← add_div, hsw]
      linarith
    -- Chain rule on `Y_{13}` and `(B21, B23)`
    have hsw13 : condHQ q Q (Y {1, 3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) =
        (b21 : ℝ) + (b23 : ℝ) +
        condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
        condHQ q Q (fun ω => (B21 ω, B23 ω))
          (fun ω => (Y {1, 3} ω, (((A14 ω, B24 ω), ω.1.2), ω.2))) := by
      have hsw := condH_chain_swap Q (fun ω => (B21 ω, B23 ω)) (Y {1, 3})
        (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2))
      have hre : condH Q (Y {1, 3}) (fun ω => ((B21 ω, B23 ω), (((A14 ω, B24 ω), ω.1.2), ω.2))) =
          condH Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
        let e : ((Fin b21 → Fq) × (Fin b23 → Fq)) ×
            ((((Fin a14 → Fq) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4))) ≃
            ((Fin a14 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) ×
              (Fin n2 → Finset (Fin 4)) :=
          { toFun := fun ((v21, v23), (((v14, v24), m34), ev)) => ((v14, (((v21, v23), v24), m34)), ev)
            invFun := fun ((v14, (((v21, v23), v24), m34)), ev) => ((v21, v23), (((v14, v24), m34), ev))
            left_inv := fun ((_, _), (((_, _), _), _)) => rfl
            right_inv := fun ((_, (((_, _), _), _)), _) => rfl }
        exact (condH_map_snd_equiv Q (Y {1, 3}) _ e).symm
      unfold condHQ at hB21_23_ent ⊢
      rw [hre] at hsw
      have hswq : condH Q (fun ω => (B21 ω, B23 ω)) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) / log2 (q : ℝ) +
          condH Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) / log2 (q : ℝ) =
          condH Q (Y {1, 3}) (fun ω => (((A14 ω, B24 ω), ω.1.2), ω.2)) / log2 (q : ℝ) +
          condH Q (fun ω => (B21 ω, B23 ω)) (fun ω => (Y {1, 3} ω, (((A14 ω, B24 ω), ω.1.2), ω.2))) / log2 (q : ℝ) := by
        rw [← add_div, ← add_div, hsw]
      linarith
    -- Bound the two subtracted terms by `H_q(B | M34, Y_1, E) + b21`.
    obtain ⟨f12, hf12⟩ := hY_proj (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2})
    obtain ⟨f13, hf13⟩ := hY_proj (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 3})
    have hsub1 : condHQ q Q (fun ω => (B21 ω, B24 ω))
        (fun ω => (Y {1, 2} ω, (((A13 ω, B23 ω), ω.1.2), ω.2))) ≤
        condHQ q Q (fun ω => (B21 ω, B24 ω))
          (fun ω => (B23 ω, (Y {1} ω, (ω.1.2, ω.2)))) := by
      unfold condHQ
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have h := condH_le_comp_snd Q (fun ω => (B21 ω, B24 ω))
        (fun ω => (Y {1, 2} ω, (((A13 ω, B23 ω), ω.1.2), ω.2)))
        (fun p => (p.2.1.1.2, (f12 p.1 p.2.2, (p.2.1.2, p.2.2))))
      have hcomp : ((fun p : (Fin n2 → Option Fq) ×
          ((((Fin a13 → Fq) × (Fin b23 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4))) =>
            (p.2.1.1.2, (f12 p.1 p.2.2, (p.2.1.2, p.2.2)))) ∘
          fun ω => (Y {1, 2} ω, (((A13 ω, B23 ω), ω.1.2), ω.2))) =
          fun ω => (B23 ω, (Y {1} ω, (ω.1.2, ω.2))) := by
        funext ω; simp [hf12 ω]
      rwa [hcomp] at h
    have hsub2 : condHQ q Q (fun ω => (B21 ω, B23 ω))
        (fun ω => (Y {1, 3} ω, (((A14 ω, B24 ω), ω.1.2), ω.2))) ≤
        condHQ q Q B23 (fun ω => (Y {1} ω, (ω.1.2, ω.2))) + (b21 : ℝ) := by
      have hdrop : condHQ q Q (fun ω => (B21 ω, B23 ω))
          (fun ω => (Y {1, 3} ω, (((A14 ω, B24 ω), ω.1.2), ω.2))) ≤
          condHQ q Q (fun ω => (B21 ω, B23 ω)) (fun ω => (Y {1} ω, (ω.1.2, ω.2))) := by
        unfold condHQ
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
        have h := condH_le_comp_snd Q (fun ω => (B21 ω, B23 ω))
          (fun ω => (Y {1, 3} ω, (((A14 ω, B24 ω), ω.1.2), ω.2)))
          (fun p => (f13 p.1 p.2.2, (p.2.1.2, p.2.2)))
        have hcomp : ((fun p : (Fin n2 → Option Fq) ×
            ((((Fin a14 → Fq) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4))) =>
              (f13 p.1 p.2.2, (p.2.1.2, p.2.2))) ∘
            fun ω => (Y {1, 3} ω, (((A14 ω, B24 ω), ω.1.2), ω.2))) =
            fun ω => (Y {1} ω, (ω.1.2, ω.2)) := by
          funext ω; simp [hf13 ω]
        rwa [hcomp] at h
      have hch : condHQ q Q (fun ω => (B21 ω, B23 ω)) (fun ω => (Y {1} ω, (ω.1.2, ω.2))) =
          condHQ q Q B23 (fun ω => (Y {1} ω, (ω.1.2, ω.2))) +
          condHQ q Q B21 (fun ω => (B23 ω, (Y {1} ω, (ω.1.2, ω.2)))) := by
        unfold condHQ
        rw [← add_div, ← condH_chain]
        congr 1
        exact (condH_map_fst_equiv Q (fun ω => (B21 ω, B23 ω)) _ (Equiv.prodComm _ _)).symm
      have hb21_le : condHQ q Q B21 (fun ω => (B23 ω, (Y {1} ω, (ω.1.2, ω.2)))) ≤ (b21 : ℝ) := by
        unfold condHQ condH; rw [div_le_iff₀ hlog]
        have hc := condEntropy_le_log2_card (Q.map fun ω => (B21 ω, (B23 ω, (Y {1} ω, (ω.1.2, ω.2)))))
        have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq b21)
        linarith
      linarith
    have hmerge :
        condHQ q Q B23 (fun ω => (Y {1} ω, (ω.1.2, ω.2))) +
        condHQ q Q (fun ω => (B21 ω, B24 ω)) (fun ω => (B23 ω, (Y {1} ω, (ω.1.2, ω.2)))) =
        condHQ q Q (fun ω => ω.1.1.2) (fun ω => (Y {1} ω, (ω.1.2, ω.2))) := by
      unfold condHQ; rw [← add_div, ← condH_chain]; congr 1
      let e : (Fin b23 → Fq) × ((Fin b21 → Fq) × (Fin b24 → Fq)) ≃
          ((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq) :=
        { toFun := fun (v23, (v21, v24)) => ((v21, v23), v24)
          invFun := fun ((v21, v23), v24) => (v23, (v21, v24))
          left_inv := fun (_, (_, _)) => rfl
          right_inv := fun ((_, _), _) => rfl }
      exact (condH_map_fst_equiv Q (fun ω => (B23 ω, (B21 ω, B24 ω))) _ e).symm
    -- Now express `H_q(B | Y_1, M34, E) = |B| + H_q(Y_1 | M234, E) - H_q(Y_1 | M34, E)`.
    have hB_Y1 : condHQ q Q (fun ω => ω.1.1.2) (fun ω => (Y {1} ω, (ω.1.2, ω.2))) =
        (b21 + b23 + b24 : ℝ) +
        condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) -
        condHQ q Q (Y {1}) (fun ω => (ω.1.2, ω.2)) := by
      have hsw := condH_chain_swap Q (fun ω => ω.1.1.2) (Y {1}) (fun ω => (ω.1.2, ω.2))
      have hre : condH Q (Y {1}) (fun ω => (ω.1.1.2, (ω.1.2, ω.2))) =
          condH Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) :=
        (condH_map_snd_equiv Q (Y {1}) _ (Equiv.prodAssoc _ _ _).symm).symm
      rw [hre] at hsw
      unfold condHQ at hB_ent ⊢
      have hswq : condH Q (fun ω => ω.1.1.2) (fun ω => (ω.1.2, ω.2)) / log2 (q : ℝ) +
          condH Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) / log2 (q : ℝ) =
          condH Q (Y {1}) (fun ω => (ω.1.2, ω.2)) / log2 (q : ℝ) +
          condH Q (fun ω => ω.1.1.2) (fun ω => (Y {1} ω, (ω.1.2, ω.2))) / log2 (q : ℝ) := by
        rw [← add_div, ← add_div, hsw]
      linarith
    -- And `H_q(Y_1 | M34, E) ≥ H_q(Y_1 | A12, M34, E) ≥ |B| + H_q(Y_1 | M234, A12, E) - d2`.
    have hY1_ge : (b21 + b23 + b24 : ℝ) +
        condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) - d2 ≤
        condHQ q Q (Y {1}) (fun ω => (ω.1.2, ω.2)) := by
      have h1 : condHQ q Q (Y {1}) (fun ω => ((A12 ω, ω.1.2), ω.2)) ≤
          condHQ q Q (Y {1}) (fun ω => (ω.1.2, ω.2)) := by
        unfold condHQ
        exact div_le_div_of_nonneg_right
          (condH_le_comp_snd Q (Y {1}) (fun ω => ((A12 ω, ω.1.2), ω.2)) (fun p => (p.1.2, p.2)))
          (le_of_lt hlog)
      have hsw := condH_chain_swap Q (fun ω => ω.1.1.2) (Y {1}) (fun ω => ((A12 ω, ω.1.2), ω.2))
      have hre : condH Q (Y {1}) (fun ω => (ω.1.1.2, ((A12 ω, ω.1.2), ω.2))) =
          condH Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
        let e : (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) ×
            (((Fin a12 → Fq) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4))) ≃
            ((Fin a12 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) ×
              (Fin n2 → Finset (Fin 4)) :=
          { toFun := fun (b, ((a, c), ev)) => ((a, (b, c)), ev)
            invFun := fun ((a, (b, c)), ev) => (b, ((a, c), ev))
            left_inv := fun (_, ((_, _), _)) => rfl
            right_inv := fun ((_, (_, _)), _) => rfl }
        exact (condH_map_snd_equiv Q (Y {1}) _ e).symm
      rw [hre] at hsw
      unfold condHQ at h1 hB_ent_A12 hfano2 ⊢
      have hswq : condH Q (fun ω => ω.1.1.2) (fun ω => ((A12 ω, ω.1.2), ω.2)) / log2 (q : ℝ) +
          condH Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) / log2 (q : ℝ) =
          condH Q (Y {1}) (fun ω => ((A12 ω, ω.1.2), ω.2)) / log2 (q : ℝ) +
          condH Q (fun ω => ω.1.1.2) (fun ω => (Y {1} ω, ((A12 ω, ω.1.2), ω.2))) / log2 (q : ℝ) := by
        rw [← add_div, ← add_div, hsw]
      linarith
    dsimp only [Phi]; linarith
  have h1D : 0 ≤ 1 / D4 P := div_nonneg zero_le_one (le_of_lt hD)
  have hcomb := mul_le_mul_of_nonneg_left hexp2 h1D
  dsimp only [Phi] at hcomb ⊢
  linarith

private lemma phase2_Y_dec1 {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (n2 a12 a13 a14 b21 b23 b24 c3 c4 : ℕ)
    (enc : ∀ t : Fin n2,
      ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 → (Fin t.1 → Finset (Fin 4)) → Fq)
    (d1 : ℝ)
    (hfano1 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
        fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2))) ≤ d1)
    (T : Finset (Fin 4)) (hTpos : 0 < pRec P T)
    {KT : Type*} [Fintype KT] (keep : (((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) → KT)
    (m_rem : ℝ)
    (hA_ent :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) = m_rem) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
    (pRec P T / pRec P (insert 0 T)) * (m_rem - d1) ≤
      condHQ (Fintype.card Fq) Q (Y T) (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) := by
  dsimp only at hfano1 hA_ent ⊢
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  let q := Fintype.card Fq
  have hlog : 0 < log2 (q : ℝ) := log2_nat_pos hq
  let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
  let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
    fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
  have hTsub : T ⊆ insert 0 T := Finset.subset_insert 0 T
  have h0sub : ({0} : Finset (Fin 4)) ⊆ insert 0 T := by simp
  have hp0T : 0 < pRec P (insert 0 T) := lt_of_lt_of_le hTpos (pRec_mono P hTsub)
  have hrat := (phase2_ratio hq P n2 enc
    (fun m => (keep m.1.1, (m.1.2, m.2))) hTsub hTpos).1
  have hY_proj : ∀ {S T' : Finset (Fin 4)}, S ⊆ T' →
      ∃ f : (Fin n2 → Option Fq) → (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq),
        ∀ ω, f (Y T' ω) ω.2 = Y S ω := by
    intro S T' hST
    refine ⟨fun y e t => if (e t ∩ S).Nonempty then y t else none, fun ω => ?_⟩
    funext t; dsimp only [Y, obsSubset]
    by_cases hS : (ω.2 t ∩ S).Nonempty
    · have hT' : (ω.2 t ∩ T').Nonempty := hS.mono (Finset.inter_subset_inter_left hST)
      simp [hS, hT']
    · simp [hS]
  obtain ⟨f0, hf0⟩ := hY_proj h0sub
  have hfano_drop : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => (Y (insert 0 T) ω, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))) ≤ d1 := by
    have hle : condHQ q Q (fun ω => ω.1.1.1)
        (fun ω => (Y (insert 0 T) ω, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (fun ω => ω.1.1.1) (fun ω => (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2))) := by
      unfold condHQ
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have h := condH_le_comp_snd Q (fun ω => ω.1.1.1)
        (fun ω => (Y (insert 0 T) ω, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)))
        (fun p => (f0 p.1 p.2.2, (p.2.1.2, p.2.2)))
      have hcomp : ((fun p : (Fin n2 → Option Fq) ×
          ((KT × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) ×
            (Fin n2 → Finset (Fin 4))) => (f0 p.1 p.2.2, (p.2.1.2, p.2.2))) ∘
          fun ω => (Y (insert 0 T) ω, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))) =
          fun ω => (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2)) := by
        funext ω; simp [hf0 ω]
      rwa [hcomp] at h
    linarith
  have hsw := condH_chain_swap Q (fun ω => ω.1.1.1) (Y (insert 0 T))
    (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))
  have hnn : 0 ≤ condHQ q Q (Y (insert 0 T))
      (fun ω => (ω.1.1.1, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))) :=
    condHQ_nonneg hq _ _ _
  have hY0T : m_rem - d1 ≤ condHQ q Q (Y (insert 0 T))
      (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) := by
    unfold condHQ at hA_ent hfano_drop hnn ⊢
    have hswq : condH Q (fun ω => ω.1.1.1) (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) / log2 (q : ℝ) +
        condH Q (Y (insert 0 T)) (fun ω => (ω.1.1.1, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))) / log2 (q : ℝ) =
        condH Q (Y (insert 0 T)) (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) / log2 (q : ℝ) +
        condH Q (fun ω => ω.1.1.1) (fun ω => (Y (insert 0 T) ω, ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2))) / log2 (q : ℝ) := by
      rw [← add_div, ← add_div, hsw]
    linarith
  have hrat' : (pRec P T / pRec P (insert 0 T)) *
      condHQ q Q (Y (insert 0 T)) (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) ≤
      condHQ q Q (Y T) (fun ω => ((keep ω.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) := by
    have := (div_le_div_iff₀ hp0T hTpos).mp hrat
    rw [div_mul_eq_mul_div, div_le_iff₀ hp0T]; linarith
  have hmul := mul_le_mul_of_nonneg_left hY0T (div_nonneg (le_of_lt hTpos) (le_of_lt hp0T))
  linarith

private lemma phase2_Y_split {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (n2 a12 a13 a14 b21 b23 b24 c3 c4 : ℕ)
    (enc : ∀ t : Fin n2,
      ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 → (Fin t.1 → Finset (Fin 4)) → Fq)
    {WT : Type*} [Fintype WT]
    (W : ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → WT)
    (S T : Finset (Fin 4)) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
    condHQ (Fintype.card Fq) Q (Y (S ∪ T)) (fun ω => (W ω, ω.2)) =
      condHQ (Fintype.card Fq) Q (Y S) (fun ω => (W ω, ω.2)) +
      condHQ (Fintype.card Fq) Q (Y T) (fun ω => (Y S ω, (W ω, ω.2))) := by
  dsimp only
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
  let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
    fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
  have hY_proj : ∀ {S' T' : Finset (Fin 4)}, S' ⊆ T' →
      ∃ f : (Fin n2 → Option Fq) → (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq),
        ∀ ω, f (Y T' ω) ω.2 = Y S' ω := by
    intro S' T' hST
    refine ⟨fun y e t => if (e t ∩ S').Nonempty then y t else none, fun ω => ?_⟩
    funext t; dsimp only [Y, obsSubset]
    by_cases hS : (ω.2 t ∩ S').Nonempty
    · have hT' : (ω.2 t ∩ T').Nonempty := hS.mono (Finset.inter_subset_inter_left hST)
      simp [hS, hT']
    · simp [hS]
  unfold condHQ; rw [← add_div, ← condH_chain]; congr 1
  obtain ⟨fS, hfS⟩ := hY_proj (Finset.subset_union_left (s₁ := S) (s₂ := T))
  obtain ⟨fT, hfT⟩ := hY_proj (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have h1 : condH Q (fun ω => (Y S ω, Y T ω)) (fun ω => (W ω, ω.2)) ≤
      condH Q (Y (S ∪ T)) (fun ω => (W ω, ω.2)) := by
    have hch := condH_chain Q (Y (S ∪ T)) (fun ω => (Y S ω, Y T ω)) (fun ω => (W ω, ω.2))
    have hch' := condH_chain Q (fun ω => (Y S ω, Y T ω)) (Y (S ∪ T)) (fun ω => (W ω, ω.2))
    have hcomm := condH_map_fst_equiv Q (fun ω => (Y (S ∪ T) ω, (Y S ω, Y T ω)))
      (fun ω => (W ω, ω.2)) (Equiv.prodComm _ _)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hcomm
    have hnn := condH_nonneg Q (Y (S ∪ T)) (fun ω => ((Y S ω, Y T ω), (W ω, ω.2)))
    have hzero : condH Q (fun ω => (Y S ω, Y T ω)) (fun ω => (Y (S ∪ T) ω, (W ω, ω.2))) = 0 := by
      have hnn0 := condH_nonneg Q (fun ω => (Y S ω, Y T ω)) (fun ω => (Y (S ∪ T) ω, (W ω, ω.2)))
      have hle := condH_le_comp_snd Q (fun ω => (Y S ω, Y T ω))
        (fun ω => (Y (S ∪ T) ω, (W ω, ω.2))) (fun p => (fS p.1 p.2.2, fT p.1 p.2.2))
      have hcomp : ((fun p : (Fin n2 → Option Fq) × (WT × (Fin n2 → Finset (Fin 4))) =>
          (fS p.1 p.2.2, fT p.1 p.2.2)) ∘ fun ω => (Y (S ∪ T) ω, (W ω, ω.2))) =
          fun ω => (Y S ω, Y T ω) := by funext ω; simp [hfS ω, hfT ω]
      rw [hcomp] at hle
      have h0 : condH Q (fun ω => (Y S ω, Y T ω)) (fun ω => (Y S ω, Y T ω)) = 0 :=
        condH_self_zero Q (fun ω => (Y S ω, Y T ω))
      linarith
    linarith
  have h2 : condH Q (Y (S ∪ T)) (fun ω => (W ω, ω.2)) ≤
      condH Q (fun ω => (Y S ω, Y T ω)) (fun ω => (W ω, ω.2)) := by
    have hch := condH_chain Q (Y (S ∪ T)) (fun ω => (Y S ω, Y T ω)) (fun ω => (W ω, ω.2))
    have hch' := condH_chain Q (fun ω => (Y S ω, Y T ω)) (Y (S ∪ T)) (fun ω => (W ω, ω.2))
    have hcomm := condH_map_fst_equiv Q (fun ω => (Y (S ∪ T) ω, (Y S ω, Y T ω)))
      (fun ω => (W ω, ω.2)) (Equiv.prodComm _ _)
    dsimp only [Equiv.prodComm_apply, Prod.swap] at hcomm
    have hnn := condH_nonneg Q (fun ω => (Y S ω, Y T ω)) (fun ω => (Y (S ∪ T) ω, (W ω, ω.2)))
    let merge : (Fin n2 → Option Fq) × (Fin n2 → Option Fq) → (Fin n2 → Option Fq) :=
      fun (yS, yT) t => match yS t with | some x => some x | none => yT t
    have hmerge_eq : ∀ ω, merge (Y S ω, Y T ω) = Y (S ∪ T) ω := by
      intro ω; funext t; dsimp only [merge, Y, obsSubset]
      by_cases hS : (ω.2 t ∩ S).Nonempty
      · have hST : (ω.2 t ∩ (S ∪ T)).Nonempty := hS.mono (Finset.inter_subset_inter_left Finset.subset_union_left)
        simp [hS, hST]
      · by_cases hT : (ω.2 t ∩ T).Nonempty
        · have hST : (ω.2 t ∩ (S ∪ T)).Nonempty := hT.mono (Finset.inter_subset_inter_left Finset.subset_union_right)
          simp [hS, hT, hST]
        · have hST : ¬(ω.2 t ∩ (S ∪ T)).Nonempty := by
            rintro ⟨x, hx⟩
            rw [Finset.mem_inter, Finset.mem_union] at hx
            rcases hx.2 with hxS | hxT
            · exact hS ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxS⟩⟩
            · exact hT ⟨x, Finset.mem_inter.mpr ⟨hx.1, hxT⟩⟩
          simp [hS, hT, hST]
    have hzero : condH Q (Y (S ∪ T)) (fun ω => ((Y S ω, Y T ω), (W ω, ω.2))) = 0 := by
      have hnn0 := condH_nonneg Q (Y (S ∪ T)) (fun ω => ((Y S ω, Y T ω), (W ω, ω.2)))
      have hle := condH_le_comp_snd Q (Y (S ∪ T))
        (fun ω => ((Y S ω, Y T ω), (W ω, ω.2))) (fun p => merge p.1)
      have hcomp : ((fun p : ((Fin n2 → Option Fq) × (Fin n2 → Option Fq)) × (WT × (Fin n2 → Finset (Fin 4))) =>
          merge p.1) ∘ fun ω => ((Y S ω, Y T ω), (W ω, ω.2))) = Y (S ∪ T) := by
        funext ω; exact hmerge_eq ω
      rw [hcomp] at hle
      have h0 : condH Q (Y (S ∪ T)) (Y (S ∪ T)) = 0 := condH_self_zero Q (Y (S ∪ T))
      linarith
    linarith
  linarith

set_option maxHeartbeats 600000 in
private lemma phase2_phi1 {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    (n2 a12 a13 a14 b21 b23 b24 c3 c4 : ℕ)
    (enc : ∀ t : Fin n2,
      ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 → (Fin t.1 → Finset (Fin 4)) → Fq)
    (d1 : ℝ) (hd1_nn : 0 ≤ d1)
    (hfano1 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
        fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2))) ≤ d1)
    (hA_ent_13 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => ((ω.1.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ) + (a14 : ℝ))
    (hA_ent_12_14 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => (((ω.1.1.1.1.1, ω.1.1.1.2), (ω.1.1.2, ω.1.2)), ω.2)) = (a13 : ℝ))
    (hA_ent_13_14 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => (((ω.1.1.1.1.2, ω.1.1.1.2), (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ)) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
    (pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
    (pRec P {1} / pRec P {0, 1, 3}) * (a13 : ℝ) +
    (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * (a14 : ℝ) -
    (1 + pRec P {1} / pRec P {1, 3}) * d1 ≤
    condHQ (Fintype.card Fq) Q (Y {1, 2}) (fun ω => ((ω.1.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) +
    condHQ (Fintype.card Fq) Q (Y {1, 3}) (fun ω => ((ω.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) -
    condHQ (Fintype.card Fq) Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
    condHQ (Fintype.card Fq) Q (Y {1}) (fun ω => ((ω.1.1.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) := by
  dsimp only at hfano1 hA_ent_13 hA_ent_12_14 hA_ent_13_14 ⊢
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  let q := Fintype.card Fq
  have hlog : 0 < log2 (q : ℝ) := log2_nat_pos hq
  let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
  let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
    fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
  have hp1 : 0 < pRec P {1} := hp 1
  have hp12 : 0 < pRec P {1, 2} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp13 : 0 < pRec P {1, 3} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp123 : 0 < pRec P {1, 2, 3} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp012 : 0 < pRec P {0, 1, 2} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp013 : 0 < pRec P {0, 1, 3} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hpU : 0 < pRec P Finset.univ := lt_of_lt_of_le hp1 (pRec_mono P (Finset.subset_univ _))
  let A12 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a12 → Fq) := fun ω => ω.1.1.1.1.1
  let A13 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a13 → Fq) := fun ω => ω.1.1.1.1.2
  let A14 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a14 → Fq) := fun ω => ω.1.1.1.2
  have hY_proj : ∀ {S S' : Finset (Fin 4)}, S ⊆ S' →
      ∃ f : (Fin n2 → Option Fq) → (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq),
        ∀ ω, f (Y S' ω) ω.2 = Y S ω := by
    intro S S' hSS'
    refine ⟨fun y e t => if (e t ∩ S).Nonempty then y t else none, fun ω => ?_⟩
    funext t; dsimp only [Y, obsSubset]
    by_cases hS : (ω.2 t ∩ S).Nonempty
    · have hS' : (ω.2 t ∩ S').Nonempty := hS.mono (Finset.inter_subset_inter_left hSS')
      simp [hS, hS']
    · simp [hS]
  let Phi : ℝ :=
    condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
    condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
    condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
    condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2))
  let β := pRec P {1} / pRec P {1, 3}
  have hβ0 : 0 ≤ β := div_nonneg (le_of_lt hp1) (le_of_lt hp13)
  have hβ1 : β ≤ 1 := (div_le_one hp13).mpr (pRec_mono P (by decide))
  let PhiII := condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
               condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
               condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2))
  let PhiI := PhiII + condHQ q Q (Y {1, 3}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2))
  have hrat_β := (phase2_ratio hq P n2 enc
    (fun m => (m.1.1.1.1, (m.1.2, m.2))) (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 3}) hp1).1
  have hβ_ineq : β * condHQ q Q (Y {1, 3}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) ≤
      condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
    have := (div_le_div_iff₀ hp13 hp1).mp hrat_β
    dsimp only [β]; rw [div_mul_eq_mul_div, div_le_iff₀ hp13]; linarith
  have hPhi_split : (1 - β) * PhiII + β * PhiI ≤ Phi := by
    dsimp only [Phi, PhiI, PhiII]; linarith
  -- Independence of `(A12, A14)` given `(M234, E)` and `(A13, A14)` given `(M234, E)`:
  have hind_12_14 : condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
      condH Q A12 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
      condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) := by
    -- Both sides equal `(a12 + a14) * log2 q`!
    have h12 : condH Q A12 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a12 : ℝ) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => (A12 ω, ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a12)
      let e : Msg ≃ (Fin a12 → Fq) × (((Fin a13 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => (m.1.1.1.1, ((m.1.1.1.2, m.1.1.2), (m.1.2, m.2)))
          invFun := fun p => ((((p.1, p.2.1.1), p.2.1.2), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_vec_div hq a12] at hs
      have hs' : condH Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q A12 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge
      linarith
    have h14 : condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a14 : ℝ) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => (A14 ω, ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a14)
      let e : Msg ≃ (Fin a14 → Fq) × (((Fin a12 → Fq) × (Fin a13 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => (m.1.1.2, ((m.1.1.1.1, m.1.1.1.2), (m.1.2, m.2)))
          invFun := fun p => ((((p.2.1.1, p.2.1.2), p.1), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_vec_div hq a14] at hs
      have hs' : condH Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a14 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge
      linarith
    have h1214 : condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
        ((a12 : ℝ) + (a14 : ℝ)) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => ((A12 ω, A14 ω), ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_prod_vec_div (Fq := Fq) hq a12 a14)
      let e : Msg ≃ ((Fin a12 → Fq) × (Fin a14 → Fq)) × ((Fin a13 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => ((m.1.1.1.1, m.1.1.2), (m.1.1.1.2, (m.1.2, m.2)))
          invFun := fun p => ((((p.1.1, p.2.1), p.1.2), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_prod_vec_div hq a12 a14] at hs
      have hs' : condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) = ((a12 : ℝ) + (a14 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge
      linarith
    linarith
  have hind_13_14 : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
      condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
      condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) := by
    have h13 : condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a13 : ℝ) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => (A13 ω, ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a13)
      let e : Msg ≃ (Fin a13 → Fq) × (((Fin a12 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => (m.1.1.1.2, ((m.1.1.1.1, m.1.1.2), (m.1.2, m.2)))
          invFun := fun p => ((((p.2.1.1, p.1), p.2.1.2), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_vec_div hq a13] at hs
      have hs' : condH Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a13 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge
      linarith
    have h14 : condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a14 : ℝ) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => (A14 ω, ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a14)
      let e : Msg ≃ (Fin a14 → Fq) × (((Fin a12 → Fq) × (Fin a13 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => (m.1.1.2, ((m.1.1.1.1, m.1.1.1.2), (m.1.2, m.2)))
          invFun := fun p => ((((p.2.1.1, p.2.1.2), p.1), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_vec_div hq a14] at hs
      have hs' : condH Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a14 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge
      linarith
    have h1314 : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
        ((a13 : ℝ) + (a14 : ℝ)) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => ((A13 ω, A14 ω), ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_prod_vec_div (Fq := Fq) hq a13 a14)
      let e : Msg ≃ ((Fin a13 → Fq) × (Fin a14 → Fq)) × ((Fin a12 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => ((m.1.1.1.2, m.1.1.2), (m.1.1.1.1, (m.1.2, m.2)))
          invFun := fun p => ((((p.2.1, p.1.1), p.1.2), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_prod_vec_div hq a13 a14] at hs
      have hs' : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) = ((a13 : ℝ) + (a14 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge
      linarith
    linarith
  -- Bound `PhiI`:
  have hPhiI : (pRec P {1, 2, 3} / pRec P Finset.univ) * ((a12 : ℝ) + (a14 : ℝ) - d1) +
      (pRec P {1, 3} / pRec P {0, 1, 3}) * ((a13 : ℝ) - d1) ≤ PhiI := by
    have hsub := condH_submod_of_indep Q (Y {1, 3}) A12 A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) hind_12_14
    have hsubq : condHQ q Q (Y {1, 3}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
        condHQ q Q (Y {1, 3}) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) ≤
        condHQ q Q (Y {1, 3}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
        condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have he1 : condH Q (Y {1, 3}) (fun ω => (A12 ω, ((ω.1.1.2, ω.1.2), ω.2))) =
          condH Q (Y {1, 3}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) :=
        (condH_map_snd_equiv Q _ _ (Equiv.prodAssoc _ _ _).symm).symm
      have he2 : condH Q (Y {1, 3}) (fun ω => (A14 ω, ((ω.1.1.2, ω.1.2), ω.2))) =
          condH Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) :=
        (condH_map_snd_equiv Q _ _ (Equiv.prodAssoc _ _ _).symm).symm
      have he3 : condH Q (Y {1, 3}) (fun ω => ((A12 ω, A14 ω), ((ω.1.1.2, ω.1.2), ω.2))) =
          condH Q (Y {1, 3}) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) :=
        (condH_map_snd_equiv Q _ _ (Equiv.prodAssoc _ _ _).symm).symm
      linarith
    -- `H(Y_{13}) - H(Y_1) = H(Y_3 | Y_1) ≥ H(Y_3 | Y_{12}, A13)` (all conditioned on `M234, E`).
    have hsp1 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (ω.1.1.2, ω.1.2)) {1} {3}
    have hsp2 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (A13 ω, (ω.1.1.2, ω.1.2))) {1, 2} {3}
    have hu1 : ({1} : Finset (Fin 4)) ∪ {3} = {1, 3} := rfl
    have hu2 : ({1, 2} : Finset (Fin 4)) ∪ {3} = {1, 2, 3} := by decide
    rw [hu1] at hsp1; rw [hu2] at hsp2
    obtain ⟨f12, hf12⟩ := hY_proj (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2})
    have hY3_drop : condHQ q Q (Y {3}) (fun ω => (Y {1, 2} ω, ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (Y {3}) (fun ω => (Y {1} ω, ((ω.1.1.2, ω.1.2), ω.2))) := by
      unfold condHQ; refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have h := condH_le_comp_snd Q (Y {3})
        (fun ω => (Y {1, 2} ω, ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)))
        (fun p => (f12 p.1 p.2.2, (p.2.1.2, p.2.2)))
      have hcomp : ((fun p : (Fin n2 → Option Fq) ×
          (((Fin a13 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) × (Fin n2 → Finset (Fin 4))) =>
            (f12 p.1 p.2.2, (p.2.1.2, p.2.2))) ∘
          fun ω => (Y {1, 2} ω, ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))) =
          fun ω => (Y {1} ω, ((ω.1.1.2, ω.1.2), ω.2)) := by funext ω; simp [hf12 ω]
      rwa [hcomp] at h
    have hdec1 := phase2_Y_dec1 hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hfano1 {1, 2, 3} hp123 (fun a => a.1.2) ((a12 : ℝ) + (a14 : ℝ)) hA_ent_13
    have hdec2 := phase2_Y_dec1 hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hfano1 {1, 3} hp13 (fun a => (a.1.1, a.2)) (a13 : ℝ) hA_ent_12_14
    have hins1 : insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    have hins2 : insert (0 : Fin 4) ({1, 3} : Finset (Fin 4)) = {0, 1, 3} := by decide
    rw [hins1] at hdec1; rw [hins2] at hdec2
    dsimp only [PhiI, PhiII]; linarith
  -- Bound `PhiII`:
  have hPhiII : (pRec P {1, 2, 3} / pRec P Finset.univ) * ((a12 : ℝ) - d1) ≤ PhiII := by
    have hsub := condH_submod_of_indep Q (Y {1}) A13 A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) hind_13_14
    have hsubq : condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
        condHQ q Q (Y {1}) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) ≤
        condHQ q Q (Y {1}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
        condHQ q Q (Y {1}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have he1 := condH_map_snd_equiv Q (Y {1}) (fun ω => (A13 ω, ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      have he2 := condH_map_snd_equiv Q (Y {1}) (fun ω => (A14 ω, ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      have he3 := condH_map_snd_equiv Q (Y {1}) (fun ω => ((A13 ω, A14 ω), ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      simp only [Equiv.prodAssoc_symm_apply] at he1 he2 he3
      linarith
    have hsp12 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (A13 ω, (ω.1.1.2, ω.1.2))) {1} {2}
    have hsp13 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (A14 ω, (ω.1.1.2, ω.1.2))) {1} {3}
    have hsp123_a := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => ((A13 ω, A14 ω), (ω.1.1.2, ω.1.2))) {1} {2}
    have hsp123_b := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => ((A13 ω, A14 ω), (ω.1.1.2, ω.1.2))) {1, 2} {3}
    have hu12 : ({1} : Finset (Fin 4)) ∪ {2} = {1, 2} := rfl
    have hu13 : ({1} : Finset (Fin 4)) ∪ {3} = {1, 3} := rfl
    have hu123 : ({1, 2} : Finset (Fin 4)) ∪ {3} = {1, 2, 3} := by decide
    rw [hu12] at hsp12 hsp123_a; rw [hu13] at hsp13; rw [hu123] at hsp123_b
    have hdrop2 : condHQ q Q (Y {2}) (fun ω => (Y {1} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (Y {2}) (fun ω => (Y {1} ω, ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))) := by
      unfold condHQ; refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      exact condH_le_comp_snd Q (Y {2}) (fun ω => (Y {1} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) (fun p => (p.1, ((p.2.1.1.1, p.2.1.2), p.2.2)))
    obtain ⟨f12, hf12⟩ := hY_proj (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2})
    have hdrop3 : condHQ q Q (Y {3}) (fun ω => (Y {1, 2} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (Y {3}) (fun ω => (Y {1} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))) := by
      unfold condHQ; refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have h := condH_le_comp_snd Q (Y {3})
        (fun ω => (Y {1, 2} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)))
        (fun p => (f12 p.1 p.2.2, ((p.2.1.1.2, p.2.1.2), p.2.2)))
      have hcomp : ((fun p : (Fin n2 → Option Fq) ×
          ((((Fin a13 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) × (Fin n2 → Finset (Fin 4))) =>
            (f12 p.1 p.2.2, ((p.2.1.1.2, p.2.1.2), p.2.2))) ∘
          fun ω => (Y {1, 2} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) =
          fun ω => (Y {1} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by funext ω; simp [hf12 ω]
      rwa [hcomp] at h
    have hdec := phase2_Y_dec1 hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hfano1 {1, 2, 3} hp123 (fun a => (a.1.2, a.2)) (a12 : ℝ) hA_ent_13_14
    have hins1 : insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    rw [hins1] at hdec
    dsimp only [PhiII]; linarith
  -- Combine `(1 - β) * hPhiII + β * hPhiI`:
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hPhiII (sub_nonneg.mpr hβ1))
    (mul_le_mul_of_nonneg_left hPhiI hβ0)
  have hcoef_d1 : (1 - β) * (pRec P {1, 2, 3} / pRec P Finset.univ) +
      β * (pRec P {1, 2, 3} / pRec P Finset.univ + pRec P {1, 3} / pRec P {0, 1, 3}) ≤
      1 + β := by
    have h1 : pRec P {1, 2, 3} / pRec P Finset.univ ≤ 1 := (div_le_one hpU).mpr (pRec_mono P (Finset.subset_univ _))
    have h2 : pRec P {1, 3} / pRec P {0, 1, 3} ≤ 1 := (div_le_one hp013).mpr (pRec_mono P (by decide))
    nlinarith only [h1, h2, hβ0, hβ1]
  -- hd1_nn given as hypothesis
  have h1d := mul_le_mul_of_nonneg_right hcoef_d1 hd1_nn
  have hcoeff_a13 : β * (pRec P {1, 3} / pRec P {0, 1, 3}) = pRec P {1} / pRec P {0, 1, 3} := by
    dsimp only [β]; field_simp [ne_of_gt hp13, ne_of_gt hp013]
  have hcoeff_a14 : β * (pRec P {1, 2, 3} / pRec P Finset.univ) =
      pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ) := by
    dsimp only [β]; ring
  change _ ≤ Phi
  have hlin : (1 - β) * (pRec P {1, 2, 3} / pRec P Finset.univ * (↑a12 - d1)) +
      β * (pRec P {1, 2, 3} / pRec P Finset.univ * (↑a12 + ↑a14 - d1) + pRec P {1, 3} / pRec P {0, 1, 3} * (↑a13 - d1)) =
      (pRec P {1, 2, 3} / pRec P Finset.univ) * ↑a12 +
      (β * (pRec P {1, 3} / pRec P {0, 1, 3})) * ↑a13 +
      (β * (pRec P {1, 2, 3} / pRec P Finset.univ)) * ↑a14 -
      ((1 - β) * (pRec P {1, 2, 3} / pRec P Finset.univ) +
        β * (pRec P {1, 2, 3} / pRec P Finset.univ + pRec P {1, 3} / pRec P {0, 1, 3})) * d1 := by ring
  rw [hcoeff_a13, hcoeff_a14] at hlin
  dsimp only [β] at h1d
  linarith only [hcomb, hPhi_split, h1d, hlin]

set_option maxHeartbeats 600000 in
private lemma phase2_phi2 {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    (n2 a12 a13 a14 b21 b23 b24 c3 c4 : ℕ)
    (enc : ∀ t : Fin n2,
      ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 → (Fin t.1 → Finset (Fin 4)) → Fq)
    (d1 : ℝ) (hd1_nn : 0 ≤ d1)
    (hfano1 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
        fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2))) ≤ d1)
    (hA_ent_13_14 :
      letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
      let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
        (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
      condHQ (Fintype.card Fq) Q (fun ω => ω.1.1.1) (fun ω => (((ω.1.1.1.1.2, ω.1.1.1.2), (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ)) :
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    let Q : ProbDist (ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
    (pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
    (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * (a13 : ℝ) +
    (pRec P {1} / pRec P {0, 1, 2}) * (a14 : ℝ) -
    (1 + pRec P {1} / pRec P {1, 2}) * d1 ≤
    condHQ (Fintype.card Fq) Q (Y {1, 2}) (fun ω => ((ω.1.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) +
    condHQ (Fintype.card Fq) Q (Y {1, 3}) (fun ω => ((ω.1.1.1.2, (ω.1.1.2, ω.1.2)), ω.2)) -
    condHQ (Fintype.card Fq) Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
    condHQ (Fintype.card Fq) Q (Y {1}) (fun ω => ((ω.1.1.1.1.1, (ω.1.1.2, ω.1.2)), ω.2)) := by
  dsimp only at hfano1 hA_ent_13_14 ⊢
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  let q := Fintype.card Fq
  have hlog : 0 < log2 (q : ℝ) := log2_nat_pos hq
  let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
  let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
    fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
  have hp1 : 0 < pRec P {1} := hp 1
  have hp12 : 0 < pRec P {1, 2} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp13 : 0 < pRec P {1, 3} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp123 : 0 < pRec P {1, 2, 3} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp012 : 0 < pRec P {0, 1, 2} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hp013 : 0 < pRec P {0, 1, 3} := lt_of_lt_of_le hp1 (pRec_mono P (by decide))
  have hpU : 0 < pRec P Finset.univ := lt_of_lt_of_le hp1 (pRec_mono P (Finset.subset_univ _))
  let A12 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a12 → Fq) := fun ω => ω.1.1.1.1.1
  let A13 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a13 → Fq) := fun ω => ω.1.1.1.1.2
  let A14 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a14 → Fq) := fun ω => ω.1.1.1.2
  have hY_proj : ∀ {S S' : Finset (Fin 4)}, S ⊆ S' →
      ∃ f : (Fin n2 → Option Fq) → (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq),
        ∀ ω, f (Y S' ω) ω.2 = Y S ω := by
    intro S S' hSS'
    refine ⟨fun y e t => if (e t ∩ S).Nonempty then y t else none, fun ω => ?_⟩
    funext t; dsimp only [Y, obsSubset]
    by_cases hS : (ω.2 t ∩ S).Nonempty
    · have hS' : (ω.2 t ∩ S').Nonempty := hS.mono (Finset.inter_subset_inter_left hSS')
      simp [hS, hS']
    · simp [hS]
  let Phi : ℝ :=
    condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
    condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
    condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
    condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2))
  let β := pRec P {1} / pRec P {1, 2}
  have hβ0 : 0 ≤ β := div_nonneg (le_of_lt hp1) (le_of_lt hp12)
  have hβ1 : β ≤ 1 := (div_le_one hp12).mpr (pRec_mono P (by decide))
  let PhiII := condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
               condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
               condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2))
  let PhiI := PhiII + condHQ q Q (Y {1, 2}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2))
  have hrat_β := (phase2_ratio hq P n2 enc
    (fun m => (m.1.1.1.1, (m.1.2, m.2))) (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2}) hp1).1
  have hβ_ineq : β * condHQ q Q (Y {1, 2}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) ≤
      condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
    have := (div_le_div_iff₀ hp12 hp1).mp hrat_β
    dsimp only [β]; rw [div_mul_eq_mul_div, div_le_iff₀ hp12]; linarith
  have hPhi_split : (1 - β) * PhiII + β * PhiI ≤ Phi := by
    dsimp only [Phi, PhiI, PhiII]; linarith
  -- Symmetric uniform entropies: `H(A | A14, M234, E) = a12 + a13`, `H(A | A12, A13, M234, E) = a14`.
  have hA_ent_14 : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ) + (a13 : ℝ) := by
    let e : Msg ≃ ((Fin a12 → Fq) × (Fin a13 → Fq)) ×
        ((Fin a14 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
      { toFun := fun m => ((m.1.1.1.1, m.1.1.1.2), (m.1.1.2, (m.1.2, m.2)))
        invFun := fun p => ((((p.1.1, p.1.2), p.2.1), p.2.2.1), p.2.2.2)
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    have h1 := condHQ_split_uniform hq (iidDist P n2) e
    rw [log2_card_prod_vec_div hq a12 a13] at h1
    have h2 : condHQ q Q (fun ω => ω.1.1.1) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) =
        condHQ q Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; congr 1
      have hch1 := condH_chain Q A14 (fun ω => (A12 ω, A13 ω)) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))
      have hdet : condH Q A14 (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) = 0 := by
        have hnn := condH_nonneg Q A14 (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))
        have hle := condH_le_comp_snd Q A14 (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => p.1.1)
        have h0 : condH Q A14 A14 = 0 := condH_self_zero Q A14
        dsimp only [Function.comp_def] at hle
        rw [h0] at hle; linarith
      have hdup : condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => (A14 ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))) =
          condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) :=
        le_antisymm (condH_le_comp_snd Q _ _ Prod.snd)
          (condH_le_comp_snd Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.1, p)))
      have heq_fst : condH Q (fun ω => ω.1.1.1) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) =
          condH Q (fun ω => (A14 ω, (A12 ω, A13 ω))) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) :=
        (condH_map_fst_equiv Q (fun ω => ω.1.1.1) _ (Equiv.prodComm _ _)).symm
      rw [heq_fst, hch1, hdet, zero_add, hdup]
    rw [h2]; exact h1
  have hA_ent_12_13 : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a14 : ℝ) := by
    let e : Msg ≃ (Fin a14 → Fq) ×
        (((Fin a12 → Fq) × (Fin a13 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
      { toFun := fun m => (m.1.1.2, ((m.1.1.1.1, m.1.1.1.2), (m.1.2, m.2)))
        invFun := fun p => ((((p.2.1.1, p.2.1.2), p.1), p.2.2.1), p.2.2.2)
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
    have h1 := condHQ_split_uniform hq (iidDist P n2) e
    rw [log2_card_vec_div hq a14] at h1
    have h2 : condHQ q Q (fun ω => ω.1.1.1) (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) =
        condHQ q Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; congr 1
      have hch1 := condH_chain Q (fun ω => (A12 ω, A13 ω)) A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2))
      have hdet : condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) = 0 := by
        have hnn := condH_nonneg Q (fun ω => (A12 ω, A13 ω)) (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2))
        have hle := condH_le_comp_snd Q (fun ω => (A12 ω, A13 ω)) (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => p.1.1)
        have h0 : condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => (A12 ω, A13 ω)) = 0 :=
          condH_self_zero Q (fun ω => (A12 ω, A13 ω))
        dsimp only [Function.comp_def] at hle
        rw [h0] at hle; linarith
      have hdup : condH Q A14 (fun ω => ((A12 ω, A13 ω), (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2))) =
          condH Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) :=
        le_antisymm (condH_le_comp_snd Q _ _ Prod.snd)
          (condH_le_comp_snd Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.1, p)))
      rw [hch1, hdet, zero_add, hdup]
    rw [h2]; exact h1
  have hind_12_13 : condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
      condH Q A12 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
      condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) := by
    have h12 : condH Q A12 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a12 : ℝ) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => (A12 ω, ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a12)
      let e : Msg ≃ (Fin a12 → Fq) × (((Fin a13 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => (m.1.1.1.1, ((m.1.1.1.2, m.1.1.2), (m.1.2, m.2)))
          invFun := fun p => ((((p.1, p.2.1.1), p.2.1.2), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_vec_div hq a12] at hs
      have hs' : condH Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q A12 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge; linarith
    have h13 : condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a13 : ℝ) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => (A13 ω, ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a13)
      let e : Msg ≃ (Fin a13 → Fq) × (((Fin a12 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => (m.1.1.1.2, ((m.1.1.1.1, m.1.1.2), (m.1.2, m.2)))
          invFun := fun p => ((((p.2.1.1, p.1), p.2.1.2), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_vec_div hq a13] at hs
      have hs' : condH Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a13 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge; linarith
    have h1213 : condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
        ((a12 : ℝ) + (a13 : ℝ)) * log2 (q : ℝ) := by
      have hle := condH_le_comp_snd Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
      dsimp only [Function.comp_def] at hle
      have hge := condEntropy_le_log2_card (Q.map fun ω => ((A12 ω, A13 ω), ((ω.1.1.2, ω.1.2), ω.2)))
      have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_prod_vec_div (Fq := Fq) hq a12 a13)
      let e : Msg ≃ ((Fin a12 → Fq) × (Fin a13 → Fq)) × ((Fin a14 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
        { toFun := fun m => ((m.1.1.1.1, m.1.1.1.2), (m.1.1.2, (m.1.2, m.2)))
          invFun := fun p => ((((p.1.1, p.1.2), p.2.1), p.2.2.1), p.2.2.2)
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
      have hs := condHQ_split_uniform hq (iidDist P n2) e
      rw [log2_card_prod_vec_div hq a12 a13] at hs
      have hs' : condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) = ((a12 : ℝ) + (a13 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp hs
      change condH Q (fun ω => (A12 ω, A13 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge; linarith
    linarith
  have hPhiI : (pRec P {1, 2, 3} / pRec P Finset.univ) * ((a12 : ℝ) + (a13 : ℝ) - d1) +
      (pRec P {1, 2} / pRec P {0, 1, 2}) * ((a14 : ℝ) - d1) ≤ PhiI := by
    have hsub := condH_submod_of_indep Q (Y {1, 2}) A12 A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) hind_12_13
    have hsubq : condHQ q Q (Y {1, 2}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
        condHQ q Q (Y {1, 2}) (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) ≤
        condHQ q Q (Y {1, 2}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
        condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have he1 := condH_map_snd_equiv Q (Y {1, 2}) (fun ω => (A12 ω, ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      have he2 := condH_map_snd_equiv Q (Y {1, 2}) (fun ω => (A13 ω, ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      have he3 := condH_map_snd_equiv Q (Y {1, 2}) (fun ω => ((A12 ω, A13 ω), ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      simp only [Equiv.prodAssoc_symm_apply] at he1 he2 he3
      linarith
    have hsp1 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (ω.1.1.2, ω.1.2)) {1} {2}
    have hsp2 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (A14 ω, (ω.1.1.2, ω.1.2))) {1, 3} {2}
    have hu1 : ({1} : Finset (Fin 4)) ∪ {2} = {1, 2} := rfl
    have hu2 : ({1, 3} : Finset (Fin 4)) ∪ {2} = {1, 2, 3} := by decide
    rw [hu1] at hsp1; rw [hu2] at hsp2
    obtain ⟨f13, hf13⟩ := hY_proj (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 3})
    have hY2_drop : condHQ q Q (Y {2}) (fun ω => (Y {1, 3} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (Y {2}) (fun ω => (Y {1} ω, ((ω.1.1.2, ω.1.2), ω.2))) := by
      unfold condHQ; refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have h := condH_le_comp_snd Q (Y {2})
        (fun ω => (Y {1, 3} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)))
        (fun p => (f13 p.1 p.2.2, (p.2.1.2, p.2.2)))
      have hcomp : ((fun p : (Fin n2 → Option Fq) ×
          (((Fin a14 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) × (Fin n2 → Finset (Fin 4))) =>
            (f13 p.1 p.2.2, (p.2.1.2, p.2.2))) ∘
          fun ω => (Y {1, 3} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))) =
          fun ω => (Y {1} ω, ((ω.1.1.2, ω.1.2), ω.2)) := by funext ω; simp [hf13 ω]
      rwa [hcomp] at h
    have hdec1 := phase2_Y_dec1 hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hfano1 {1, 2, 3} hp123 (fun a => a.2) ((a12 : ℝ) + (a13 : ℝ)) hA_ent_14
    have hdec2 := phase2_Y_dec1 hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hfano1 {1, 2} hp12 (fun a => (a.1.1, a.1.2)) (a14 : ℝ) hA_ent_12_13
    have hins1 : insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    have hins2 : insert (0 : Fin 4) ({1, 2} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [hins1] at hdec1; rw [hins2] at hdec2
    dsimp only [PhiI, PhiII]; linarith
  have hPhiII : (pRec P {1, 2, 3} / pRec P Finset.univ) * ((a12 : ℝ) - d1) ≤ PhiII := by
    -- Exact same `PhiII` bound as above!
    have hind_13_14 : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
        condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
        condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) := by
      have h13 : condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a13 : ℝ) * log2 (q : ℝ) := by
        have hle := condH_le_comp_snd Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
        dsimp only [Function.comp_def] at hle
        have hge := condEntropy_le_log2_card (Q.map fun ω => (A13 ω, ((ω.1.1.2, ω.1.2), ω.2)))
        have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a13)
        let e : Msg ≃ (Fin a13 → Fq) × (((Fin a12 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
          { toFun := fun m => (m.1.1.1.2, ((m.1.1.1.1, m.1.1.2), (m.1.2, m.2)))
            invFun := fun p => ((((p.2.1.1, p.1), p.2.1.2), p.2.2.1), p.2.2.2)
            left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
        have hs := condHQ_split_uniform hq (iidDist P n2) e
        rw [log2_card_vec_div hq a13] at hs
        have hs' : condH Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a13 : ℝ) * log2 (q : ℝ) :=
          (div_eq_iff (ne_of_gt hlog)).mp hs
        change condH Q A13 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge; linarith
      have h14 : condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) = (a14 : ℝ) * log2 (q : ℝ) := by
        have hle := condH_le_comp_snd Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
        dsimp only [Function.comp_def] at hle
        have hge := condEntropy_le_log2_card (Q.map fun ω => (A14 ω, ((ω.1.1.2, ω.1.2), ω.2)))
        have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_vec_div (Fq := Fq) hq a14)
        let e : Msg ≃ (Fin a14 → Fq) × (((Fin a12 → Fq) × (Fin a13 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
          { toFun := fun m => (m.1.1.2, ((m.1.1.1.1, m.1.1.1.2), (m.1.2, m.2)))
            invFun := fun p => ((((p.2.1.1, p.2.1.2), p.1), p.2.2.1), p.2.2.2)
            left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
        have hs := condHQ_split_uniform hq (iidDist P n2) e
        rw [log2_card_vec_div hq a14] at hs
        have hs' : condH Q A14 (fun ω => (((A12 ω, A13 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a14 : ℝ) * log2 (q : ℝ) :=
          (div_eq_iff (ne_of_gt hlog)).mp hs
        change condH Q A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge; linarith
      have h1314 : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) =
          ((a13 : ℝ) + (a14 : ℝ)) * log2 (q : ℝ) := by
        have hle := condH_le_comp_snd Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.2, p.2))
        dsimp only [Function.comp_def] at hle
        have hge := condEntropy_le_log2_card (Q.map fun ω => ((A13 ω, A14 ω), ((ω.1.1.2, ω.1.2), ω.2)))
        have hcard := (div_eq_iff (ne_of_gt hlog)).mp (log2_card_prod_vec_div (Fq := Fq) hq a13 a14)
        let e : Msg ≃ ((Fin a13 → Fq) × (Fin a14 → Fq)) × ((Fin a12 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
          { toFun := fun m => ((m.1.1.1.2, m.1.1.2), (m.1.1.1.1, (m.1.2, m.2)))
            invFun := fun p => ((((p.2.1, p.1.1), p.1.2), p.2.2.1), p.2.2.2)
            left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
        have hs := condHQ_split_uniform hq (iidDist P n2) e
        rw [log2_card_prod_vec_div hq a13 a14] at hs
        have hs' : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2)) = ((a13 : ℝ) + (a14 : ℝ)) * log2 (q : ℝ) :=
          (div_eq_iff (ne_of_gt hlog)).mp hs
        change condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) ≤ _ at hge; linarith
      linarith
    have hsub := condH_submod_of_indep Q (Y {1}) A13 A14 (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) hind_13_14
    have hsubq : condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
        condHQ q Q (Y {1}) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) ≤
        condHQ q Q (Y {1}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
        condHQ q Q (Y {1}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have he1 := condH_map_snd_equiv Q (Y {1}) (fun ω => (A13 ω, ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      have he2 := condH_map_snd_equiv Q (Y {1}) (fun ω => (A14 ω, ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      have he3 := condH_map_snd_equiv Q (Y {1}) (fun ω => ((A13 ω, A14 ω), ((ω.1.1.2, ω.1.2), ω.2))) (Equiv.prodAssoc _ _ _).symm
      simp only [Equiv.prodAssoc_symm_apply] at he1 he2 he3
      linarith
    have hsp12 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (A13 ω, (ω.1.1.2, ω.1.2))) {1} {2}
    have hsp13 := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => (A14 ω, (ω.1.1.2, ω.1.2))) {1} {3}
    have hsp123_a := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => ((A13 ω, A14 ω), (ω.1.1.2, ω.1.2))) {1} {2}
    have hsp123_b := phase2_Y_split hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc (fun ω => ((A13 ω, A14 ω), (ω.1.1.2, ω.1.2))) {1, 2} {3}
    have hu12 : ({1} : Finset (Fin 4)) ∪ {2} = {1, 2} := rfl
    have hu13 : ({1} : Finset (Fin 4)) ∪ {3} = {1, 3} := rfl
    have hu123 : ({1, 2} : Finset (Fin 4)) ∪ {3} = {1, 2, 3} := by decide
    rw [hu12] at hsp12 hsp123_a; rw [hu13] at hsp13; rw [hu123] at hsp123_b
    have hdrop2 : condHQ q Q (Y {2}) (fun ω => (Y {1} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (Y {2}) (fun ω => (Y {1} ω, ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))) := by
      unfold condHQ; refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      exact condH_le_comp_snd Q (Y {2}) (fun ω => (Y {1} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) (fun p => (p.1, ((p.2.1.1.1, p.2.1.2), p.2.2)))
    obtain ⟨f12, hf12⟩ := hY_proj (by decide : ({1} : Finset (Fin 4)) ⊆ {1, 2})
    have hdrop3 : condHQ q Q (Y {3}) (fun ω => (Y {1, 2} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) ≤
        condHQ q Q (Y {3}) (fun ω => (Y {1} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2))) := by
      unfold condHQ; refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog)
      have h := condH_le_comp_snd Q (Y {3})
        (fun ω => (Y {1, 2} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)))
        (fun p => (f12 p.1 p.2.2, ((p.2.1.1.2, p.2.1.2), p.2.2)))
      have hcomp : ((fun p : (Fin n2 → Option Fq) ×
          ((((Fin a13 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) × (Fin n2 → Finset (Fin 4))) =>
            (f12 p.1 p.2.2, ((p.2.1.1.2, p.2.1.2), p.2.2))) ∘
          fun ω => (Y {1, 2} ω, (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) =
          fun ω => (Y {1} ω, ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by funext ω; simp [hf12 ω]
      rwa [hcomp] at h
    have hdec := phase2_Y_dec1 hq P n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hfano1 {1, 2, 3} hp123 (fun a => (a.1.2, a.2)) (a12 : ℝ) hA_ent_13_14
    have hins1 : insert (0 : Fin 4) ({1, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
    rw [hins1] at hdec
    dsimp only [PhiII]; linarith
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hPhiII (sub_nonneg.mpr hβ1))
    (mul_le_mul_of_nonneg_left hPhiI hβ0)
  have hcoef_d1 : (1 - β) * (pRec P {1, 2, 3} / pRec P Finset.univ) +
      β * (pRec P {1, 2, 3} / pRec P Finset.univ + pRec P {1, 2} / pRec P {0, 1, 2}) ≤
      1 + β := by
    have h1 : pRec P {1, 2, 3} / pRec P Finset.univ ≤ 1 := (div_le_one hpU).mpr (pRec_mono P (Finset.subset_univ _))
    have h2 : pRec P {1, 2} / pRec P {0, 1, 2} ≤ 1 := (div_le_one hp012).mpr (pRec_mono P (by decide))
    nlinarith only [h1, h2, hβ0, hβ1]
  -- hd1_nn given as hypothesis
  have h1d := mul_le_mul_of_nonneg_right hcoef_d1 hd1_nn
  have hcoeff_a14 : β * (pRec P {1, 2} / pRec P {0, 1, 2}) = pRec P {1} / pRec P {0, 1, 2} := by
    dsimp only [β]; field_simp [ne_of_gt hp12, ne_of_gt hp012]
  have hcoeff_a13 : β * (pRec P {1, 2, 3} / pRec P Finset.univ) =
      pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ) := by
    dsimp only [β]; ring
  change _ ≤ Phi
  have hlin : (1 - β) * (pRec P {1, 2, 3} / pRec P Finset.univ * (↑a12 - d1)) +
      β * (pRec P {1, 2, 3} / pRec P Finset.univ * (↑a12 + ↑a13 - d1) + pRec P {1, 2} / pRec P {0, 1, 2} * (↑a14 - d1)) =
      (pRec P {1, 2, 3} / pRec P Finset.univ) * ↑a12 +
      (β * (pRec P {1, 2, 3} / pRec P Finset.univ)) * ↑a13 +
      (β * (pRec P {1, 2} / pRec P {0, 1, 2})) * ↑a14 -
      ((1 - β) * (pRec P {1, 2, 3} / pRec P Finset.univ) +
        β * (pRec P {1, 2, 3} / pRec P Finset.univ + pRec P {1, 2} / pRec P {0, 1, 2})) * d1 := by ring
  rw [hcoeff_a14, hcoeff_a13] at hlin
  dsimp only [β] at h1d
  linarith only [hcomb, hPhi_split, h1d, hlin]

set_option maxHeartbeats 400000 in
/-- **Nonasymptotic Phase-2 Converse (Appendix C, eqs. (11)–(12) and `Φ_1, Φ_2` bounds)**:
For any fixed residual block sizes `a12, a13, a14, b21, b23, b24, c3, c4`, any length-`n2`
causal feedback code over `Fq` (`2 ≤ |Fq|`), and any genie-aided decoders with error
probabilities `e1, e2, e3, e4`, the exact finite-blocklength inequality of Appendix C holds. -/
theorem phase2_converse_ineq {Fq : Type*} [Fintype Fq] (hq : 2 ≤ Fintype.card Fq)
    (P : ReceptionLaw 4) (hp : ∀ k : Fin 4, 0 < pRec P {k})
    (n2 a12 a13 a14 b21 b23 b24 c3 c4 : ℕ)
    (enc : ∀ t : Fin n2,
      ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4 → (Fin t.1 → Finset (Fin 4)) → Fq)
    (dec1 : (Fin n2 → Option Fq) →
      ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq))) ×
      (Fin n2 → Finset (Fin 4)) →
      (((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)))
    (dec2 : (Fin n2 → Option Fq) →
      ((Fin a12 → Fq) × ((Fin c3 → Fq) × (Fin c4 → Fq))) × (Fin n2 → Finset (Fin 4)) →
      (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)))
    (dec3 : (Fin n2 → Option Fq) →
      (((Fin a13 → Fq) × (Fin b23 → Fq)) × (Fin c4 → Fq)) × (Fin n2 → Finset (Fin 4)) →
      (Fin c3 → Fq))
    (dec4 : (Fin n2 → Option Fq) →
      (((Fin a14 → Fq) × (Fin b24 → Fq)) × (Fin c3 → Fq)) × (Fin n2 → Finset (Fin 4)) →
      (Fin c4 → Fq)) :
    let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
    letI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
    let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
      (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
    let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
      fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
    let e1 := estErrorProb (Q.map fun ω => (ω.1.1.1, (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2))))
      (fun p => dec1 p.1 p.2)
    let e2 := estErrorProb (Q.map fun ω => (ω.1.1.2, (Y {1} ω, ((ω.1.1.1.1.1, ω.1.2), ω.2))))
      (fun p => dec2 p.1 p.2)
    let e3 := estErrorProb (Q.map fun ω => (ω.1.2.1, (Y {2} ω, (((ω.1.1.1.1.2, ω.1.1.2.1.2), ω.1.2.2), ω.2))))
      (fun p => dec3 p.1 p.2)
    let e4 := estErrorProb (Q.map fun ω => (ω.1.2.2, (Y {3} ω, (((ω.1.1.1.2, ω.1.1.2.2), ω.1.2.1), ω.2))))
      (fun p => dec4 p.1 p.2)
    (n2 : ℝ) - (pRec P {1, 2} / (D4 P * pRec P {2})) * (c3 : ℝ)
             - (pRec P {1, 3} / (D4 P * pRec P {3})) * (c4 : ℝ) ≥
      (1 / D4 P) * ((b21 + b23 + b24 : ℝ) +
        max ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
             (pRec P {1} / pRec P {0, 1, 3}) * (a13 : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * (a14 : ℝ))
            ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
             (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * (a13 : ℝ) +
             (pRec P {1} / pRec P {0, 1, 2}) * (a14 : ℝ))) -
      phase2FanoSlack P a12 a13 a14 b21 b23 b24 c3 c4 e1 e2 e3 e4 := by
  dsimp only
  haveI : Nonempty Fq := Fintype.card_pos_iff.mp (by omega)
  let q := Fintype.card Fq
  have hlog : 0 < log2 (q : ℝ) := log2_nat_pos hq
  have hlog1 : 1 ≤ log2 (q : ℝ) := by
    unfold log2
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [one_le_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    exact Real.log_le_log (by norm_num) h2
  let Msg := ResidualMsg Fq a12 a13 a14 b21 b23 b24 c3 c4
  let Q : ProbDist (Msg × (Fin n2 → Finset (Fin 4))) :=
    (ProbDist.uniform (α := Msg)).prod (iidDist P n2)
  let Y : Finset (Fin 4) → Msg × (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq) :=
    fun S ω => obsSubset (fun t m _ => enc t m) S (ω.1, ()) ω.2
  have hp0 : 0 < pRec P {0} := hp 0
  have hp1 : 0 < pRec P {1} := hp 1
  have hp2 : 0 < pRec P {2} := hp 2
  have hp3 : 0 < pRec P {3} := hp 3
  have hp12 : 0 < pRec P {1, 2} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp13 : 0 < pRec P {1, 3} := lt_of_lt_of_le hp3 (pRec_mono P (by decide))
  have hp123 : 0 < pRec P {1, 2, 3} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp012 : 0 < pRec P {0, 1, 2} := lt_of_lt_of_le hp2 (pRec_mono P (by decide))
  have hp013 : 0 < pRec P {0, 1, 3} := lt_of_lt_of_le hp3 (pRec_mono P (by decide))
  have hpU : 0 < pRec P Finset.univ := lt_of_lt_of_le hp2 (pRec_mono P (Finset.subset_univ _))
  have hD : 0 < D4 P := D4_pos P hp2 hp3
  let A12 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a12 → Fq) := fun ω => ω.1.1.1.1.1
  let A13 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a13 → Fq) := fun ω => ω.1.1.1.1.2
  let A14 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin a14 → Fq) := fun ω => ω.1.1.1.2
  let B21 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin b21 → Fq) := fun ω => ω.1.1.2.1.1
  let B23 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin b23 → Fq) := fun ω => ω.1.1.2.1.2
  let B24 : Msg × (Fin n2 → Finset (Fin 4)) → (Fin b24 → Fq) := fun ω => ω.1.1.2.2
  let C3  : Msg × (Fin n2 → Finset (Fin 4)) → (Fin c3 → Fq)  := fun ω => ω.1.2.1
  let C4  : Msg × (Fin n2 → Finset (Fin 4)) → (Fin c4 → Fq)  := fun ω => ω.1.2.2
  have hY_proj : ∀ {S S' : Finset (Fin 4)}, S ⊆ S' →
      ∃ f : (Fin n2 → Option Fq) → (Fin n2 → Finset (Fin 4)) → (Fin n2 → Option Fq),
        ∀ ω, Y S ω = f (Y S' ω) ω.2 := by
    intro S S' hSS'
    refine ⟨fun y E t => if (E t ∩ S).Nonempty then y t else none, fun ω => ?_⟩
    funext t; dsimp only [Y, obsSubset]
    by_cases hS : (ω.2 t ∩ S).Nonempty
    · have hS' : (ω.2 t ∩ S').Nonempty := hS.mono (Finset.inter_subset_inter_left hSS')
      simp [hS, hS']
    · simp [hS]
  let e1 := estErrorProb (Q.map fun ω => (ω.1.1.1, (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2)))) (fun p => dec1 p.1 p.2)
  let e2 := estErrorProb (Q.map fun ω => (ω.1.1.2, (Y {1} ω, ((ω.1.1.1.1.1, ω.1.2), ω.2)))) (fun p => dec2 p.1 p.2)
  let e3 := estErrorProb (Q.map fun ω => (ω.1.2.1, (Y {2} ω, (((ω.1.1.1.1.2, ω.1.1.2.1.2), ω.1.2.2), ω.2)))) (fun p => dec3 p.1 p.2)
  let e4 := estErrorProb (Q.map fun ω => (ω.1.2.2, (Y {3} ω, (((ω.1.1.1.2, ω.1.1.2.2), ω.1.2.1), ω.2)))) (fun p => dec4 p.1 p.2)
  let d1 := 1 + e1 * (a12 + a13 + a14 : ℝ)
  let d2 := 1 + e2 * (b21 + b23 + b24 : ℝ)
  let d3 := 1 + e3 * (c3 : ℝ)
  let d4 := 1 + e4 * (c4 : ℝ)
  have hfano3 : condHQ q Q C3 (fun ω => (Y {2} ω, (((A13 ω, B23 ω), C4 ω), ω.2))) ≤ d3 :=
    condHQ_fano_vec hq Q c3 C3 (fun ω => (Y {2} ω, (((A13 ω, B23 ω), C4 ω), ω.2))) (fun p => dec3 p.1 p.2)
  have hfano4 : condHQ q Q C4 (fun ω => (Y {3} ω, (((A14 ω, B24 ω), C3 ω), ω.2))) ≤ d4 :=
    condHQ_fano_vec hq Q c4 C4 (fun ω => (Y {3} ω, (((A14 ω, B24 ω), C3 ω), ω.2))) (fun p => dec4 p.1 p.2)
  have hfano2 : condHQ q Q (fun ω => ω.1.1.2)
      (fun ω => (Y {1} ω, ((A12 ω, (C3 ω, C4 ω)), ω.2))) ≤ d2 := by
    have hf := fano_inequality_card
      (Q.map fun ω => (ω.1.1.2, (Y {1} ω, ((A12 ω, (C3 ω, C4 ω)), ω.2)))) (fun p => dec2 p.1 p.2)
    have hbin : binaryEntropy e2 ≤ 1 := binaryEntropy_le_one (estErrorProb_nonneg _ _) (estErrorProb_le_one _ _)
    have hcard : log2 (Fintype.card (((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) : ℝ) =
        (b21 + b23 + b24 : ℝ) * log2 (q : ℝ) := by
      have h1 := log2_card_prod_vec_div (Fq := Fq) hq b21 b23
      have h2 := log2_card_vec_div (Fq := Fq) hq b24
      have hp1' : (0 : ℝ) < (Fintype.card ((Fin b21 → Fq) × (Fin b23 → Fq)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hp2' : (0 : ℝ) < (Fintype.card (Fin b24 → Fq) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, log2_mul_pos hp1' hp2']
      have h1' : log2 (Fintype.card ((Fin b21 → Fq) × (Fin b23 → Fq)) : ℝ) = ((b21 : ℝ) + (b23 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp h1
      have h2' : log2 (Fintype.card (Fin b24 → Fq) : ℝ) = (b24 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp h2
      rw [h1', h2']; ring
    rw [hcard] at hf
    unfold condHQ condH
    rw [div_le_iff₀ hlog]
    dsimp only [d2]; nlinarith
  have hfano1 : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2))) ≤ d1 := by
    have hf := fano_inequality_card
      (Q.map fun ω => (ω.1.1.1, (Y {0} ω, ((ω.1.1.2, ω.1.2), ω.2)))) (fun p => dec1 p.1 p.2)
    have hbin : binaryEntropy e1 ≤ 1 := binaryEntropy_le_one (estErrorProb_nonneg _ _) (estErrorProb_le_one _ _)
    have hcard : log2 (Fintype.card (((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq)) : ℝ) =
        (a12 + a13 + a14 : ℝ) * log2 (q : ℝ) := by
      have h1 := log2_card_prod_vec_div (Fq := Fq) hq a12 a13
      have h2 := log2_card_vec_div (Fq := Fq) hq a14
      have hp1' : (0 : ℝ) < (Fintype.card ((Fin a12 → Fq) × (Fin a13 → Fq)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hp2' : (0 : ℝ) < (Fintype.card (Fin a14 → Fq) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Fintype.card_prod, Nat.cast_mul, log2_mul_pos hp1' hp2']
      have h1' : log2 (Fintype.card ((Fin a12 → Fq) × (Fin a13 → Fq)) : ℝ) = ((a12 : ℝ) + (a13 : ℝ)) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp h1
      have h2' : log2 (Fintype.card (Fin a14 → Fq) : ℝ) = (a14 : ℝ) * log2 (q : ℝ) :=
        (div_eq_iff (ne_of_gt hlog)).mp h2
      rw [h1', h2']; ring
    rw [hcard] at hf
    unfold condHQ condH
    rw [div_le_iff₀ hlog]
    dsimp only [d1]; nlinarith
  let Phi : ℝ :=
    condHQ q Q (Y {1, 2}) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) +
    condHQ q Q (Y {1, 3}) (fun ω => ((A14 ω, (ω.1.1.2, ω.1.2)), ω.2)) -
    condHQ q Q (Y {1}) (fun ω => ((ω.1.1.2, ω.1.2), ω.2)) +
    condHQ q Q (Y {1}) (fun ω => ((A12 ω, (ω.1.1.2, ω.1.2)), ω.2))
  have hsteps12 := phase2_steps12 hq P hp n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d2 d3 d4 hfano2 hfano3 hfano4
  -- Step 3 (Bounding `Φ` by `Φ_1` and symmetrically `Φ_2`):
  -- Conditional independence of `A12, A13, A14` given `(M234, E)`:
  have hA_ent_13 : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ) + (a14 : ℝ) := by
    let e : Msg ≃ ((Fin a12 → Fq) × (Fin a14 → Fq)) ×
        ((Fin a13 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
      { toFun := fun m => ((m.1.1.1.1, m.1.1.2), (m.1.1.1.2, (m.1.2, m.2)))
        invFun := fun p => ((((p.1.1, p.2.1), p.1.2), p.2.2.1), p.2.2.2)
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩ => rfl }
    have h1 := condHQ_split_uniform hq (iidDist P n2) e
    rw [log2_card_prod_vec_div hq a12 a14] at h1
    -- `H(A | A13, M234, E) = H((A12, A14) | A13, M234, E)` since `A13` is already conditioned on!
    have h2 : condHQ q Q (fun ω => ω.1.1.1) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) =
        condHQ q Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; congr 1
      have hch1 := condH_chain Q A13 (fun ω => (A12 ω, A14 ω)) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))
      have hA13_det : condH Q A13 (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) = 0 := by
        have hnn := condH_nonneg Q A13 (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))
        have hle := condH_le_comp_snd Q A13 (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => p.1.1)
        have h0 : condH Q A13 A13 = 0 := condH_self_zero Q A13
        have hcomp : ((fun p : ((Fin a13 → Fq) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) × (Fin n2 → Finset (Fin 4)) => p.1.1) ∘
            fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) = A13 := rfl
        rw [hcomp, h0] at hle
        linarith
      -- Also `H((A12, A14) | A13, (A13, M234, E)) = H((A12, A14) | (A13, M234, E))`.
      have hdup : condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => (A13 ω, ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2))) =
          condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
        apply le_antisymm
        · exact condH_le_comp_snd Q _ _ Prod.snd
        · have h := condH_le_comp_snd Q (fun ω => (A12 ω, A14 ω))
            (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.1, p))
          exact h
      have heq_fst : condH Q (fun ω => ω.1.1.1) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) =
          condH Q (fun ω => (A13 ω, (A12 ω, A14 ω))) (fun ω => ((A13 ω, (ω.1.1.2, ω.1.2)), ω.2)) := by
        let e' : ((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq) ≃
            (Fin a13 → Fq) × ((Fin a12 → Fq) × (Fin a14 → Fq)) :=
          { toFun := fun ((x, y), z) => (y, (x, z))
            invFun := fun (y, (x, z)) => ((x, y), z)
            left_inv := fun ((_, _), _) => rfl
            right_inv := fun (_, (_, _)) => rfl }
        exact (condH_map_fst_equiv Q (fun ω => ω.1.1.1) _ e').symm
      rw [heq_fst, hch1, hA13_det, zero_add, hdup]
    rw [h2]; exact h1
  -- Symmetrically `H_q(A | A14, M234, E) = a12 + a13` and `H_q(A | A12, A14, M234, E) = a13` and `H_q(A | A13, A14, M234, E) = a12`.
  have hA_ent_12_14 : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a13 : ℝ) := by
    let e : Msg ≃ (Fin a13 → Fq) ×
        (((Fin a12 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
      { toFun := fun m => (m.1.1.1.2, ((m.1.1.1.1, m.1.1.2), (m.1.2, m.2)))
        invFun := fun p => ((((p.2.1.1, p.1), p.2.1.2), p.2.2.1), p.2.2.2)
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
    have h1 := condHQ_split_uniform hq (iidDist P n2) e
    rw [log2_card_vec_div hq a13] at h1
    have h2 : condHQ q Q (fun ω => ω.1.1.1) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) =
        condHQ q Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; congr 1
      have hch1 := condH_chain Q (fun ω => (A12 ω, A14 ω)) A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))
      have hdet : condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = 0 := by
        have hnn := condH_nonneg Q (fun ω => (A12 ω, A14 ω)) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))
        have hle := condH_le_comp_snd Q (fun ω => (A12 ω, A14 ω)) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => p.1.1)
        have h0 : condH Q (fun ω => (A12 ω, A14 ω)) (fun ω => (A12 ω, A14 ω)) = 0 :=
          condH_self_zero Q (fun ω => (A12 ω, A14 ω))
        dsimp only [Function.comp_def] at hle
        rw [h0] at hle; linarith
      have hdup : condH Q A13 (fun ω => ((A12 ω, A14 ω), (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) =
          condH Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) :=
        le_antisymm (condH_le_comp_snd Q _ _ Prod.snd)
          (condH_le_comp_snd Q A13 (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.1, p)))
      have heq_fst : condH Q (fun ω => ω.1.1.1) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) =
          condH Q (fun ω => ((A12 ω, A14 ω), A13 ω)) (fun ω => (((A12 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) := by
        let e' : ((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq) ≃
            ((Fin a12 → Fq) × (Fin a14 → Fq)) × (Fin a13 → Fq) :=
          { toFun := fun ((x, y), z) => ((x, z), y)
            invFun := fun ((x, z), y) => ((x, y), z)
            left_inv := fun ((_, _), _) => rfl
            right_inv := fun ((_, _), _) => rfl }
        exact (condH_map_fst_equiv Q (fun ω => ω.1.1.1) _ e').symm
      rw [heq_fst, hch1, hdet, zero_add, hdup]
    rw [h2]; exact h1
  have hA_ent_13_14 : condHQ q Q (fun ω => ω.1.1.1)
      (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = (a12 : ℝ) := by
    let e : Msg ≃ (Fin a12 → Fq) ×
        (((Fin a13 → Fq) × (Fin a14 → Fq)) × ((((Fin b21 → Fq) × (Fin b23 → Fq)) × (Fin b24 → Fq)) × ((Fin c3 → Fq) × (Fin c4 → Fq)))) :=
      { toFun := fun m => (m.1.1.1.1, ((m.1.1.1.2, m.1.1.2), (m.1.2, m.2)))
        invFun := fun p => ((((p.1, p.2.1.1), p.2.1.2), p.2.2.1), p.2.2.2)
        left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
    have h1 := condHQ_split_uniform hq (iidDist P n2) e
    rw [log2_card_vec_div hq a12] at h1
    have h2 : condHQ q Q (fun ω => ω.1.1.1) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) =
        condHQ q Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) := by
      unfold condHQ; congr 1
      have hch1 := condH_chain Q (fun ω => (A13 ω, A14 ω)) A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))
      have hdet : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) = 0 := by
        have hnn := condH_nonneg Q (fun ω => (A13 ω, A14 ω)) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))
        have hle := condH_le_comp_snd Q (fun ω => (A13 ω, A14 ω)) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => p.1.1)
        have h0 : condH Q (fun ω => (A13 ω, A14 ω)) (fun ω => (A13 ω, A14 ω)) = 0 :=
          condH_self_zero Q (fun ω => (A13 ω, A14 ω))
        dsimp only [Function.comp_def] at hle
        rw [h0] at hle; linarith
      have hdup : condH Q A12 (fun ω => ((A13 ω, A14 ω), (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2))) =
          condH Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) :=
        le_antisymm (condH_le_comp_snd Q _ _ Prod.snd)
          (condH_le_comp_snd Q A12 (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) (fun p => (p.1.1, p)))
      have heq_fst : condH Q (fun ω => ω.1.1.1) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) =
          condH Q (fun ω => ((A13 ω, A14 ω), A12 ω)) (fun ω => (((A13 ω, A14 ω), (ω.1.1.2, ω.1.2)), ω.2)) := by
        let e' : ((Fin a12 → Fq) × (Fin a13 → Fq)) × (Fin a14 → Fq) ≃
            ((Fin a13 → Fq) × (Fin a14 → Fq)) × (Fin a12 → Fq) :=
          { toFun := fun ((x, y), z) => ((y, z), x)
            invFun := fun ((y, z), x) => ((x, y), z)
            left_inv := fun ((_, _), _) => rfl
            right_inv := fun ((_, _), _) => rfl }
        exact (condH_map_fst_equiv Q (fun ω => ω.1.1.1) _ e').symm
      rw [heq_fst, hch1, hdet, zero_add, hdup]
    rw [h2]; exact h1
  have hd1_nn : 0 ≤ d1 := by dsimp only [d1]; have : 0 ≤ e1 := estErrorProb_nonneg _ _; positivity
  have hPhi1_bound := phase2_phi1 hq P hp n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hd1_nn hfano1 hA_ent_13 hA_ent_12_14 hA_ent_13_14
  have hPhi2_bound := phase2_phi2 hq P hp n2 a12 a13 a14 b21 b23 b24 c3 c4 enc d1 hd1_nn hfano1 hA_ent_13_14
  -- Step 4: Combine `heq11`, `hexp2`, `hPhi1_bound`, and `hPhi2_bound`!
  have hPhi_max :
      max ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
           (pRec P {1} / pRec P {0, 1, 3}) * (a13 : ℝ) +
           (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 3} * pRec P Finset.univ)) * (a14 : ℝ))
          ((pRec P {1, 2, 3} / pRec P Finset.univ) * (a12 : ℝ) +
           (pRec P {1} * pRec P {1, 2, 3} / (pRec P {1, 2} * pRec P Finset.univ)) * (a13 : ℝ) +
           (pRec P {1} / pRec P {0, 1, 2}) * (a14 : ℝ)) -
      (1 + pRec P {1} / pRec P {1, 2} + pRec P {1} / pRec P {1, 3}) * d1 ≤ Phi := by
    have h1 : 0 ≤ pRec P {1} / pRec P {1, 2} * d1 := mul_nonneg (div_nonneg (le_of_lt hp1) (le_of_lt hp12)) hd1_nn
    have h2 : 0 ≤ pRec P {1} / pRec P {1, 3} * d1 := mul_nonneg (div_nonneg (le_of_lt hp1) (le_of_lt hp13)) hd1_nn
    rw [sub_le_iff_le_add, max_le_iff]
    exact ⟨by linarith, by linarith⟩
  have h1D : 0 ≤ 1 / D4 P := div_nonneg zero_le_one (le_of_lt hD)
  have hstep := mul_le_mul_of_nonneg_left hPhi_max h1D
  unfold phase2FanoSlack
  dsimp only [d1, d2, d3, d4, Phi] at hstep hsteps12 ⊢
  linarith

end Phase2Converse

end InfoTheory.PaperProofs.ErasureBcPeSuboptimality
