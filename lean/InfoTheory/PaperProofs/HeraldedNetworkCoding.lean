import Lean
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Gibbs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.K23Cert
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.KTwoM
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.QmLimit
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Ops
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Sphere
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.CascadingQm
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.BetheCausal
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Nondet
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.BetheBounds
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Signed
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.SignedRates
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Triangle

/-!
# Heralded Network Coding — Complete Formal Verification Entry Module

End-to-end formalization of all 16 theorem-level results of
*Breaking the Routing Barrier in Heralded Network Coding*
(Proposition 1 is explicitly verified by exact rational computation).

Every operational definition (`Net.Heralded`, `Net.ZeroOneHeralded`, `Net.CosetHeralded`,
`Net.Signed`, `NondetCode`, `LinearNondetCode`, `CausalProtocol`, `CausalCode`,
`MultiHeralded`, `MultiSigned`) is wired directly into the exported theorem statements.
-/

open scoped BigOperators
open Finset InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding

/-! ### Helper: deriving `HeraldedAchievable` rate bounds from block inequalities -/

private lemma heralded_rate_le {N : Net} {R α β γ : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hbound : ∀ (q D r : ℕ), 0 < q → 1 ≤ r → N.Heralded q D r →
      α * log2 (q : ℝ) ≤ β * log2 (D : ℝ) + γ * log2 (r : ℝ))
    (hR : N.HeraldedAchievable R) : R ≤ β / α := by
  by_contra hlt; push Not at hlt
  set δ : ℝ := R - β / α
  have hδ : 0 < δ := sub_pos.2 hlt
  set ε : ℝ := δ / (2 * (1 + γ / α))
  have hden : 0 < 2 * (1 + γ / α) := by
    have : 0 ≤ γ / α := div_nonneg hγ hα.le
    linarith
  have hε : 0 < ε := div_pos hδ hden
  obtain ⟨q, D, r, hD2, hr1, ⟨H⟩, hrate, hcat⟩ := hR ε hε
  have hlogD : 0 < log2 (D : ℝ) :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < D))) (Real.log_pos one_lt_two)
  have hq : 0 < q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := by omega
    subst hq0
    have hRε : 0 < R - ε := by
      have h1 : ε ≤ δ / 2 := by
        dsimp [ε]
        have hge : (2 : ℝ) ≤ 2 * (1 + γ / α) := by
          have : 0 ≤ γ / α := div_nonneg hγ hα.le; linarith
        exact div_le_div_of_nonneg_left hδ.le (by norm_num) hge
      have : 0 ≤ β / α := div_nonneg hβ hα.le
      dsimp [δ] at h1; linarith
    have h0' : log2 ((0 : ℕ) : ℝ) = 0 := by simp [log2]
    rw [h0'] at hrate; nlinarith
  have hb := hbound q D r hq hr1 H
  have h1 : α * ((R - ε) * log2 (D : ℝ)) ≤ α * log2 (q : ℝ) :=
    mul_le_mul_of_nonneg_left hrate hα.le
  have h2 : γ * log2 (r : ℝ) ≤ γ * (ε * log2 (D : ℝ)) :=
    mul_le_mul_of_nonneg_left hcat hγ
  have h3 : α * (R - ε) * log2 (D : ℝ) ≤ (β + γ * ε) * log2 (D : ℝ) := by linarith
  have h4 : α * (R - ε) ≤ β + γ * ε := by nlinarith
  have h5 : R - ε ≤ β / α + (γ / α) * ε := by
    have := (div_le_div_iff_of_pos_right hα).2 h4
    field_simp [hα.ne'] at this ⊢; linarith
  have h6 : δ ≤ (1 + γ / α) * ε := by dsimp [δ]; linarith
  have h7 : (1 + γ / α) * ε = δ / 2 := by
    dsimp [ε]
    have hne : (1 + γ / α) ≠ 0 := by linarith
    field_simp [hne]
  linarith

/-! ### Lemma 1 (`lem:gibbs`): Gibbs–Markov principle for heralded restrictions -/

theorem lemma1_gibbs_markov {N : Net} {q D r : ℕ} (H : N.Heralded q D r) (hq : 0 < q)
    (hcov : ∀ i, (N.sees i).Nonempty) :
    N.ProfileProps q D r (N.profile H hq) :=
  Gibbs.gibbs_profileProps H hq hcov

/-! ### Theorem 1 (`thm:k23`): Heralded converse `11/13` on `E₀₁ ⊗ K₃` (`K_{2,3}`) -/

theorem theorem1_k23_converse {q D r : ℕ} (hq : 0 < q) (H : K23.Heralded q D r) :
    13 * log2 (q : ℝ) ≤ 11 * log2 (D : ℝ) + 4 * log2 (r : ℝ) := by
  have hp := Gibbs.gibbs_profileProps H hq BetheBounds.k23_cov
  refine K23Cert.profile_1113 (K23.profile H hq) (log2 q) (log2 D) (log2 r) hp.poly
    (hp.edgeCap 0) (hp.edgeCap 1) (hp.edgeCap 2) (hp.edgeCap 3) (hp.edgeCap 4) (hp.edgeCap 5)
    (hp.msgCap 0) (hp.msgCap 1) (hp.msgCap 2) (hp.msgCap 3) ?_ ?_ ?_ ?_ ?_ ?_
  · have hall : K23.allMsgs = ({0, 1, 2, 3} : Finset (Fin 10)) := by decide
    have hj := hp.msgJoint
    rw [hall] at hj; simpa [K23] using hj
  · convert hp.markov ({0, 2, 3} : Finset (Fin 5)) using 3 <;> decide
  · convert hp.markov ({0, 2, 4} : Finset (Fin 5)) using 3 <;> decide
  · convert hp.markov ({0, 3, 4} : Finset (Fin 5)) using 3 <;> decide
  · convert hp.markov ({2} : Finset (Fin 5)) using 3 <;> decide
  · convert hp.markov ({3} : Finset (Fin 5)) using 3 <;> decide

theorem theorem1_k23_rate {R : ℝ} (hR : K23.HeraldedAchievable R) : R ≤ 11 / 13 :=
  heralded_rate_le (N := K23) (α := 13) (β := 11) (γ := 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun q D r hq _ H => theorem1_k23_converse hq H) hR

/-! ### Proposition 2 (`prop:qm`): Heralded converse `2m/(3m-2)` on `Q_m` (`m ≥ 3`) -/

theorem proposition2_qm_converse (m : ℕ) (hm : 3 ≤ m) {q D r : ℕ} (hq : 0 < q)
    (H : (QNet m).Heralded q D r) :
    (3 * (m : ℝ) - 2) * log2 (q : ℝ) ≤ 2 * (m : ℝ) * log2 (D : ℝ) + (m : ℝ) * log2 (r : ℝ) :=
  KTwoM.qnet_decode hm (Gibbs.gibbs_profileProps H hq (BetheBounds.qnet_cov m hm))

theorem proposition2_qm_rate (m : ℕ) (hm : 3 ≤ m) {R : ℝ} (hR : (QNet m).HeraldedAchievable R) :
    R ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact heralded_rate_le (N := QNet m) (α := 3 * (m : ℝ) - 2) (β := 2 * (m : ℝ)) (γ := (m : ℝ))
    (by linarith) (by linarith) (by linarith)
    (fun q D r hq _ H => proposition2_qm_converse m hm hq H) hR

/-! ### Proposition 3 (`prop:qmlp`): Exact Shannon+Markov limit on `Q_m` -/

theorem proposition3_qm_exact_limit (m : ℕ) (hm : 3 ≤ m) :
    ∃ h : Finset (Fin ((QNet m).a + (QNet m).b)) → ℝ,
      IsPolymatroid ((QNet m).a + (QNet m).b) h ∧
      (∀ e, h {(QNet m).edgeIdx e} ≤ 1) ∧
      (∀ i, h {(QNet m).msgIdx i} ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
      h (QNet m).allMsgs = (m : ℝ) * (2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
      (∀ V₁ : Finset (Fin (QNet m).nv),
        h ((QNet m).sideSet V₁ ∪ (QNet m).cutSet V₁) +
          h ((QNet m).sideSet V₁ᶜ ∪ (QNet m).cutSet V₁) =
          h univ + h ((QNet m).cutSet V₁)) :=
  QmLimit.qm_exact_limit m hm

/-! ### Proposition 4 (`prop:nd`): Nondeterministic network codes -/

noncomputable def proposition4_unambiguous_equiv {N : Net} {q D : ℕ}
    (hcov : ∀ i, (N.sees i).Nonempty) :
    {C : Nondet.NondetCode N q D // C.Unambiguous} ≃
      {H : N.Heralded q D 1 // N.ZeroOneHeralded H} :=
  Nondet.unambiguousEquivZeroOneHeralded hcov

noncomputable def proposition4_const_ambiguity {N : Net} {q D N₀ : ℕ}
    (C : Nondet.NondetCode N q D) (hnv : 0 < N.nv) (hN0 : 0 < N₀) (hconst : C.ConstAmbiguity N₀) :
    N.Heralded q D 1 :=
  C.toHeraldedOfConstAmbiguity hnv hN0 hconst

theorem proposition4_nondet_k23 {q D : ℕ} (C : Nondet.NondetCode K23 q D) (hq : 0 < q) :
    13 * log2 (q : ℝ) ≤ 11 * log2 (D : ℝ) :=
  Nondet.nondet_k23 C hq

theorem proposition4_nondet_qm {m q D : ℕ} (hm : 3 ≤ m)
    (C : Nondet.NondetCode (QNet m) q D) (hq : 0 < q) :
    (3 * (m : ℝ) - 2) * log2 (q : ℝ) ≤ 2 * (m : ℝ) * log2 (D : ℝ) :=
  Nondet.nondet_qm hm C hq

/-! ### Lemma 2 (`lem:bethe`): Bethe inequality for coset restrictions and causal codes -/

theorem lemma2_coset_bethe {N : Net} {q D : ℕ} (H : N.Heralded q D 1) (hq : 0 < q)
    (hcov : ∀ i, (N.sees i).Nonempty) (hloop : ∀ e, N.src e ≠ N.dst e)
    (hC : N.CosetHeralded H) :
    N.Bethe (N.profile H hq) :=
  BetheCausal.coset_bethe H hq hcov hloop hC

theorem lemma2_causal_local_dec {N : Net} (C : BetheCausal.CausalCode N)
    (v : Fin N.nv) (i : N.Seen v)
    (μ μ' : ∀ j, Fin (C.msgCard j))
    (hμ : ∀ j, 0 < (C.msgDist j).pmf (μ j))
    (hμ' : ∀ j, 0 < (C.msgDist j).pmf (μ' j))
    (hview : C.vertView μ v = C.vertView μ' v) :
    μ i.1 = μ' i.1 :=
  BetheCausal.causal_local_dec C v i μ μ' hμ hμ' hview

theorem lemma2_causal_bethe {N : Net} (hloopless : ∀ e : Fin N.b, N.src e ≠ N.dst e)
    (C : BetheCausal.CausalCode N) :
    ∑ v : Fin N.nv, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.vertView μ v) ≤
      shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map C.run) +
      ∑ e : Fin N.b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) :=
  BetheCausal.causal_bethe hloopless C

/-! ### Proposition 5 (`prop:gap`): Lower bounds on the Bethe gap `Γ` -/

theorem proposition5_bethe_gap_k23 {q D r : ℕ} (hq : 0 < q) (H : K23.Heralded q D r) :
    8 * log2 (q : ℝ) - 6 * log2 (D : ℝ) - 4 * log2 (r : ℝ) ≤ K23.gap (K23.profile H hq) := by
  have hp := Gibbs.gibbs_profileProps H hq BetheBounds.k23_cov
  have h1 := K23Cert.profile_gap (K23.profile H hq) (log2 q) (log2 D) (log2 r) hp.poly
    (hp.edgeCap 0) (hp.edgeCap 1) (hp.edgeCap 2) (hp.edgeCap 3) (hp.edgeCap 4) (hp.edgeCap 5)
    (hp.msgCap 0) (hp.msgCap 1) (hp.msgCap 2) (hp.msgCap 3)
    (by have hall : K23.allMsgs = ({0, 1, 2, 3} : Finset (Fin 10)) := by decide
        have hj := hp.msgJoint; rw [hall] at hj; simpa [K23] using hj)
    (by convert hp.markov ({0} : Finset (Fin 5)) using 3 <;> decide)
    (by convert hp.markov ({1} : Finset (Fin 5)) using 3 <;> decide)
    (by convert hp.markov ({2} : Finset (Fin 5)) using 3 <;> decide)
    (by convert hp.markov ({3} : Finset (Fin 5)) using 3 <;> decide)
    (by convert hp.markov ({4} : Finset (Fin 5)) using 3 <;> decide)
  have hgap : K23.gap (K23.profile H hq) =
      K23.profile H hq ({4, 5, 6} : Finset (Fin 10)) +
      K23.profile H hq ({7, 8, 9} : Finset (Fin 10)) +
      K23.profile H hq ({4, 7} : Finset (Fin 10)) +
      K23.profile H hq ({5, 8} : Finset (Fin 10)) +
      K23.profile H hq ({6, 9} : Finset (Fin 10)) -
      K23.profile H hq ({4, 5, 6, 7, 8, 9} : Finset (Fin 10)) -
      (K23.profile H hq {4} + K23.profile H hq {5} + K23.profile H hq {6} +
       K23.profile H hq {7} + K23.profile H hq {8} + K23.profile H hq {9}) := by
    unfold Net.gap
    rw [Fin.sum_univ_five, Fin.sum_univ_six]
    have hs0 : K23.star 0 = ({4, 5, 6} : Finset (Fin 10)) := by decide
    have hs1 : K23.star 1 = ({7, 8, 9} : Finset (Fin 10)) := by decide
    have hs2 : K23.star 2 = ({4, 7} : Finset (Fin 10)) := by decide
    have hs3 : K23.star 3 = ({5, 8} : Finset (Fin 10)) := by decide
    have hs4 : K23.star 4 = ({6, 9} : Finset (Fin 10)) := by decide
    have hall : K23.allEdges = ({4, 5, 6, 7, 8, 9} : Finset (Fin 10)) := by decide
    rw [hs0, hs1, hs2, hs3, hs4, hall]
    rfl
  rw [hgap]; exact h1

theorem proposition5_bethe_gap_qm (m : ℕ) (hm : 3 ≤ m) {q D r : ℕ} (hq : 0 < q)
    (H : (QNet m).Heralded q D r) :
    (4 * (m : ℝ) - 4) * log2 (q : ℝ) - 2 * (m : ℝ) * log2 (D : ℝ) - ((m : ℝ) + 1) * log2 (r : ℝ) ≤
      (QNet m).gap ((QNet m).profile H hq) :=
  KTwoM.qnet_gap hm (Gibbs.gibbs_profileProps H hq (BetheBounds.qnet_cov m hm))

theorem proposition5_bethe_gap_hm (m : ℕ) (hm : 3 ≤ m) {q D r : ℕ} (hq : 0 < q)
    (H : (HNet m).Heralded q D r) :
    (3 * (m : ℝ) - 1) * log2 (q : ℝ) - 2 * (m : ℝ) * log2 (D : ℝ) - ((m : ℝ) + 1) * log2 (r : ℝ) ≤
      (HNet m).gap ((HNet m).profile H hq) :=
  KTwoM.hnet_gap hm (Gibbs.gibbs_profileProps H hq (BetheBounds.hnet_cov m hm))

/-! ### Theorem 2 (`thm:coset`): Coset and causal routing converses -/

theorem theorem2_coset_k23 {q D : ℕ} (hq : 0 < q) (H : K23.Heralded q D 1)
    (hC : K23.CosetHeralded H) :
    8 * log2 (q : ℝ) ≤ ∑ e : Fin K23.b, K23.profile H hq {K23.edgeIdx e} ∧
    ∑ e : Fin K23.b, K23.profile H hq {K23.edgeIdx e} ≤ 6 * log2 (D : ℝ) :=
  BetheBounds.coset_k23 hq H hC

theorem theorem2_coset_qm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q)
    (H : (QNet m).Heralded q D 1) (hC : (QNet m).CosetHeralded H) :
    (4 * (m : ℝ) - 4) * log2 (q : ℝ) ≤ ∑ e : Fin (QNet m).b, (QNet m).profile H hq {(QNet m).edgeIdx e} ∧
    ∑ e : Fin (QNet m).b, (QNet m).profile H hq {(QNet m).edgeIdx e} ≤ 2 * (m : ℝ) * log2 (D : ℝ) :=
  BetheBounds.coset_qm m hm hq H hC

theorem theorem2_coset_hm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q)
    (H : (HNet m).Heralded q D 1) (hC : (HNet m).CosetHeralded H) :
    (3 * (m : ℝ) - 1) * log2 (q : ℝ) ≤ ∑ e : Fin (HNet m).b, (HNet m).profile H hq {(HNet m).edgeIdx e} ∧
    ∑ e : Fin (HNet m).b, (HNet m).profile H hq {(HNet m).edgeIdx e} ≤ 2 * (m : ℝ) * log2 (D : ℝ) :=
  BetheBounds.coset_hm m hm hq H hC

theorem theorem2_causal_k23 {q D : ℕ} (hq : 0 < q) (hD : 0 < D) (C : BetheCausal.CausalCode K23)
    (hU : C.IsUniformWithWireCap q D hq) :
    8 * log2 (q : ℝ) ≤ ∑ e : Fin K23.b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin K23.b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 6 * log2 (D : ℝ) :=
  BetheBounds.causal_k23 hq hD C hU

theorem theorem2_causal_qm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q) (hD : 0 < D)
    (C : BetheCausal.CausalCode (QNet m)) (hU : C.IsUniformWithWireCap q D hq) :
    (4 * (m : ℝ) - 4) * log2 (q : ℝ) ≤ ∑ e : Fin (QNet m).b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin (QNet m).b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 2 * (m : ℝ) * log2 (D : ℝ) :=
  BetheBounds.causal_qm m hm hq hD C hU

theorem theorem2_causal_hm (m : ℕ) (hm : 3 ≤ m) {q D : ℕ} (hq : 0 < q) (hD : 0 < D)
    (C : BetheCausal.CausalCode (HNet m)) (hU : C.IsUniformWithWireCap q D hq) :
    (3 * (m : ℝ) - 1) * log2 (q : ℝ) ≤ ∑ e : Fin (HNet m).b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin (HNet m).b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 2 * (m : ℝ) * log2 (D : ℝ) :=
  BetheBounds.causal_hm m hm hq hD C hU

theorem theorem2_coset_rate_k23 {R : ℝ} (hR : K23.CosetAchievable R) : R ≤ 3 / 4 :=
  BetheBounds.coset_rate_k23 hR

theorem theorem2_coset_rate_qm (m : ℕ) (hm : 3 ≤ m) {R : ℝ} (hR : (QNet m).CosetAchievable R) :
    R ≤ (m : ℝ) / (2 * ((m : ℝ) - 1)) :=
  BetheBounds.coset_rate_qm m hm hR

theorem theorem2_coset_rate_hm (m : ℕ) (hm : 3 ≤ m) {R : ℝ} (hR : (HNet m).CosetAchievable R) :
    R ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 1) :=
  BetheBounds.coset_rate_hm m hm hR

/-! ### Proposition 6 (`prop:trianglecoset`): Coset and causal rate `3/2` on `C_3` -/

theorem proposition6_triangle_coset {q D : ℕ} (hq : 0 < q) (H : Tri.Heralded q D 1)
    (hC : Tri.CosetHeralded H) :
    2 * log2 (q : ℝ) ≤ ∑ e : Fin Tri.b, Tri.profile H hq {Tri.edgeIdx e} ∧
    ∑ e : Fin Tri.b, Tri.profile H hq {Tri.edgeIdx e} ≤ 3 * log2 (D : ℝ) :=
  BetheBounds.coset_tri hq H hC

theorem proposition6_triangle_causal {q D : ℕ} (hq : 0 < q) (hD : 0 < D)
    (C : BetheCausal.CausalCode Tri) (hU : C.IsUniformWithWireCap q D hq) :
    2 * log2 (q : ℝ) ≤ ∑ e : Fin Tri.b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ∧
    ∑ e : Fin Tri.b, shannonEntropy ((BetheCausal.prodProbDist C.msgDist).map fun μ => C.edgeView μ e) ≤ 3 * log2 (D : ℝ) :=
  BetheBounds.causal_tri hq hD C hU

theorem proposition6_triangle_coset_rate {R : ℝ} (hR : Tri.CosetAchievable R) : R ≤ 3 / 2 :=
  BetheBounds.coset_rate_tri hR

theorem proposition6_triangle_coset_achievable : Tri.CosetAchievable (3 / 2) :=
  BetheBounds.tri_coset_achievable

/-! ### Corollary 1 (`cor:linnd`): Linear nondeterministic codes cannot beat routing -/

theorem corollary1_linear_nondet_const_coset {N : Net} {dq dD : ℕ}
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (L : Nondet.LinearNondetCode N F dq dD) (hnv : 0 < N.nv) :
    ∃ (N₀ : ℕ) (hN0 : 0 < N₀) (hconst : L.toNondetCode.ConstAmbiguity N₀),
      N.CosetHeralded (L.toNondetCode.toHeraldedOfConstAmbiguity hnv hN0 hconst) :=
  Nondet.linearNondet_constAmbiguity_and_coset L hnv

theorem corollary1_linear_nondet_k23 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {dq dD : ℕ} (L : Nondet.LinearNondetCode K23 F dq dD) :
    8 * log2 ((Fintype.card F : ℝ) ^ dq) ≤ 6 * log2 ((Fintype.card F : ℝ) ^ dD) :=
  BetheBounds.linearNondet_k23 L

theorem corollary1_linear_nondet_qm (m : ℕ) (hm : 3 ≤ m)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {dq dD : ℕ} (L : Nondet.LinearNondetCode (QNet m) F dq dD) :
    (4 * (m : ℝ) - 4) * log2 ((Fintype.card F : ℝ) ^ dq) ≤
      2 * (m : ℝ) * log2 ((Fintype.card F : ℝ) ^ dD) :=
  BetheBounds.linearNondet_qm m hm L

theorem corollary1_linear_nondet_hm (m : ℕ) (hm : 3 ≤ m)
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {dq dD : ℕ} (L : Nondet.LinearNondetCode (HNet m) F dq dD) :
    (3 * (m : ℝ) - 1) * log2 ((Fintype.card F : ℝ) ^ dq) ≤
      2 * (m : ℝ) * log2 ((Fintype.card F : ℝ) ^ dD) :=
  BetheBounds.linearNondet_hm m hm L

theorem corollary1_linear_nondet_tri {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {dq dD : ℕ} (L : Nondet.LinearNondetCode Tri F dq dD) :
    2 * log2 ((Fintype.card F : ℝ) ^ dq) ≤ 3 * log2 ((Fintype.card F : ℝ) ^ dD) :=
  BetheBounds.linearNondet_tri L

/-! ### Theorem 3 (`thm:hm`): Exact heralded rate `1` on `H_m` (`m ≥ 3`) via sphere forcing -/

theorem theorem3_hm_block (m n L : ℕ) (hm : 3 ≤ m) (hL : 2 ≤ L) :
    ∃ (q : ℕ) (H : (HNet m).Heralded q (((m + 3) * L) ^ n) 1),
      L ^ n ≤ q * (1 + n * (L - 1) ^ 2) ∧ (HNet m).ZeroOneHeralded H :=
  Sphere.hnet_construction m n L hm hL

theorem theorem3_hm_achievable (m : ℕ) (hm : 3 ≤ m) : (HNet m).HeraldedAchievable 1 :=
  Sphere.hnet_achievable m hm

theorem theorem3_hm_converse_rate (m : ℕ) (hm : 3 ≤ m) {R : ℝ}
    (hR : (HNet m).HeraldedAchievable R) : R ≤ 1 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := heralded_rate_le (N := HNet m) (α := (m : ℝ)) (β := (m : ℝ)) (γ := 1)
    (by linarith) (by linarith) (by norm_num)
    (fun q D r hq _ H => by simpa using KTwoM.hnet_cut (Gibbs.gibbs_profileProps H hq (BetheBounds.hnet_cov m hm))) hR
  rwa [div_self (by linarith)] at h

theorem theorem3_hm_exact_rate (m : ℕ) (hm : 3 ≤ m) :
    (HNet m).HeraldedAchievable 1 ∧ ∀ R, (HNet m).HeraldedAchievable R → R ≤ 1 :=
  ⟨theorem3_hm_achievable m hm, fun _ hR => theorem3_hm_converse_rate m hm hR⟩

/-! ### Theorem 4 (`thm:qm`): Exact heralded rate `2m/(3m-2)` on `Q_m` (`m ≥ 3`) -/

theorem theorem4_qm_block (m n L : ℕ) (hm : 3 ≤ m) (hL : 2 ≤ L) :
    ∃ (q : ℕ) (H : (QNet m).Heralded (q ^ (2 * m)) (CascadingQm.D0 m n L ^ (3 * m - 2)) 1),
      L ^ n ≤ q * (1 + n * (L - 1) ^ 2) ∧ (QNet m).ZeroOneHeralded H :=
  CascadingQm.qm_cascading_block m n L hm hL

theorem theorem4_qm_exact_rate (m : ℕ) (hm : 3 ≤ m) :
    (QNet m).HeraldedAchievable (2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
    (∀ R : ℝ, (QNet m).HeraldedAchievable R → R ≤ 2 * (m : ℝ) / (3 * (m : ℝ) - 2)) ∧
    2 * (m : ℝ) / (3 * (m : ℝ) - 2) - (m : ℝ) / (2 * ((m : ℝ) - 1)) =
      (m : ℝ) * ((m : ℝ) - 2) / (2 * ((m : ℝ) - 1) * (3 * (m : ℝ) - 2)) :=
  CascadingQm.qm_exact_rate m hm

/-! ### Theorem 5 (`thm:signed`): Signed rate `≥ 1` on `Q_m` over every field `F` -/

theorem theorem5_signed_qm (F : Type*) [Field F] (m : ℕ) (hm : 3 ≤ m) :
    (QNet m).SignedAchievable F 1 :=
  SignedRates.thm_signed_qm F m hm

/-! ### Proposition 7 (`prop:signedk23`): Signed rate `≥ ω/(2(ω-1))` on `K_{2,3}` -/

theorem proposition7_signed_k23 (F : Type*) [Field F] (ω : ℝ)
    (hω : SignedRates.IsMatMulExponent F ω) :
    K23.SignedAchievable F (ω / (2 * (ω - 1))) :=
  SignedRates.prop_signed_k23 F ω hω

/-! ### Proposition 8 (`prop:triangle`): 0/1 heralded rate `2` on `C_3` via Behrend -/

theorem proposition8_triangle_block (n : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, a < n)
    (hAP : ThreeAPFree (A : Set ℕ)) :
    ∃ H : Tri.Heralded (n * A.card) (3 * n) 1, Tri.ZeroOneHeralded H :=
  Triangle.tri_construction_01 n A hA hAP

theorem proposition8_triangle_achievable : Tri.HeraldedAchievable 2 :=
  Triangle.tri_achievable

/-! ### Lemma 3 (`lem:ops`, Appendix B): Five restriction-calculus operations -/

theorem lemma3_ops_prod_01 {N : Net} {a₂ : ℕ} {sees₂ : Fin a₂ → Finset (Fin N.nv)}
    {q₁ : Fin N.a → ℕ} {q₂ : Fin a₂ → ℕ} {D₁ D₂ r₁ r₂ : ℕ}
    {H₁ : Ops.MultiHeralded N q₁ D₁ r₁}
    {H₂ : Ops.MultiHeralded (Ops.netWithDemands N a₂ sees₂) q₂ D₂ r₂}
    (h₁ : Ops.MultiZeroOne H₁) (h₂ : Ops.MultiZeroOne H₂) :
    Ops.MultiZeroOne (Ops.multiHeralded_prod H₁ H₂) :=
  Ops.multiHeralded_prod_zeroOne h₁ h₂

theorem lemma3_ops_shrink_01 {N : Net} {q q' : Fin N.a → ℕ} {D r : ℕ}
    (hq : ∀ i, q' i ≤ q i) (hcov : ∀ i, (N.sees i).Nonempty)
    {H : Ops.MultiHeralded N q D r} (h01 : Ops.MultiZeroOne H) :
    Ops.MultiZeroOne (Ops.multiHeralded_shrink hq hcov H) :=
  Ops.multiHeralded_shrink_zeroOne hq hcov h01

theorem lemma3_ops_pad_01 {N : Net} {q : Fin N.a → ℕ} {D D' r r' : ℕ}
    (hD : D ≤ D') (hr : r ≤ r') (hnv : 0 < N.nv)
    {H : Ops.MultiHeralded N q D r} (h01 : Ops.MultiZeroOne H) :
    Ops.MultiZeroOne (Ops.multiHeralded_pad hD hr hnv H) :=
  Ops.multiHeralded_pad_zeroOne hD hr hnv h01

theorem lemma3_ops_forget_01 {N : Net} {q : Fin N.a → ℕ} {D r : ℕ}
    (i₀ : Fin N.a) (v₀ : Fin N.nv) (hv₀ : v₀ ∈ N.sees i₀)
    (hne : ((N.sees i₀).erase v₀).Nonempty)
    {H : Ops.MultiHeralded N q D r} (h01 : Ops.MultiZeroOne H) (hamo : Ops.AtMostOneOutput H) :
    Ops.MultiZeroOne (Ops.multiHeralded_forget i₀ v₀ hv₀ hne H) :=
  Ops.multiHeralded_forget_zeroOne i₀ v₀ hv₀ hne h01 hamo

theorem lemma3_ops_regroup_01 {N : Net} {a' : ℕ} {sees' : Fin a' → Finset (Fin N.nv)}
    {q : Fin N.a → ℕ} {q' : Fin a' → ℕ} {D r : ℕ}
    (eOut : ∀ v : Fin N.nv, Ops.MultiOut (Ops.netWithDemands N a' sees') q' v ≃ Ops.MultiOut N q v)
    (hcons : ∀ x : (∀ v, Ops.MultiOut (Ops.netWithDemands N a' sees') q' v),
      Ops.MultiConsistent (Ops.netWithDemands N a' sees') q' x ↔
      Ops.MultiConsistent N q (fun v => eOut v (x v)))
    {H : Ops.MultiHeralded N q D r} (h01 : Ops.MultiZeroOne H) :
    Ops.MultiZeroOne (Ops.multiHeralded_regroup eOut hcons H) :=
  Ops.multiHeralded_regroup_zeroOne eOut hcons h01

/-! ### Standard-axiom guard across every exported paper declaration -/

open Lean in
run_cmd do
  for result in #[
      -- Lemma 1 (lem:gibbs)
      ``lemma1_gibbs_markov,
      -- Theorem 1 (thm:k23)
      ``theorem1_k23_converse,
      ``theorem1_k23_rate,
      -- Proposition 2 (prop:qm)
      ``proposition2_qm_converse,
      ``proposition2_qm_rate,
      -- Proposition 3 (prop:qmlp)
      ``proposition3_qm_exact_limit,
      -- Proposition 4 (prop:nd)
      ``proposition4_unambiguous_equiv,
      ``proposition4_const_ambiguity,
      ``proposition4_nondet_k23,
      ``proposition4_nondet_qm,
      -- Lemma 2 (lem:bethe)
      ``lemma2_coset_bethe,
      ``lemma2_causal_local_dec,
      ``lemma2_causal_bethe,
      -- Proposition 5 (prop:gap)
      ``proposition5_bethe_gap_k23,
      ``proposition5_bethe_gap_qm,
      ``proposition5_bethe_gap_hm,
      -- Theorem 2 (thm:coset)
      ``theorem2_coset_k23,
      ``theorem2_coset_qm,
      ``theorem2_coset_hm,
      ``theorem2_causal_k23,
      ``theorem2_causal_qm,
      ``theorem2_causal_hm,
      ``theorem2_coset_rate_k23,
      ``theorem2_coset_rate_qm,
      ``theorem2_coset_rate_hm,
      -- Proposition 6 (prop:trianglecoset)
      ``proposition6_triangle_coset,
      ``proposition6_triangle_causal,
      ``proposition6_triangle_coset_rate,
      ``proposition6_triangle_coset_achievable,
      -- Corollary 1 (cor:linnd)
      ``corollary1_linear_nondet_const_coset,
      ``corollary1_linear_nondet_k23,
      ``corollary1_linear_nondet_qm,
      ``corollary1_linear_nondet_hm,
      ``corollary1_linear_nondet_tri,
      -- Theorem 3 (thm:hm)
      ``theorem3_hm_block,
      ``theorem3_hm_achievable,
      ``theorem3_hm_converse_rate,
      ``theorem3_hm_exact_rate,
      -- Theorem 4 (thm:qm)
      ``theorem4_qm_block,
      ``theorem4_qm_exact_rate,
      -- Theorem 5 (thm:signed)
      ``theorem5_signed_qm,
      -- Proposition 7 (prop:signedk23)
      ``proposition7_signed_k23,
      -- Proposition 8 (prop:triangle)
      ``proposition8_triangle_block,
      ``proposition8_triangle_achievable,
      -- Lemma 3 (lem:ops, Appendix B)
      ``lemma3_ops_prod_01,
      ``lemma3_ops_shrink_01,
      ``lemma3_ops_pad_01,
      ``lemma3_ops_forget_01,
      ``lemma3_ops_regroup_01] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HeraldedNetworkCoding
