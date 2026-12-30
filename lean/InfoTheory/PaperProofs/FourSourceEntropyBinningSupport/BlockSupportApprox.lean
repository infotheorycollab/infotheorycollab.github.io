import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RationalSourceSupport

/-! Executable lower approximations to the support by finite-block encoders. -/

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- Evaluate a single finite-block encoder's signed entropy score to rational precision. -/
def rationalBlockScoreAt {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j, Y j) → ℚ) (w : Fin 4 → ℚ) (n K : ℕ) (f : (Fin n → X) → Fin K) (ε : ℚ) : ℚ :=
  let pn := fun z : Fin n → X × (∀ j, Y j) => ∏ i, p (z i)
  let τ := ε / (1 + ∑ j, |w j|)
  let msg := fun z : Fin n → X × (∀ j, Y j) => f (fun i => (z i).1)
  let v : Fin 4 → ℚ := Fin.cases
    (rationalMappedCondEntropyAt pn (fun z => (fun i => (z i).1, msg z)) τ / (n : ℚ))
    (fun j => rationalMappedCondEntropyAt pn (fun z => (fun i => (z i).2 j, msg z)) τ / (n : ℚ))
  ∑ j, w j * v j

theorem rationalBlockScoreAt_error {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ z, (p z : ℝ) = P.pmf z) (w : Fin 4 → ℚ) {n K : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → X) → Fin K) {ε : ℚ} (hε : 0 < ε) :
    |(rationalBlockScoreAt p w n K f ε : ℝ) - dot (fun j => (w j : ℝ)) (kSourceTuple P n K f)| ≤ (ε : ℝ) := by
  let pn := fun z : Fin n → X × (∀ j, Y j) => ∏ i, p (z i)
  let C : ℚ := ∑ j, |w j|
  let τ := ε / (1 + C)
  let msg := fun z : Fin n → X × (∀ j, Y j) => f (fun i => (z i).1)
  let v : Fin 4 → ℚ := Fin.cases
    (rationalMappedCondEntropyAt pn (fun z => (fun i => (z i).1, msg z)) τ / (n : ℚ))
    (fun j => rationalMappedCondEntropyAt pn (fun z => (fun i => (z i).2 j, msg z)) τ / (n : ℚ))
  have hpn (z : Fin n → X × (∀ j, Y j)) : (pn z : ℝ) = (prodDist P n).pmf z := by
    simp only [pn, Rat.cast_prod, hp, prodDist]
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hτ : 0 < τ := div_pos hε (by linarith)
  have hτR : 0 ≤ (τ : ℝ) := by exact_mod_cast hτ.le
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hCoord (j : Fin 4) : |(v j : ℝ) - kSourceTuple P n K f j| ≤ (τ : ℝ) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · have hh := rationalMappedCondEntropyAt_error (prodDist P n) hpn
        (fun z => (fun i => (z i).1, msg z)) hτ
      simp only [v, Fin.cases_zero, Rat.cast_div, Rat.cast_natCast, kSourceTuple]
      rw [← sub_div, abs_div, abs_of_pos hn0]
      exact (div_le_div_of_nonneg_right hh hn0.le).trans (div_le_self hτR hnR)
    · have hh := rationalMappedCondEntropyAt_error (prodDist P n) hpn
        (fun z => (fun j => (z j).2 i, msg z)) hτ
      simp only [v, Fin.cases_succ, Rat.cast_div, Rat.cast_natCast, kSourceTuple]
      rw [← sub_div, abs_div, abs_of_pos hn0]
      exact (div_le_div_of_nonneg_right hh hn0.le).trans (div_le_self hτR hnR)
  have hPrecision : (∑ j : Fin 4, |(w j : ℝ)|) * (τ : ℝ) ≤ (ε : ℝ) := by
    have h : C * τ ≤ ε := by
      calc C * τ ≤ (1 + C) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.le
        _ = ε := by dsimp only [τ]; field_simp [show (1 + C : ℚ) ≠ 0 by positivity]
    have hR : ((C * τ : ℚ) : ℝ) ≤ (ε : ℝ) := by exact_mod_cast h
    simpa only [C, Rat.cast_mul, Rat.cast_sum, Rat.cast_abs] using hR
  change |((∑ j, w j * v j : ℚ) : ℝ) - dot (fun j => (w j : ℝ)) (kSourceTuple P n K f)| ≤ _
  simp only [Rat.cast_sum, Rat.cast_mul, dot, ← Finset.sum_sub_distrib, ← mul_sub]
  calc _ ≤ ∑ j : Fin 4, |(w j : ℝ) * ((v j : ℝ) - kSourceTuple P n K f j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 4, |(w j : ℝ)| * (τ : ℝ) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hCoord j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact hPrecision

/-- The finite-block entropy scores approach the support from below. -/
theorem exists_block_score_close {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) (w : Fin 4 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n K : ℕ, ∃ f : (Fin n → X) → Fin K, 1 ≤ n ∧ 1 ≤ K ∧
      kSourceSupport P w - ε < dot w (kSourceTuple P n K f) := by
  by_contra! h
  let S : Set (Fin 4 → ℝ) := { v | dot w v ≤ kSourceSupport P w - ε }
  have hclosed : IsClosed S := isClosed_le (by unfold dot; fun_prop) continuous_const
  have hfinite : kSourceSet P ⊆ S := by
    rintro _ ⟨n, K, f, hn, hK, rfl⟩
    exact h n K f hn hK
  have hlim : kSourceRegion P ⊆ S := closure_minimal hfinite hclosed
  have hle := (kSourceSupport_le_iff P w (kSourceSupport P w - ε)).mpr hlim
  linarith

private abbrev BlockSearchNode (X : Type) (N : ℕ) :=
  Σ i : Fin (N + 1), Σ j : Fin (N + 1), (Fin (i.val + 1) → X) → Fin (j.val + 1)

private theorem blockSearchNonempty (X : Type) [Fintype X] [DecidableEq X] (N : ℕ) :
    (Finset.univ : Finset (BlockSearchNode X N)).Nonempty :=
  ⟨⟨0, 0, fun _ => 0⟩, Finset.mem_univ _⟩

/-- A certified lower bound obtained from all encoders with length and range size at most
    `N + 1`. The finite search uses rational arithmetic only. -/
def rationalBlockLower {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p : X × (∀ j, Y j) → ℚ) (w : Fin 4 → ℚ) (N : ℕ) : ℚ :=
  let ε := 1 / ((N : ℚ) + 1)
  Finset.univ.sup' (blockSearchNonempty X N) fun node : BlockSearchNode X N =>
    rationalBlockScoreAt p w (node.1.val + 1) (node.2.1.val + 1) node.2.2 ε - ε

theorem rationalBlockLower_le {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ z, (p z : ℝ) = P.pmf z) (w : Fin 4 → ℚ) (N : ℕ) :
    (rationalBlockLower p w N : ℝ) ≤ kSourceSupport P (fun j => (w j : ℝ)) := by
  let ε : ℚ := 1 / ((N : ℚ) + 1)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  unfold rationalBlockLower
  rw [Finset.apply_sup'_eq_sup'_comp (blockSearchNonempty X N) (fun q : ℚ => (q : ℝ)) Rat.cast_max,
    Finset.sup'_le_iff]
  intro node _
  let n := node.1.val + 1
  let K := node.2.1.val + 1
  let f := node.2.2
  change ((rationalBlockScoreAt p w n K f ε - ε : ℚ) : ℝ) ≤ kSourceSupport P _
  have hh := rationalBlockScoreAt_error P hp w (Nat.succ_le_succ (Nat.zero_le node.1.val)) f hε
  have hv : kSourceTuple P n K f ∈ kSourceRegion P := subset_closure
    ⟨n, K, f, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (Nat.zero_le _), rfl⟩
  rw [Rat.cast_sub]
  linarith [(abs_le.mp hh).2, dot_le_kSourceSupport P (fun j => (w j : ℝ)) hv]

/-- The finite rational lower bounds converge to the support. -/
theorem rationalBlockLower_tendsto {X : Type} {Y : Fin 3 → Type} [Fintype X] [DecidableEq X]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (P : ProbDist (X × (∀ j, Y j))) {p : X × (∀ j, Y j) → ℚ}
    (hp : ∀ z, (p z : ℝ) = P.pmf z) (w : Fin 4 → ℚ) :
    Tendsto (fun N => (rationalBlockLower p w N : ℝ)) atTop (𝓝 (kSourceSupport P (fun j => (w j : ℝ)))) := by
  let W : Fin 4 → ℝ := fun j => (w j : ℝ)
  let s := kSourceSupport P W
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun N => (rationalBlockLower_le P hp w N).trans_lt ha⟩
  obtain ⟨n, K, f, hn, hK, hscore⟩ := exists_block_score_close P W
    (ε := (s - a) / 2) (by dsimp only [s] at *; linarith)
  cases n with
  | zero => omega
  | succ n =>
    cases K with
    | zero => omega
    | succ K =>
      obtain ⟨M, hM⟩ := exists_nat_gt (4 / (s - a))
      refine eventually_atTop.mpr ⟨max M (max n K), fun N hN => ?_⟩
      have hnN : n ≤ N := ((le_max_left _ _).trans (le_max_right M _)).trans hN
      have hKN : K ≤ N := ((le_max_right _ _).trans (le_max_right M _)).trans hN
      let node : BlockSearchNode X N := ⟨⟨n, Nat.lt_succ_of_le hnN⟩, ⟨K, Nat.lt_succ_of_le hKN⟩, f⟩
      let εN : ℚ := 1 / ((N : ℚ) + 1)
      have hεN : 0 < εN := by dsimp only [εN]; positivity
      have hprecision : 2 * (εN : ℝ) < (s - a) / 2 := by
        have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left M _).trans hN
        have hsa : 0 < s - a := sub_pos.mpr ha
        have hprod := (div_lt_iff₀ hsa).mp (hM.trans_le hMN)
        simp only [εN, Rat.cast_one, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
        rw [mul_one_div, div_lt_iff₀ (by positivity : 0 < (N : ℝ) + 1)]
        nlinarith
      have hnode : ((rationalBlockScoreAt p w (n + 1) (K + 1) f εN - εN : ℚ) : ℝ) ≤
          (rationalBlockLower p w N : ℝ) := by
        exact_mod_cast Finset.le_sup' (s := (Finset.univ : Finset (BlockSearchNode X N)))
          (fun it => rationalBlockScoreAt p w (it.1.val + 1) (it.2.1.val + 1) it.2.2 εN - εN)
          (Finset.mem_univ node)
      have herr := rationalBlockScoreAt_error P hp w hn f hεN
      rw [Rat.cast_sub] at hnode
      linarith [(abs_le.mp herr).1]

open Lean in
run_cmd do
  for decl in [``rationalBlockScoreAt_error, ``exists_block_score_close,
      ``rationalBlockLower_le, ``rationalBlockLower_tendsto] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
