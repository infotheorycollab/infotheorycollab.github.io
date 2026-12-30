import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridPoisson
open Filter Topology
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

/-- A vanishing linear error is harmless if either limiting dissipation is strict. -/
theorem tree_drift {W X a b : ℕ → ℝ} {A B K : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B) (hab : 0 < A ∨ 0 < B)
    (hb' : ∀ n, 0 ≤ b n) (hK : 0 < K)
    (hw : ∀ n, 0 ≤ W n) (hx : ∀ n, 0 ≤ X n) (h : ∀ n, W n ≤ K * X n)
    (hd : ∀ n, W (n+1) ≤ W n - (a n + b n * X n) * X n) :
    Tendsto W atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall (fun n => hr.trans_le (hw n)), ?_⟩
  intro ε he
  let u := ε / (K + 1)
  have hu : 0 < u := by unfold u; positivity
  have heq : (K+1)*u = ε := by unfold u; field_simp
  let δ := (A + B*u)/2
  have hδ : 0 < δ := by
    unfold δ
    rcases hab with h1|h1 <;> positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((ha.eventually (lt_mem_nhds (show -1 < A by linarith))).and
      ((ha.add (hb.mul_const u)).eventually (lt_mem_nhds (show δ < A+B*u by unfold δ at *; linarith))))
  have step (n : ℕ) (hn : N ≤ n) :
      W (n+1) < ε ∨ W (n+1) ≤ W n - δ*u := by
    obtain ⟨ha',hb''⟩ := hN n hn
    change δ < a n + b n * u at hb''
    by_cases hh : X n < u
    · left
      have h1 : -1 ≤ a n + b n * X n := ha'.le.trans (le_add_of_nonneg_right
        (mul_nonneg (hb' n) (hx n)))
      linarith [hd n,h n,mul_le_mul_of_nonneg_right h1 (hx n),
        mul_lt_mul_of_pos_left hh (by positivity : 0 < K+1)]
    · right
      have ht := le_of_not_gt hh
      have h1 : δ ≤ a n + b n * X n := by
        linarith [mul_le_mul_of_nonneg_left ht (hb' n)]
      exact (hd n).trans (sub_le_sub_left (mul_le_mul h1 ht hu.le
        (hδ.le.trans h1)) _)
  have small : ∃ n ≥ N, W n < ε := by
    by_contra! hbig
    have aux (k : ℕ) : W (N+k) ≤ W N - k*(δ*u) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hh := (step (N+k) (by omega)).resolve_left (not_lt_of_ge (hbig _ (by omega)))
        rw [← Nat.add_assoc, Nat.cast_succ]
        linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (W N/(δ*u))
    linarith [(div_lt_iff₀ (by positivity : 0 < δ*u)).mp hk, aux k, hw (N+k)]
  obtain ⟨n,hn,hs⟩ := small
  refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  induction m,hm using Nat.le_induction with
  | base => exact hs
  | succ m hm ih =>
    exact (step m (hn.trans hm)).elim id (fun h1 => by linarith [mul_pos hδ hu])


run_cmd do
  for result in #[``tree_drift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
