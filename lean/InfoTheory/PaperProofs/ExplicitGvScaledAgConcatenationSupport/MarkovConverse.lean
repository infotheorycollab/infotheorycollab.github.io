import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaTheorem
import Lean.Util.CollectAxioms

/-! Connect the finite Markov-chain witness to the uniform per-word premise. -/

open Filter Finset
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The nonzero-symbol weight moment is positive when at least one nonzero
inner symbol exists and the tilt lies in `(0, 1)`. -/
theorem nonzero_innerMoment_pos {k m : ℕ} {s : ℝ}
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) (a : Fin k → ZMod 2) (ha : a ≠ 0)
    (hs0 : 0 < s) (hs1 : s < 1) (hQ : 2 ≤ 2 ^ k) :
    0 < (((2 : ℝ) ^ k) * ZVal G s - 1) / (((2 : ℝ) ^ k) - 1) := by
  let wt := fun b : Fin k → ZMod 2 => (zParam s) ^ hammingWt (innerEncode G b)
  have hz : 0 < zParam s := div_pos (sub_pos.mpr hs1) (by positivity)
  have ha' : (univ.erase 0 : Finset (Fin k → ZMod 2)).Nonempty :=
    ⟨a, mem_erase.mpr ⟨ha, mem_univ _⟩⟩
  have hRest : 0 < ∑ b ∈ (univ.erase 0 : Finset (Fin k → ZMod 2)), wt b :=
    sum_pos (fun b _ => pow_pos hz _) ha'
  have hWt0 : wt 0 = 1 := by simp [wt, innerEncode, hammingWt_zero]
  have hSplit := sum_erase_add univ wt (mem_univ (0 : Fin k → ZMod 2))
  rw [hWt0] at hSplit
  have hQ' : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hQ
  unfold ZVal
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  change 0 < ((∑ b, wt b) - 1) / ((2 : ℝ) ^ k - 1)
  exact div_pos (by linarith only [hSplit, hRest]) (by linarith only [hQ'])

/-- An eventual uniform per-word moment upper bound imposes the strict
out-degree bound of Theorem 3(c). The chain and starting law are arbitrary. -/
theorem theorem3c_markov_uniform_rate
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k m d din : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (a : F) (ha : a ≠ 0) (hWeight : hammingWt (innerEncode G (iso a)) = din)
    {s ε C₀ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hC₀ : 0 < C₀)
    (π : {x : F // x ≠ 0} → ℝ) (hπ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (P : Matrix {x : F // x ≠ 0} {x : F // x ≠ 0} ℝ)
    (hnonneg : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, ∑ y, P x y = 1)
    (hdegree : ∀ x, (univ.filter (fun y => P x y ≠ 0)).card ≤ d)
    (hUniform :
      let Q := (Fintype.card F : ℝ)
      let M := (Q * ZVal G s - 1) / (Q - 1)
      ∀ᶠ n : ℕ in atTop, ∀ (hn : 1 ≤ n) (f : Fin n → {x : F // x ≠ 0}),
        (∑ α : Fin n → {x : F // x ≠ 0},
          (π (α ⟨0, hn⟩) * ∏ i : Fin (n - 1), P (α ⟨i.1, by omega⟩) (α ⟨i.1 + 1, by omega⟩)) *
            zParam s ^ concatWt (fun x => innerEncode G (iso x)) (fun i => (α i).1) (fun i => (f i).1)) ≤
          C₀ * ((2 : ℝ) ^ (ε * (m : ℝ)) * M) ^ n) :
    let Q := (Fintype.card F : ℝ)
    log2 (d : ℝ) / (m : ℝ) >
      log2 (1 + s) - ((din : ℝ) / (m : ℝ)) * log2 ((1 + s) / (1 - s)) -
        log2 ((Q / (Q - 1)) * (1 + EsVal G s)) / (m : ℝ) - ε := by
  have hQnat : Fintype.card F = 2 ^ k := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQreal : (Fintype.card F : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hQnat
  have hQ : 2 ≤ 2 ^ k := by rw [← hQnat]; exact Fintype.one_lt_card
  have hIso : iso a ≠ 0 := by
    intro ha0
    exact ha (iso.injective (ha0.trans iso.map_zero.symm))
  have hM := nonzero_innerMoment_pos G (iso a) hIso hs0 hs1 hQ
  dsimp only
  rw [hQreal]
  apply theorem3c_markov_converse_rate hm hd G hs0 hs1 hC₀ hQ hM
  dsimp only at hUniform
  filter_upwards [hUniform, eventually_ge_atTop 1] with n hBound hn
  obtain ⟨f, hf⟩ := theorem3c_markov_converse hn hd (fun x => innerEncode G (iso x)) a ha hWeight
    hs0 hs1 π hπ hπsum P hnonneg hrow hdegree
  rw [← hQreal]
  exact hf.trans (hBound hn f)

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``nonzero_innerMoment_pos, ``theorem3c_markov_uniform_rate] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
