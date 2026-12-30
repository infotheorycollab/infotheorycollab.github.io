import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BalancedGadgetSizes
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.GadgetBudget
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TripleGadgetCount
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ValuationPrefixes

/-! Actual valuation corrections in a prescribed outer prefix block. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

private theorem prefixedTriple_weight_fraction {L u v w k m : ℕ}
    (a : BitVector L) (h : L+(u+(v+(w+k))) = m)
    (huv : u ≤ v) (hvw : v ≤ w) (h₇ : m ≤ 7*u) :
    (rmWordWeight (prefixWord a (tripleGadgetWord u v w k)) : ℝ)/(2:ℝ)^m ≤
      3/(2:ℝ)^((m:ℝ)/7) := by
  have hh₁ : k+(u+v) ≤ m-u := by omega
  have hh₂ : k+(v+w) ≤ m-u := by omega
  have hh₃ : k+(w+u) ≤ m-u := by omega
  have hpow {i j : ℕ} (hij : i ≤ j) : (2:ℕ)^i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) hij
  have hweight : rmWordWeight (prefixWord a (tripleGadgetWord u v w k)) ≤ 3*2^(m-u) := by
    rw [prefixWord_weight]
    calc
      _ ≤ 2^k*(2^(u+v)+2^(v+w)+2^(w+u)) := tripleGadgetWord_weight_upper ..
      _ = 2^(k+(u+v))+2^(k+(v+w))+2^(k+(w+u)) := by
        simp only [pow_add,Nat.mul_add]
      _ ≤ _ := by
        have h₁ := hpow hh₁
        have h₂ := hpow hh₂
        have h₃ := hpow hh₃
        omega
  exact gadget_fraction_le_of_weight_le (by omega) h₇ hweight

private theorem exists_prefixed_valuation_gadget {L m r j : ℕ}
    (a : BitVector L) (hm : 100 ≤ m) (hr : 49*m ≤ 100*r) (hL : 100*L ≤ m)
    (hj₀ : 2 ≤ j) (hj₁ : j < m-r) :
    ∃ f : Word m, f ∈ reedMullerCode m r ∧
      (2^j ∣ rmWordWeight f ∧ ¬2^(j+1) ∣ rmWordWeight f) ∧
      (rmWordWeight f:ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7) ∧
      ∀ x, reservePrefix (show L ≤ m by omega) x ≠ a → f x = 0 := by
  obtain ⟨u,v,w,hm',h₇,huv,hvw,_,hu₃,hr'⟩ := valuation_block_sizes hm hr hL hj₀ hj₁
  have hj : j-2+2 = j := by omega
  have hjs : j-2+3 = j+1 := by omega
  subst m
  let g := tripleGadgetWord u v w (j-2)
  have hf := prefixedTripleGadget_mem_weight_valuation (k := j-2) (r := r-L) a
    hu₃ (hu₃.trans huv) (hu₃.trans (huv.trans hvw)) (by omega) (by omega) (by omega)
  refine ⟨prefixWord a g,?_,?_,prefixedTriple_weight_fraction a rfl huv hvw h₇,?_⟩
  · have he : r-L+L = r := by omega
    simpa only [he] using hf.1
  · simpa only [hj,hjs] using hf.2
  · intro x hx
    unfold prefixWord
    exact ite_eq_right hx

/-- All valuation-index corrections can be supported disjointly in one
chosen block, with uniform vanishing relative weight and exact divisibility. -/
theorem exists_valuation_gadget_family {t m r : ℕ} (a : BitVector t)
    (hm : 100 ≤ m) (hr : 49*m ≤ 100*r) (hL : 100*(t+Nat.clog 2 m) ≤ m) :
    ∃ g : ℕ → Word m,
      (∀ j ∈ Ico 2 (m-r), g j ∈ reedMullerCode m r) ∧
      (∀ j ∈ Ico 2 (m-r), 2^j ∣ rmWordWeight (g j) ∧ ¬2^(j+1) ∣ rmWordWeight (g j)) ∧
      (∀ j ∈ Ico 2 (m-r), (rmWordWeight (g j):ℝ)/(2:ℝ)^m ≤ 3/(2:ℝ)^((m:ℝ)/7)) ∧
      (∀ j ∈ Ico 2 (m-r), ∀ x, reservePrefix (show t ≤ m by omega) x ≠ a → g j x = 0) ∧
      (∀ j ∈ Ico 2 (m-r), ∀ k ∈ Ico 2 (m-r), j ≠ k → ∀ x, g j x = 0 ∨ g k x = 0) := by
  classical
  obtain ⟨e,he⟩ := valuationSubprefixes (m := m) a
  let I := Ico 2 (m-r)
  have index (j : I) : j.val < m := by
    have hj := (mem_Ico.1 j.property).2
    omega
  have build (j : I) := exists_prefixed_valuation_gadget (e ⟨j.val,index j⟩) hm hr hL
    (mem_Ico.1 j.property).1 (mem_Ico.1 j.property).2
  choose f hfC hfV hfW hfS using build
  let g (j : ℕ) : Word m := if hj : j ∈ I then f ⟨j,hj⟩ else 0
  have hg (j : ℕ) (hj : j ∈ I) : g j = f ⟨j,hj⟩ := dif_pos hj
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [hg j hj]
    exact hfC ⟨j,hj⟩
  · intro j hj
    rw [hg j hj]
    exact hfV ⟨j,hj⟩
  · intro j hj
    rw [hg j hj]
    exact hfW ⟨j,hj⟩
  · intro j hj x hx
    rw [hg j hj]
    apply hfS ⟨j,hj⟩ x
    intro hx'
    apply hx
    funext i
    have hi := congrFun hx' (Fin.castAdd (Nat.clog 2 m) i)
    exact hi.trans (he ⟨j,index ⟨j,hj⟩⟩ i)
  · intro j hj k hk hne x
    rw [hg j hj,hg k hk]
    by_cases heq : reservePrefix (show t+Nat.clog 2 m ≤ m by omega) x = e ⟨j,index ⟨j,hj⟩⟩
    · refine Or.inr (hfS ⟨k,hk⟩ x fun heq' => ?_)
      exact hne (congrArg Fin.val (e.injective (heq.symm.trans heq')))
    · exact Or.inl (hfS ⟨j,hj⟩ x heq)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``exists_valuation_gadget_family do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in valuation gadget family"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
