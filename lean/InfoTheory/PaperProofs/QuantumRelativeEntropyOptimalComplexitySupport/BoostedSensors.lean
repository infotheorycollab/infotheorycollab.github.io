import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Four
/-! Finite adaptive experiments in the single-state purified-query model. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Classical
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
open LinearizationAlg Lobatto Batch
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
variable {r : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {j : Fin r × E} {V : Mat r} {k n m : ℕ} {γ : ℝ}

abbrev Event (r : ℕ) := DensityMatrix r → Prop
abbrev Strategy (j : Fin r × E) := Oracle r E j → Event r → ℝ
abbrev experiments (j : Fin r × E) := index r → Ticket (Oracle r E j)
abbrev Outcomes (a : experiments j) (k : ℕ) := ∀ i, Runs k (a i)
def chance (a : experiments j) (u : Oracle r E j) (y : Outcomes a k) :=
  ∏ i, Batch.prob (a i) u (y i)
def data (a : experiments j) (y : Outcomes a k) : index r → ℝ :=
  fun i => med (a i) (y i)

/-- Every branch runs independent physical tickets, each repeated
2k+1 times, then uses the measured classical transcript to select a
bounded continuation. Leaves report a fixed density matrix. -/
inductive Adaptive (j : Fin r × E) : ℕ → Strategy j → Prop
  | done (σ : DensityMatrix r) : Adaptive j 0 (fun _ A => if A σ then 1 else 0)
  | node {b q k : ℕ} (a : experiments j) (F : Outcomes a k → Strategy j)
      (h : ∀ i, Calls (a i)) (hc : ∀ i, (a i).cost ≤ b)
      (hp : ∀ i u y, 0 ≤ (a i).pmf u y) (hn : ∀ i u, ∑ y, (a i).pmf u y=1)
      (hf : ∀ y, Adaptive j q (F y)) :
      Adaptive j (4*r^2*(2*k+1)*b+q) (fun u A => ∑ y, chance a u y * F y u A)

lemma adaptive_nonneg {F : Strategy j} (h : Adaptive j n F) (u : Oracle r E j) (A : Event r) :
    0 ≤ F u A := by
  induction h with
  | done σ => dsimp;split <;> norm_num
  | node a F h hc hp hn hf ih =>
    exact sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun i _ =>
      prod_nonneg fun l _ => hp i u _) (ih y)

lemma hit {P : Effect r} (T : EffectTrial j P γ m) (u : Oracle r E j)
    (hk : 9*log (4*((n:ℝ)+3)) ≤ k) :
    1-1/(4*((n:ℝ)+3)) ≤ ∑ y : Runs k T.ticket,
      if RankTwo.good (InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob u.state P) γ (med T.ticket y) then Batch.prob T.ticket u y else 0 := by
  let a := InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob u.state P
  let δ := γ*√a+γ^2
  have ht := T.hit u
  have hf : (∑ i, if δ < |T.ticket.read i-a| then T.ticket.pmf u i else 0) ≤ 1/3 := by
    have he (i) : (if δ < |T.ticket.read i-a| then T.ticket.pmf u i else 0) =
        T.ticket.pmf u i - (if RankTwo.good (InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob u.state P) γ (T.ticket.read i)
          then T.ticket.pmf u i else 0) := by
      unfold δ a RankTwo.good
      split_ifs <;> first | ring1 | linarith
    simp_rw [he]
    rw [sum_sub_distrib,T.norm]
    linarith
  have hm := median_failure _ _ (T.pos u) (T.norm u) hf hk
  have hn : ∑ y : Runs k T.ticket, Batch.prob T.ticket u y=1 := by
    unfold Batch.prob
    rw [← Fintype.prod_sum];simp [T.norm]
  have he (y : Runs k T.ticket) :
      (if RankTwo.good (InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob u.state P) γ (med T.ticket y) then Batch.prob T.ticket u y else 0) =
        Batch.prob T.ticket u y - (if δ < |med T.ticket y-a| then Batch.prob T.ticket u y else 0) := by
    unfold δ a RankTwo.good
    split_ifs <;> first | ring1 | linarith
  simp_rw [he]
  rw [sum_sub_distrib,hn]
  exact sub_le_sub_left hm _

def valid (hv : Vᴴ*V=1) (a : experiments j) (γ : ℝ) (u : Oracle r E j) (y : Outcomes a k) :=
  ∀ i, RankTwo.good (InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob u.state (sensors hv i)) γ (data a y i)

lemma boost (hv : Vᴴ*V=1) (T : ∀ P, EffectTrial j P γ m) (u : Oracle r E j)
    (hk : 9*log (4*((n:ℝ)+3)) ≤ k) :
    let a : experiments j := fun i => (T (sensors hv i)).ticket
    1-(4*r^2:ℝ)*(1/(4*((n:ℝ)+3))) ≤ ∑ y : Outcomes a k,
      if valid hv a γ u y then chance a u y else 0 := by
  intro a
  have hd : 1/(4*((n:ℝ)+3)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : (Fintype.card (index r):ℝ)=4*r^2 := by simp [index];ring
  rw [← hc]
  exact product_success (fun i y => Batch.prob (a i) u y)
    (fun i y => prod_nonneg fun l _ => (T _).pos u _)
    (fun i y => RankTwo.good (InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob u.state (sensors hv i)) γ (med (a i) y))
    (valid hv a γ u) (fun _ h => h) (by positivity) hd (fun i => hit (T _) u hk)

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
