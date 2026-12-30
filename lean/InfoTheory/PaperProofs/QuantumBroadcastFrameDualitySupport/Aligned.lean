import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BinaryWitness

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral TwoBasis
open scoped Classical Matrix ComplexConjugate
variable {d : ℕ} [NeZero d] (a : Bases (Fin 2) d)

def matched (π : Equiv.Perm (Fin d)) (i : Fin 2) : Equiv.Perm (Fin d) :=
  if i = 0 then Equiv.refl _ else π

def aligned (π : Equiv.Perm (Fin d)) (z : Fin 2 × Fin d) : Fin 2 × Fin d :=
  (z.1,matched π z.1 z.2)

def Match (π : Equiv.Perm (Fin d)) (μ : ℝ) :=
  ∀ j, conj (((a.A 0)ᴴ * a.A 1) j (π j)) * (((a.A 0)ᴴ * a.A 1) j (π j)) = (μ:ℂ)

lemma uniform_product :
    (ProbDist.uniform (α:=Fin 2)).prod (ProbDist.uniform (α:=Fin d)) =
      ProbDist.uniform := by
  have he (p q : ProbDist (Fin 2 × Fin d)) (hp : p.pmf = q.pmf) : p=q := by
    cases p; cases q; congr
  apply he
  funext i
  simp [ProbDist.uniform,ProbDist.prod,Fintype.card_prod,mul_comm]

lemma aligned_output (π : Equiv.Perm (Fin d)) :
    S ProbDist.uniform (second a.channel (aligned π)) = log2 d := by
  rw [← a.output,entropy_wire,entropy_wire]
  suffices h : average ProbDist.uniform (fun x : Fin 2 × Fin d =>
      (a.state x.1 (matched π x.1 x.2)).mat) =
      average ProbDist.uniform (fun x : Fin 2 × Fin d => (a.state x.1 x.2).mat) from
    congrArg bits h
  rw [uniform_pair,uniform_pair]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp (matched π i)
    (fun j => (a.state i j).mat)

lemma aligned_cond {π : Equiv.Perm (Fin d)} {μ : ℝ} (h : a.Match π μ)
    (hm : μ ∈ Icc (0:ℝ) 1) (ht : UniformFlag (Fin 2) (Fin d)) :
    cond ProbDist.uniform (second a.channel (aligned π)) (label Prod.snd) =
      g μ / Real.log 2 := by
  rw [← uniform_product,ht]
  have hf (j : Fin d) :
      S ProbDist.uniform ((second a.channel (aligned π)).pull (fun i => (i,j))) =
        g μ / Real.log 2 := by
    let f (i : Fin 2) := matched π i j
    have hv : (family a.channel).Pure a.vec := fun _ _ _ _ => rfl
    have hc : Family.cross a.vec f = (μ:ℂ) := by
      rw [a.cross_eq]
      simpa [f,matched] using h j
    have hp : (ProbDist.uniform (α:=Fin 2)).pmf = coin (1/2) := by
      funext i
      fin_cases i <;> norm_num [ProbDist.uniform,coin]
    rw [entropy_wire]
    change bits (((family a.channel).choose f).state (ProbDist.uniform (α:=Fin 2)).pmf) = _
    rw [hp,Family.state_columns _ hv,bits,binary_entropy _ (Family.unit_columns _ hv _) hc
      (by constructor <;> norm_num) hm,show 1-4*(1-μ)*(1/2:ℝ)*(1-1/2) = μ by ring,neg_neg]
  simp only [hf,← Finset.sum_mul,ProbDist.sum_one,one_mul]

theorem aligned_marton {π : Equiv.Perm (Fin d)} {μ : ℝ} (h : a.Match π μ)
    (hm : μ ∈ Icc (0:ℝ) 1) (ht : UniformFlag (Fin 2) (Fin d))
    (c : CodingLaws a.channel) (k : ProductRegisters (ProbDist.uniform (α:=Fin 2 × Fin d)))
    (k' : ProductRegisters (ProbDist.uniform (α:=Fin 2))) :
    log2 d + (Real.log 2 - g μ) / Real.log 2 ∈ sums (marton a.channel) := by
  let u : Wire (Fin 2 × Fin d) := label Prod.fst
  let v : Wire (Fin 2 × Fin d) := label Prod.snd
  let b := second a.channel (aligned π)
  have hi : info ProbDist.uniform u v = 0 := by
    rw [← uniform_product]
    exact k'.independent (Fin d) (label id)
  have hu : Register u := Register.basic _
  have he : S ProbDist.uniform u = 1 := by
    rw [label_entropy]
    have hp : (ProbDist.fst (ProbDist.uniform (α:=Fin 2 × Fin d))).pmf = coin (1/2) := by
      funext i
      have hd : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
      fin_cases i <;> simp [ProbDist.fst,ProbDist.uniform,coin] <;> field_simp <;> ring
    rw [hp,Family.coin_energy,neg_neg,one_div,Real.binEntropy_two_inv,
      div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  refine ⟨_,subset_closure ⟨_,_,ProbDist.uniform,aligned π,u,v,empty _,hu,Register.basic _,
    Register.basic _,trivial_common _ (c.entropy _ _) k u v b hu hi⟩,?_⟩
  change S ProbDist.uniform u + info ProbDist.uniform v b = _
  unfold info b v
  rw [he,a.aligned_output,a.aligned_cond h hm ht,sub_div,
    div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
  ring

open Lean in
run_cmd do
  for n in #[``aligned_output, ``aligned_cond, ``aligned_marton] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
