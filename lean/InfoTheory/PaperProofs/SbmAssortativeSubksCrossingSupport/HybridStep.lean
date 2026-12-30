import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridPath
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.HybridDrift

open Filter Topology Set MeasureTheory
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

variable {q : ℕ} {d c p t : ℝ} {μ ν : Measure (Posterior q)}

def combineBranch (ν : Measure (Posterior q)) (k : ℕ) :=
  (List.replicate k ν).foldl jointLaw (jointLaw ν ν)

lemma combineBranch_le [IsProbabilityMeasure ν] (hq : 2 ≤ q)
    (hn : UniformMean ν) (hs : ColorSymmetric ν)
    (hc : 0 ≤ c) (hcap : c ≤ cSym q) (k : ℕ) :
    hybridInfo c (combineBranch ν k) ≤
      ((k:ℝ)+2) * hybridInfo c ν - 4 * (alphaKL q/(q-1) - c/2) * (chiInfo ν)^2 := by
  have := isProbabilityMeasure_jointLaw (by omega) hn hn
  have h := hybrid_subadd hq (uniformMean_jointLaw (by omega) hn hn) hc hcap
    (List.replicate k ν) (by
      intro r hr
      have he := (List.mem_replicate.mp hr).2
      subst r
      exact ⟨inferInstance,hn,hs⟩)
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul] at h
  unfold combineBranch
  linarith [hybrid_deficit hq hn hn hs hc]

lemma combineBranch_prob [IsProbabilityMeasure ν] (hq : 2 ≤ q)
    (hn : UniformMean ν) (k : ℕ) : IsProbabilityMeasure (combineBranch ν k) := by
  have a (j : ℕ) : IsProbabilityMeasure (combineBranch ν j) ∧ UniformMean (combineBranch ν j) := by
    induction j with
    | zero => exact ⟨isProbabilityMeasure_jointLaw (by omega) hn hn,
        uniformMean_jointLaw (by omega) hn hn⟩
    | succ j ih =>
      have e : combineBranch ν (j+1) = jointLaw (combineBranch ν j) ν := by
        unfold combineBranch
        rw [List.replicate_succ', List.foldl_append]; rfl
      rw [e]
      have := ih.1
      exact ⟨isProbabilityMeasure_jointLaw (by omega) ih.2 hn,
        uniformMean_jointLaw (by omega) ih.2 hn⟩
  exact (a k).1

/-- A level posterior conditional on a nonempty level, and its pushforward
by one Potts edge. The laws include the observed random geometry. -/
structure Broadcast (q : ℕ) (d t : ℝ) where
  level : ℕ → Measure (Posterior q)
  branch : ℕ → Measure (Posterior q)
  prob : ∀ n, IsProbabilityMeasure (level n)
  branchProb : ∀ n, IsProbabilityMeasure (branch n)
  uniform : ∀ n, UniformMean (branch n)
  symm : ∀ n, ColorSymmetric (branch n)
  edge : ∀ n (f : Posterior q → ℝ), Continuous f →
    ∀ (hq : 3 ≤ q) (ht : t ∈ domain q),
      (∫ P, f P ∂branch n) = ∫ P, f (treeEdge hq ht P) ∂level n
  /-- Poisson thinning. Only children reaching level n contribute a spin.
  The unary contribution is separated from those with k+2 live children. -/
  update : ∀ n (f : Posterior q → ℝ), Continuous f →
    HasSum (fun k => pois (live d n) (k+2) *
      ∫ P, f P ∂combineBranch (branch n) k)
      (live d (n+1)/d * (∫ P, f P ∂level (n+1)) -
        pois (live d n) 1 * (∫ P, f P ∂branch n))

attribute [instance] Broadcast.prob Broadcast.branchProb

def treeLoss (q : ℕ) (c : ℝ) := 4 * (alphaKL q/(q-1) - c/2)
def branchMass (m : ℝ) := 1 - Real.exp (-m) * (1+m)
def treeValue (B : Broadcast q d t) (c p : ℝ) (n : ℕ) :=
  live d n * ∫ P, pathCost c p t P ∂B.level n

lemma tree_upper (hq : 3 ≤ q) (hc : 0 ≤ c) (_hcap : c ≤ cSym q) (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ domain q) (ht1 : t < 1) (hne : t ≠ 0) (edge : 0 < t → Edge q c)
    (μ : Measure (Posterior q)) [IsProbabilityMeasure μ] :
    (∫ P, pathCost c p t P ∂μ) ≤ maxR q c p t * hybridInfo c μ := by
  rw [← integral_hybrid (by omega : 2 ≤ q), ← integral_const_mul]
  exact integral_mono (hybrid_int (pathCost_cont hq hp ht c))
    (hybrid_int (continuous_const.fun_mul (continuous_tree_hybrid (by omega : 2 ≤ q) c)))
    (tree_cost_bound hq hc hp ht ht1 hne edge)

set_option maxHeartbeats 1300000 in
lemma tree_update (hq : 3 ≤ q) (hd : 1 < d) (hc : 0 ≤ c) (hcap : c ≤ cSym q)
    (ht : t ∈ domain q) (ht1 : t < 1) (hne : t ≠ 0) (edge : 0 < t → Edge q c)
    (B : Broadcast q d t) (n : ℕ) :
    let G := maxR q c (pathProb d) t
    let J := hybridInfo c (B.branch n)
    let X := chiInfo (B.branch n)
    treeValue B c (pathProb d) (n+1) ≤ treeValue B c (pathProb d) n -
      (1 - (d - lost d (n+1))*G) * live d n * J -
      d * G * branchMass (live d n) * treeLoss q c * X^2 := by
  let p := pathProb d
  let G := maxR q c p t
  let m := live d n
  let J := hybridInfo c (B.branch n)
  let X := chiInfo (B.branch n)
  let T := pathCost (q := q) c p t
  have d0 : 0 < d := by linarith
  have h₂ : 2 ≤ q := by omega
  have hp := pathProb_mem hd
  have hG : 0 < G := maxR_pos_tree hq hc hp ht hne
  have hm : 0 < m := live_pos hd n
  have hT : Continuous T := pathCost_cont hq hp ht c
  have hh := B.update n T hT
  have hS := (((pois_weight m).mul_right J).sub ((pois_mass m).mul_right
    (treeLoss q c * X^2))).mul_left G
  have hu := hasSum_le (fun k => by
    have := combineBranch_prob h₂ (B.uniform n) k
    have ha := tree_upper hq hc hcap hp ht ht1 hne edge (combineBranch (B.branch n) k)
    have hb := combineBranch_le h₂ (B.uniform n) (B.symm n) hc hcap k
    have hu := mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hb hG.le))
      (pois_nonneg hm.le (k+2))
    exact hu.trans_eq (by unfold treeLoss; dsimp [G,J,X,m]; ring)) hh hS
  have he : (∫ P, T P ∂B.level n) = J + p * (∫ P, T P ∂B.branch n) := by
    rw [B.edge n T hT hq ht, show J = _ from (integral_hybrid h₂ c (B.branch n)).symm,
      B.edge n _ (continuous_tree_hybrid h₂ c) hq ht, ← integral_const_mul,
      ← integral_add (f := fun P => hybrid c (treeEdge hq ht P).val) (g := fun P => p * T (treeEdge hq ht P)) (hybrid_int ((continuous_tree_hybrid h₂ c).comp (treeEdge_cont hq ht)))
        (hybrid_int (continuous_const.fun_mul (hT.comp (treeEdge_cont hq ht))))]
    exact integral_congr_ae (Eventually.of_forall fun P => pathCost_step hq hp ht c P)
  have hn : lost d (n+1) = d * Real.exp (-m) := by rw [lost]; simp [m,live]
  have hl := mul_le_mul_of_nonneg_right (lost_le hd (n+1))
    (mul_nonneg hm.le (show 0 ≤ ∫ P, T P ∂B.branch n from
      integral_nonneg (pathCost_nn hq hp.1.le ht hc)))
  have hd' := mul_le_mul_of_nonneg_left hu d0.le
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ d0.ne'] at hd'
  rw [hn] at hl
  dsimp only
  unfold treeValue
  change live d (n+1) * (∫ P, T P ∂B.level (n+1)) ≤
    m * (∫ P, T P ∂B.level n) - (1-(d-lost d (n+1))*G)*m*J -
      d*G*branchMass m*treeLoss q c*X^2
  rw [he,hn]
  simp only [pois, Nat.factorial_one, Nat.cast_one, pow_one, div_one] at hd'
  unfold branchMass
  dsimp only [m,p] at *
  linarith only [hd',hl]

lemma tree_chi (hq : 3 ≤ q) (ht : t ∈ domain q) (B : Broadcast q d t) (n : ℕ) :
    chiInfo (B.branch n) = t^2 * chiInfo (B.level n) := by
  have hx : Continuous (xs (q := q)) := (continuous_const.mul continuous_sqNorm).sub continuous_const
  have h (ν : Measure (Posterior q)) [IsProbabilityMeasure ν] :
      chiInfo ν = (∫ P, xs P ∂ν)/2 := by
    unfold xs
    rw [integral_sub (hybrid_int (continuous_const.fun_mul continuous_sqNorm)) (integrable_const _),
      integral_const_mul, integral_const]
    simp [chiInfo,twiceChi]
  rw [h,h,B.edge n _ hx hq ht]
  simp only [xs_edge, integral_const_mul, mul_div_assoc]

lemma tree_lower (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : p ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ domain q) (B : Broadcast q d t) (n : ℕ) :
    hybridInfo c (B.branch n) ≤ ∫ P, pathCost c p t P ∂B.level n := by
  have h₂ : 2 ≤ q := by omega
  rw [← integral_hybrid h₂, B.edge n _ (continuous_tree_hybrid h₂ c) hq ht]
  refine integral_mono (hybrid_int ((continuous_tree_hybrid h₂ c).comp (treeEdge_cont hq ht)))
    (hybrid_int (pathCost_cont hq hp ht c)) ?_
  intro P
  rw [pathCost_step hq hp ht c P]
  exact le_add_of_nonneg_right (mul_nonneg hp.1.le (pathCost_nn hq hp.1.le ht hc _))

lemma tree_J (hq : 2 ≤ q) (hc : 0 ≤ c) (μ : Measure (Posterior q)) [IsProbabilityMeasure μ] :
    2 * alphaKL q * chiInfo μ ≤ hybridInfo c μ ∧ hybridInfo c μ ≤ (2+c) * chiInfo μ := by
  have h := tree_kl_bounds hq μ
  have h' := mul_nonneg hc (chiInfo_nonneg hq μ)
  unfold hybridInfo chiInfo at *
  constructor <;> linarith [h.1,h.2]

end

run_cmd do
  for result in #[``combineBranch_le, ``combineBranch_prob, ``tree_upper, ``tree_lower, ``tree_update, ``tree_chi, ``tree_J] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
