module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Marginals
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.PriorityFace

/-! Full stationary solution for the boundary case with Bernoulli first arrivals,
deterministic first service and zero second service in the interior. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.StationaryQueues

open Filter Topology

variable {a : ℝ} {ha : 0 < a} {ha' : a < 1} {B : ArrivalLaw}
  {C : TwoUserMprChannel} {p q : ℝ}
variable (L : StationaryQueues (bernoulliArrival a ha ha') B C p q)
  (h₁ : C.mu1 p q = 1) (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)

include L h₁ in
lemma deterministic_solo : C.nu1 p = 1 :=
  le_antisymm (nu1_le L.hp1 C) (h₁ ▸ C.mu1_le_nu1 L.hp1.1.le L.hp2.1.le)

lemma bern_above_one (a : ℝ) (ha : 0 < a) (ha' : a < 1) {k : ℕ} (hk : 1 ≤ k) :
    (bernoulliArrival a ha ha').above k = 0 := by
  trans ∑' _ : ℕ, (0:ℝ)
  swap
  · simp
  apply tsum_congr
  intro n
  split
  · simp [bernoulliArrival,show n ≠ 0 by omega,show n ≠ 1 by omega]
  · rfl

lemma bern_up (a : ℝ) (ha : 0 < a) (ha' : a < 1) (k : ℕ) : (bernoulliArrival a ha ha').up 1 k = 0 := by
  rw [ArrivalLaw.up,one_mul,← ArrivalLaw.above_succ]
  exact bern_above_one _ _ _ (by omega)

include h₁ h₂ h₃ in
lemma support {i : ℕ} (hi : 2 ≤ i) (j : ℕ) : L.mass (i,j) = 0 := by
  have hf := ArrivalLaw.single_flow (L.left_single h₂ h₃ (h₁ ▸ one_pos) (L.deterministic_solo h₁ |>.trans h₁.symm))
  rw [h₁] at hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have he := hf n
  rw [bern_above_one a ha ha' (by omega : 1 ≤ n)] at he
  simp only [bern_up,mul_zero,zero_mul,Finset.sum_const_zero,add_zero] at he
  have hd : 0 < (bernoulliArrival a ha ha').down 1 := by simp [ArrivalLaw.down,bernoulliArrival,ha']
  have hz := (mul_eq_zero.mp he).resolve_left hd.ne'
  have hu := (L.left_sum (n+1)).summable.le_tsum j (fun k _ => L.nonneg (n+1,k))
  rw [(L.left_sum _).tsum_eq,hz] at hu
  exact le_antisymm hu (L.nonneg _)

include h₁ h₂ h₃ in
theorem bounded_first (n : ℕ) (hn : 2 ≤ n) : L.tail1 n = 0 := by
  trans ∑' _ : ℕ × ℕ, (0:ℝ)
  swap
  · simp
  apply tsum_congr
  rintro ⟨i,j⟩
  change (if n ≤ i then L.mass (i,j) else 0) = 0
  split
  · exact L.support h₁ h₂ h₃ (by omega) _
  · rfl

def rhs (j : ℕ) (u : ℕ × ℕ) :=
  L.mass u * B.single (serviceRight C q u.1) u.2 j

include h₁ h₂ h₃ in
lemma factored (i j : ℕ) :
    HasSum (fun u => (bernoulliArrival a ha ha').pmf i * L.rhs j u) (L.mass (i,j)) := by
  convert L.invariant (i,j) using 1
  funext u
  obtain ⟨m,n⟩ := u
  rw [priority_kernel h₂ h₃]
  by_cases hm : 2 ≤ m
  · simp only [rhs,L.support h₁ h₂ h₃ hm,zero_mul,mul_zero]
  have h : m-1 = 0 := by omega
  simp [rhs,serviceLeft,L.deterministic_solo h₁,h₁,ArrivalLaw.single,h,arrivalTransition]
  ring

include h₁ h₂ h₃ in
lemma rhs_sum (j : ℕ) : HasSum (L.rhs j) (L.right j) := by
  have he : ∀ i, L.mass (i,j) = (bernoulliArrival a ha ha').pmf i * ∑' u, L.rhs j u := by
    intro i
    rw [← (L.factored h₁ h₂ h₃ i j).tsum_eq,tsum_mul_left]
  have ha0 : (bernoulliArrival a ha ha').pmf 0 ≠ 0 := by simpa [bernoulliArrival] using (sub_pos.mpr ha').ne'
  have hs := (L.factored h₁ h₂ h₃ 0 j).mul_left ((bernoulliArrival a ha ha').pmf 0)⁻¹
  rw [right]
  simp_rw [he,tsum_mul_right,ArrivalLaw.pmf_tsum_one,one_mul]
  simpa only [← mul_assoc,inv_mul_cancel₀ ha0,one_mul,he] using hs

include h₁ h₂ h₃ in
lemma independence (i j : ℕ) : L.mass (i,j) = (bernoulliArrival a ha ha').pmf i * L.right j :=
  (L.factored h₁ h₂ h₃ i j).unique ((L.rhs_sum h₁ h₂ h₃ j).mul_left _)

include h₁ h₂ h₃ in
lemma reduced_right (j : ℕ) :
    HasSum (fun n => L.right n * B.single ((1-a)*C.nu2 q) n j) (L.right j) := by
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (L.rhs_sum h₁ h₂ h₃ j)).prod_fiberwise
  intro n
  have h : ∑ i ∈ ({0,1} : Finset ℕ), L.rhs j (i,n) =
      L.right n * B.single ((1-a)*C.nu2 q) n j := by
    simp [rhs,L.independence h₁ h₂ h₃,bernoulliArrival,serviceRight,ArrivalLaw.single]
    ring
  rw [← h]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  change L.rhs j (i,n) = 0
  simp [rhs,L.support h₁ h₂ h₃ (by omega : 2 ≤ i)]

include h₁ h₂ h₃ in
theorem priority_case (hs : B.IsSteep) (hv : 0 < C.nu2 q)
    (hstable : IsStable2 a B.mean (C.nu1 p) (C.nu2 q) (C.mu1 p q) (C.mu2 p q)) :
    (∀ n, 2 ≤ n → L.tail1 n = 0) ∧
    (¬ ∃ z ∈ GammaBar (bernoulliArrival a ha ha') B C p q, ∀ w ∈ GammaBar (bernoulliArrival a ha ha') B C p q, w.2 ≤ z.2) ∧
    ∃ u r : ℝ, 1 < u ∧ 1 < r ∧ ↑r < B.radius ∧
      u = (1-C.nu2 q*(1-r⁻¹))⁻¹ ∧ B.mgf r*(1-(1-a)*C.nu2 q*(1-r⁻¹)) = 1 ∧
      phi12 (bernoulliArrival a ha ha') B C p q u r = 1 ∧ phi2 (bernoulliArrival a ha ha') B C q u r = 1 ∧
      (u,r) ∈ GammaBar (bernoulliArrival a ha ha') B C p q ∩ GammaBar2 (bernoulliArrival a ha ha') B C q ∧
      (∀ w ∈ GammaBar (bernoulliArrival a ha ha') B C p q ∩ GammaBar2 (bernoulliArrival a ha ha') B C q, w.2 ≤ r ∧ (w.2 = r → w.1 = u)) ∧
      (∀ x y : ℝ, 1 < x → 1 < y → ↑y < B.radius → phi12 (bernoulliArrival a ha ha') B C p q x y = 1 →
        phi2 (bernoulliArrival a ha ha') B C q x y = 1 → x = u ∧ y = r) ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*Real.log (L.tail2 n))) atTop (𝓝 (Real.log r)) := by
  have hl : B.mean < (1-a)*C.nu2 q := by
    simp [IsStable2,h₁,h₂] at hstable
    linarith
  have hc : (1-a)*C.nu2 q < 1 := by linarith [mul_pos ha hv,nu2_le L.hp2 C]
  obtain ⟨u,r,hu,hr,hR,hx,he,hf,hg,hm,hmax,huniq⟩ :=
    Edge.priority_unique_crossing ha ha' B C p q h₁ h₂ h₃ hs hv (nu2_le L.hp2 C) hl
  refine ⟨L.bounded_first h₁ h₂ h₃,Edge.priority_no_max ha ha' B C p q h₁ h₂ h₃,
    u,r,hu,hr,hR,hx,he,hf,hg,hm,hmax,huniq,?_⟩
  simp only [L.tail2_eq]
  exact (ArrivalLaw.single_flow (L.reduced_right h₁ h₂ h₃)).rate hl hc
    L.right_nonneg L.right_total hr hR he

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.StationaryQueues
