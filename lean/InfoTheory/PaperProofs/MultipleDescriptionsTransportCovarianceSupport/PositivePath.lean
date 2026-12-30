import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveDual

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

/- We perturb the joint masses linearly, including the posterior error
numerators. This enforces both central constraints exactly, even for EGC. -/
namespace Path

def T (eg : Bool) := gamma eg*K*weight eg q/L
def C (eg : Bool) (d : ℝ) := gamma eg*(1-2*d)/(1+s)
def V (eg : Bool) (d : ℝ) := gamma eg*K/Ld d
def Y₁ (eg : Bool) (d : ℝ) := (T eg - V eg d*(q-s))/(1-2*d)
def U (eg : Bool) (d : ℝ) := (Y₁ eg d+C eg d)/(1+s)

def base (m t : ℝ) (i : Cell) :=
  if y i = (i.1 || i.2.1) then
    if i.1 = i.2.1 then (if i.1 then 2*m-1/2-t else 1/2-t)
    else 1/2+t-m
  else 0

def mass (eg : Bool) (d v : ℝ) := base (q+v*U eg d) (v*Y₁ eg d)
def direction (eg : Bool) (d v : ℝ) (i : Cell) :=
  base q 0 i * (V eg d * B q i) / mass eg d v i
def errorP (eg : Bool) (d v : ℝ) (i : Cell) := d+v*direction eg d v i
def Fits (eg : Bool) (d v : ℝ) (P : Post) :=
  (∀ i, w P i = mass eg d v i) ∧ ∀ i, pr P i = errorP eg d v i

variable {eg : Bool} {d v : ℝ} {P : Post}

theorem base_sum (m t : ℝ) : ∑ i, base m t i = 1 := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,base,y]
  ring

lemma support {i : Cell} (h : y i = (i.1 || i.2.1)) : 0 < base q 0 i := by
  have hp : 1/4 < q := by unfold q; nlinarith [sq2]
  rw [base,if_pos h]
  split
  · split <;> linarith
  linarith [q_lt]

lemma mass_zero (eg : Bool) (d : ℝ) (i : Cell) : mass eg d 0 i = base q 0 i := by simp [mass]

lemma mass_cont (eg : Bool) (d : ℝ) (i : Cell) : Continuous (fun v => mass eg d v i) := by
  unfold mass base
  split
  · split
    · split <;> fun_prop
    fun_prop
  exact continuous_const

lemma direction_cont (eg : Bool) (d : ℝ) (i : Cell) :
    ContinuousAt (fun v => direction eg d v i) 0 := by
  by_cases h : y i = (i.1 || i.2.1)
  · exact continuousAt_const.div (mass_cont eg d i).continuousAt
      (show mass eg d 0 i ≠ 0 by rw [mass_zero]; exact (support h).ne')
  simp [direction,base,h]
  exact continuousAt_const

lemma feasible (eg : Bool) (hd : 0 < d) (hd' : d < 1/2) :
    ∀ᶠ v in 𝓝 (0:ℝ), ∃ P : Post, Fits eg d v P ∧
      ∀ i, mass eg d v i * direction eg d v i = base q 0 i * (V eg d * B q i) := by
  have he : ∀ᶠ v in 𝓝 (0:ℝ), ∀ i, 0 ≤ mass eg d v i ∧ errorP eg d v i ∈ Icc (0:ℝ) 1 ∧
      mass eg d v i * direction eg d v i = base q 0 i * (V eg d * B q i) := by
    rw [eventually_all]
    intro i
    have hp : ContinuousAt (fun v => errorP eg d v i) 0 :=
      continuousAt_const.add (continuousAt_id.mul (direction_cont eg d i))
    have hi : errorP eg d 0 i ∈ Ioo (0:ℝ) 1 := by simp [errorP,hd]; linarith
    have hm : ∀ᶠ v in 𝓝 (0:ℝ), 0 ≤ mass eg d v i ∧
      mass eg d v i * direction eg d v i = base q 0 i * (V eg d * B q i) := by
      by_cases h : y i = (i.1 || i.2.1)
      · have ht : 0 < mass eg d 0 i := by rw [mass_zero]; exact support h
        filter_upwards [(mass_cont eg d i).continuousAt.eventually (lt_mem_nhds ht)] with v hv
        exact ⟨le_of_lt hv,mul_div_cancel₀ _ (ne_of_gt hv)⟩
      exact Eventually.of_forall (fun v => by simp [direction,mass,base,h])
    filter_upwards [hm,hp.eventually (isOpen_Ioo.mem_nhds hi)] with v hv hw
    exact ⟨hv.1,Ioo_subset_Icc_self hw,hv.2⟩
  filter_upwards [he] with v hv
  let P : Post := (⟨mass eg d v,fun i => (hv i).1,base_sum _ _⟩,
    fun i => ⟨errorP eg d v i,(hv i).2.1⟩)
  exact ⟨P,⟨fun _ => rfl,fun _ => rfl⟩,fun i => (hv i).2.2⟩

lemma base_moments :
    (∑ i, base q 0 i * B q i) = 0 ∧
    (∑ i, base q 0 i * (sign i * B q i)) = q-s ∧
    (∑ i, base q 0 i * ((1-k i) * B q i)) = -q*s ∧
    (∑ i, base q 0 i * B q i ^ 2) = q^2 := by
  simp [base,y,B,k,sign,one,ham,Fintype.sum_prod_type,Fintype.sum_bool,s_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [q_sq,congrArg (fun t => q*t) q_sq]

lemma Fits.moments (h : Fits eg d v P) :
    a P = q+v*U eg d ∧ b P = q+v*U eg d ∧
    Y P = v*Y₁ eg d ∧ dy P = v*(U eg d-Y₁ eg d) ∧
    c P = v*(C eg d-v*U eg d^2) := by
  have he : (1+s)*U eg d = Y₁ eg d+C eg d := by
    rw [U,mul_div_cancel₀ _ (by linarith [s_pos] : 1+s ≠ 0)]
  have hc : c P = av P (fun i => one i.1*one i.2.1) - a P*b P := by rw [moment_ab];ring
  rw [hc,← moment_a,← moment_b]
  simp only [Y,dy,av,h.1,mass]
  simp [base,y,k,one,ham,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [s_eq] at he ⊢
  repeat' first | apply And.intro | ring1 | linarith [q_sq,congrArg (fun t => v*t) he]
end Path

open Lean in
run_cmd do
  for n in #[``Path.feasible, ``Path.base_moments, ``Path.Fits.moments] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
