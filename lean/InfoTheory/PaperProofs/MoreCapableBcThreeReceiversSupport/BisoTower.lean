import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoRegion

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

variable {L M N : Law} {Y Z T : Type} [Fintype Y] [Fintype Z] [Fintype T]
  {A : DMC Bool Y} {B : DMC Bool Z} {C : DMC Bool T}
  {x y : ℝ}

lemma flipProb (hx : x ∈ Half) (hy : y ∈ Half) (hxy : x ≤ y) :
    ∃ b ∈ Icc (0:ℝ) 1, b * (1-x) + (1-b) * x = y := by
  rcases hx.2.eq_or_lt with e|h
  · exact ⟨0,⟨le_rfl,by norm_num⟩,by linarith [hy.2]⟩
  have d : 0 < 1-2*x := by linarith
  refine ⟨(y-x)/(1-2*x),⟨div_nonneg (sub_nonneg.mpr hxy) d.le,
    (div_le_iff₀ d).mpr (by linarith [hy.2])⟩,?_⟩
  have hr := div_mul_cancel₀ (y-x) d.ne'
  linarith

def coin (hx : x ∈ Half) (u : Bool) : ProbDist Bool :=
  if u then ProbDist.bernoulli (1-x) (by linarith [hx.2]) (by linarith [hx.1])
  else ProbDist.bernoulli x hx.1 (half_sub hx).2

def chain (hx : x ∈ Half) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : Tower Bool where
  U := Bool
  weight := ProbDist.bernoulli (1/2) (by norm_num) (by norm_num)
  inner u := ⟨Bool, ProbDist.bernoulli b hb.1 hb.2, fun v => coin hx (u ^^ v)⟩

variable {b : ℝ} (hx : x ∈ Half) (hb : b ∈ Icc (0:ℝ) 1)
  (e : b * (1-x) + (1-b)*x = y)

lemma coin_val (ha : Rep A L) (u : Bool) : A.mutualInfo (coin hx u) = L.f x := by
  rw [ha]
  cases u
  · rfl
  exact L.symm x

lemma chain_avg (ha : Rep A L) : (chain hx hb).avg A = L.f x := by
  have inner (u : Bool) : ((chain hx hb).inner u).avg A = L.f x := by
    unfold Layer.avg
    have he (i : ((chain hx hb).inner u).U) :
        A.mutualInfo (((chain hx hb).inner u).row i) = L.f x := coin_val hx ha _
    simp_rw [he]
    rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]
  unfold Tower.avg
  have he (u : (chain hx hb).U) : ((chain hx hb).inner u).avg A = L.f x := inner u
  simp_rw [he]
  rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

include e in
lemma chain_row (u : Bool) : ((chain hx hb).outer.row u).pmf true = if u then 1-y else y := by
  cases u <;> simp [Tower.outer,Layer.mix,chain,coin,ProbDist.bernoulli] <;> linarith

include e in
lemma chain_outer (ha : Rep A L) : (chain hx hb).outer.avg A = L.f y := by
  have h (u : Bool) : A.mutualInfo ((chain hx hb).outer.row u) = L.f y := by
    rw [ha,chain_row hx hb e u]
    cases u
    · rfl
    exact L.symm _
  unfold Layer.avg
  have he (u : (chain hx hb).outer.U) :
      A.mutualInfo ((chain hx hb).outer.row u) = L.f y := h u
  simp_rw [he]
  rw [← Finset.sum_mul,ProbDist.sum_one,one_mul]

include e in
lemma chain_mix (ha : Rep A L) : A.mutualInfo (chain hx hb).outer.mix = L.cap := by
  rw [ha]
  apply congrArg L.f
  change (∑ u : Bool, (chain hx hb).outer.weight.pmf u *
    ((chain hx hb).outer.row u).pmf true) = 1/2
  simp_rw [chain_row hx hb e]
  simp [Tower.outer,chain,ProbDist.bernoulli]
  ring

lemma achievability (ha : Rep A L) (hB : Rep B M) (hc : Rep C N)
    (h : Inputs A B C) : region L M N ⊆ supMC A B C := by
  rintro r ⟨hp,x,y,hx,hy,hxy,h3,h2,h12,h12',ht⟩
  obtain ⟨b,hb,e⟩ := flipProb hx hy hxy
  apply h.theta r (chain hx hb) hp
  · rw [Layer.info,chain_mix hx hb e hc,chain_outer hx hb e hc]; exact h3
  · rw [Tower.middle,chain_outer hx hb e hB,chain_avg hx hb hB]; exact h2
  · rw [Tower.middle,chain_outer hx hb e hB,chain_avg hx hb hB,chain_avg hx hb ha]; exact h12'
  · rw [chain_outer hx hb e ha]; exact h12
  rw [chain_mix hx hb e ha]; exact ht

lemma exact_region (ha : Rep A L) (hb : Rep B M) (hc : Rep C N)
    (hab : Compare L M) (hbc : Compare M N) (hmc : MC B C)
    (h : Inputs A B C) :
    capacity A B C = supMC A B C ∧ capacity A B C = region L M N := by
  have h1 := converse ha hb hc hab hbc hmc h
  have h2 := achievability ha hb hc h
  exact ⟨Subset.antisymm (h1.trans h2) h.inner,Subset.antisymm h1 (h2.trans h.inner)⟩

/-- Reparametrization by conditional binary entropies. -/
def Law.F (L : Law) (v : ℝ) := L.f (invBinaryEntropy v)
def entropyRegion (L M N : Law) : Set Rate :=
  {r | Positive r ∧ ∃ u v, u ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧ u ≤ v ∧
    inequalities L M N r (invBinaryEntropy u) (invBinaryEntropy v)}

lemma entropy_region : region L M N = entropyRegion L M N := by
  ext r
  constructor
  · rintro ⟨hp,x,y,hx,hy,hxy,h⟩
    have b : ∀ t ∈ Half, binaryEntropy t ∈ Icc (0:ℝ) 1 :=
      fun _ ht => ⟨binaryEntropy_nonneg ht.1 (half_sub ht).2,binaryEntropy_le_one ht.1 (half_sub ht).2⟩
    refine ⟨hp,_,_,b x hx,b y hy,binaryEntropy_strictMonoOn.monotoneOn hx hy hxy,?_⟩
    rwa [invBinaryEntropy_binaryEntropy hx.1 hx.2,invBinaryEntropy_binaryEntropy hy.1 hy.2]
  rintro ⟨hp,u,v,hu,hv,huv,h⟩
  exact ⟨hp,_,_,invBinaryEntropy_mem_Icc hu.1 hu.2,invBinaryEntropy_mem_Icc hv.1 hv.2,
    invBinaryEntropy_mono hu hv huv,h⟩

/-- Exact capacity in entropy coordinates under the coding and converse inputs. -/
theorem exact_capacity (ha : Rep A L) (hb : Rep B M) (hc : Rep C N)
    (hab : Compare L M) (hbc : Compare M N) (hm : MC A B) (hn : MC B C)
    (hl : LN B C) (h : MC A B → MC B C → LN B C → Inputs A B C) :
    capacity A B C = supMC A B C ∧ capacity A B C = entropyRegion L M N := by
  rw [← entropy_region]
  exact exact_region ha hb hc hab hbc hn (h hm hn hl)

open Lean in
run_cmd do
  for n in #[``exact_capacity, ``exact_region] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
