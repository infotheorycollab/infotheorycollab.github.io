import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.AccessGeometry
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.PriorityLaw

/-! Theorem 1(2) outside the deterministic-service Bernoulli exception.
The hypotheses concern the original input distributions, channel and
stationary queue balance. Neither rate nor optimizer is an input. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.StationaryQueues
open Real Filter Topology Set Taper
variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q : ℝ}
    (L : StationaryQueues A B C p q)

lemma joint_zero (h₂ : C.mu2 p q = 0) (hp : p ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 1) : C.mu12 p q = 0 :=
  le_antisymm ((C.mu12_le_mu2 hp.1.le hp.2 hq.1.le).trans_eq h₂)
    (C.mu12_nonneg hp.1.le hq.1.le)

include L in
lemma degenerate_stable (ha : A.IsSteep) (hb : B.IsSteep) (h₂ : C.mu2 p q = 0)
    (hs : IsStable2 A.mean B.mean (C.nu1 p) (C.nu2 q) (C.mu1 p q) (C.mu2 p q))
    (hn : C.mu1 p q < 1 ∨ A.batch) : Stable A B (C.mu1 p q) (C.nu2 q) := by
  simp only [IsStable2,h₂,lt_self_iff_false,false_and,false_or,sub_zero] at hs
  obtain ⟨hμ,hl,hb'⟩ := hs
  have hν : 0 < C.nu2 q := by
    have h₀ := mul_nonneg L.hp2.1.le (C.q2_12_nonneg.trans C.q2_mono)
    by_contra! he
    rw [le_antisymm he h₀,zero_mul,sub_zero] at hb'
    exact B.mean_pos.not_ge hb'.le
  refine ⟨ha,hb,⟨hμ,(C.mu1_le_nu1 L.hp1.1.le L.hp2.1.le).trans (nu1_le L.hp1 C)⟩,
    ⟨hν,nu2_le L.hp2 C⟩,hl,?_,hn⟩
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hν]
  linarith only [hb']

lemma point_iff (A B : ArrivalLaw) (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0) (x y : ℝ) :
    (x,y) ∈ GammaBar A B C p q ↔ Point A B (C.mu1 p q) x y := by
  simp [GammaBar,Point,phi12,phi12Gen,h₂,h₃,H₁,success_eq,D]

lemma face_eq (A B : ArrivalLaw) (C : TwoUserMprChannel) (q x y : ℝ) :
    phi2 A B C q x y = H₂ A B (C.nu2 q) x y := by
  simp [phi2,phi2Gen,H₂,success_eq,D]

theorem degenerate_rates (ha : A.IsSteep) (hb : B.IsSteep) (h₂ : C.mu2 p q = 0)
    (hs : IsStable2 A.mean B.mean (C.nu1 p) (C.nu2 q) (C.mu1 p q) (C.mu2 p q))
    (hn : C.mu1 p q < 1 ∨ A.batch) :
    (∃ r : ℝ, 1 < r ∧ ↑r < A.radius ∧ phi12 A B C p q r 1 = 1 ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*log (L.tail1 n))) atTop (𝓝 (log r))) ∧
    ∃ x y u v : ℝ, 1 < x ∧ 1 < y ∧
      (x,y) ∈ GammaBar A B C p q ∩ GammaBar2 A B C q ∧
      (∀ z ∈ GammaBar A B C p q ∩ GammaBar2 A B C q, z.2 ≤ y) ∧
      Tendsto (fun n : ℕ => -((n:ℝ)⁻¹*log (L.tail2 n))) atTop (𝓝 (log y)) ∧
      (u,v) ∈ GammaBar A B C p q ∧
      (∀ z ∈ GammaBar A B C p q, z.2 ≤ v ∧ (z.2 = v → z.1 = u)) ∧
      (phi2 A B C q u v ≤ 1 → x = u ∧ y = v) ∧
      (1 < phi2 A B C q u v → y < v ∧ phi12 A B C p q x y = 1 ∧ phi2 A B C q x y = 1 ∧
        ∀ s t : ℝ, 1 < s → ↑s < A.radius → 1 < t → ↑t < B.radius →
          phi12 A B C p q s t = 1 → phi2 A B C q s t = 1 → s = x ∧ t = y) := by
  have h₃ := joint_zero h₂ L.hp1 L.hp2
  have h := L.degenerate_stable ha hb h₂ hs hn
  obtain ⟨u,v,hv,ht⟩ := h.top
  obtain ⟨x,y,hy,hm⟩ := h.maximum
  have he (s t : ℝ) : phi12 A B C p q s t = H₁ A B (C.mu1 p q) s t := by
    simp [phi12,phi12Gen,H₁,success_eq,D,h₂,h₃]
  have hr := L.right_rate h.service.1 h₂ h₃ h.solo.1 ha (h.greatest hy hm)
  have hpt := point_iff A B h₂ h₃
  obtain ⟨hA,hB⟩ := h.split hy ht hm
  refine ⟨L.degenerate_left_nontrivial h₂ h₃ h.load hn ha,x,y,u,v,h.point_gt hm.1 hy,hy,
    ⟨(hpt _ _).mpr hm.1,hm.1.1,hm.1.2.1,hm.1.2.2.1,hm.1.2.2.2.1,
      (face_eq A B C q x y).trans_le hm.2.1⟩,?_,hr,(hpt _ _).mpr ht.1,?_,?_,?_⟩
  · rintro ⟨s,t⟩ ⟨hg,hf⟩
    exact hm.2.2 s t ((hpt _ _).mp hg) ((face_eq A B C q s t).symm.trans_le hf.2.2.2.2)
  · rintro ⟨s,t⟩ hg
    have hp := (hpt _ _).mp hg
    refine ⟨ht.2 s t hp,?_⟩
    intro htv
    change t = v at htv
    subst t
    exact (h.unique_top hv ht hp).symm
  · rw [face_eq]; exact hA
  rw [face_eq]
  intro hf
  obtain ⟨hyv,hc⟩ := hB hf
  refine ⟨hyv,(he x y).trans hc.2.2.2.2.1,(face_eq A B C q x y).trans hc.2.2.2.2.2,?_⟩
  intro s t hs' hsr ht' htr hi hj
  exact h.cross_unique ⟨hs',hsr,ht',htr,(he s t).symm.trans hi,(face_eq A B C q s t).symm.trans hj⟩ hc

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.StationaryQueues

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
open Real Filter Topology Set
variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q : ℝ}

lemma ArrivalLaw.eq_data (hp : A.pmf = B.pmf) (hm : A.mean = B.mean)
    (hr : A.radius = B.radius) : A = B := by
  cases A; cases B
  simp only at hp hm hr
  subst_vars
  rfl

lemma ArrivalLaw.no_batch (ha : A.IsSteep) (hl : A.mean < 1) (hn : ¬A.batch) :
    ∃ (a : ℝ) (h : 0 < a) (h' : a < 1), A = bernoulliArrival a h h' := by
  have hz (k : ℕ) (hk : 2 ≤ k) : A.pmf k = 0 :=
    le_antisymm (not_lt.mp fun hh => hn ⟨k,hk,hh⟩) (A.pmf_nonneg _)
  have hm : A.pmf 1 = A.mean := by
    rw [← A.mean_eq,tsum_eq_single 1]
    · simp
    intro k hk
    by_cases h : k = 0
    · simp [h]
    rw [hz k (by omega),mul_zero]
  have h₀ : A.pmf 0 = 1-A.mean := by
    have ht := A.pmf_tsum_one
    rw [tsum_eq_sum (s:={0,1})] at ht
    · simp [hm] at ht; linarith
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    exact hz k (by omega)
  let D := bernoulliArrival A.mean A.mean_pos hl
  have he : A.pmf = D.pmf := by
    funext k
    by_cases h : k = 0
    · simp [D,bernoulliArrival,h,h₀]
    by_cases h' : k = 1
    · simp [D,bernoulliArrival,h',hm]
    simp [D,bernoulliArrival,h,h',hz k (by omega)]
  refine ⟨A.mean,A.mean_pos,hl,eq_data he rfl ?_⟩
  change A.radius = ⊤
  by_contra hr
  obtain ⟨R,hR⟩ := WithTop.ne_top_iff_exists.mp hr
  obtain ⟨z,hz,hzr,hgt⟩ := A.steep_large ha R
  rw [← hR,WithTop.coe_lt_coe] at hzr
  have hg : A.mgf z = 1-A.mean+A.mean*z := by
    unfold mgf; rw [he]; exact bernoulliArrival_mgf _ _ _ _
  nlinarith

namespace StationaryQueues

def rate (f : ℕ → ℝ) (x : ℝ) :=
  Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (f n))) atTop (𝓝 (log x))

def corrected (A B : ArrivalLaw) (C : TwoUserMprChannel) (p q : ℝ) (f g : ℕ → ℝ) :=
  ∃ x y : ℝ, 1 < x ∧ 1 < y ∧ (x,y) ∈ GammaBar A B C p q ∩ GammaBar2 A B C q ∧
    (∀ z ∈ GammaBar A B C p q ∩ GammaBar2 A B C q, z.2 ≤ y) ∧ rate g y ∧
    ((C.mu1 p q = 1 ∧ ¬A.batch ∧ (∀ n, 2 ≤ n → f n = 0) ∧
      (¬ ∃ z ∈ GammaBar A B C p q, ∀ w ∈ GammaBar A B C p q, w.2 ≤ z.2) ∧
      x = (1-C.nu2 q*(1-y⁻¹))⁻¹ ∧ B.mgf y*(1-(1-A.mean)*C.nu2 q*(1-y⁻¹)) = 1 ∧
      phi12 A B C p q x y = 1 ∧ phi2 A B C q x y = 1 ∧
      ∀ s t : ℝ, 1 < s → 1 < t → ↑t < B.radius →
        phi12 A B C p q s t = 1 → phi2 A B C q s t = 1 → s = x ∧ t = y) ∨
     ((C.mu1 p q < 1 ∨ A.batch) ∧
      (∃ r : ℝ, 1 < r ∧ ↑r < A.radius ∧ phi12 A B C p q r 1 = 1 ∧ rate f r) ∧
      ∃ u v : ℝ, (u,v) ∈ GammaBar A B C p q ∧
        (∀ z ∈ GammaBar A B C p q, z.2 ≤ v ∧ (z.2 = v → z.1 = u)) ∧
        (phi2 A B C q u v ≤ 1 → x = u ∧ y = v) ∧
        (1 < phi2 A B C q u v → y < v ∧ phi12 A B C p q x y = 1 ∧ phi2 A B C q x y = 1 ∧
          ∀ s t : ℝ, 1 < s → ↑s < A.radius → 1 < t → ↑t < B.radius →
            phi12 A B C p q s t = 1 → phi2 A B C q s t = 1 → s = x ∧ t = y)))

theorem corrected_rates (L : StationaryQueues A B C p q)
    (ha : A.IsSteep) (hb : B.IsSteep) (h₂ : C.mu2 p q = 0)
    (hs : IsStable2 A.mean B.mean (C.nu1 p) (C.nu2 q) (C.mu1 p q) (C.mu2 p q)) :
    corrected A B C p q L.tail1 L.tail2 := by
  by_cases hn : C.mu1 p q < 1 ∨ A.batch
  · obtain ⟨hr,x,y,u,v,hx,hy,hm,hmax,hg,ht,hu,hA,hB⟩ := L.degenerate_rates ha hb h₂ hs hn
    exact ⟨x,y,hx,hy,hm,hmax,hg,Or.inr ⟨hn,hr,u,v,ht,hu,hA,hB⟩⟩
  push Not at hn
  have h₁ := ((C.mu1_le_nu1 L.hp1.1.le L.hp2.1.le).trans (nu1_le L.hp1 C)).antisymm hn.1
  have h₃ := joint_zero h₂ L.hp1 L.hp2
  have h := hs
  simp [IsStable2,h₁,h₂] at h
  have hv : 0 < C.nu2 q := by
    have h₀ := mul_nonneg L.hp2.1.le (C.q2_12_nonneg.trans C.q2_mono)
    by_contra! he
    rw [le_antisymm he h₀] at h
    simp at h
    linarith [B.mean_pos]
  obtain ⟨a,ha₀,ha₁,rfl⟩ := ArrivalLaw.no_batch ha h.1 hn.2
  obtain ⟨hf,hn',x,y,hx,hy,_,he,hr,hi,hg,hm,hmax,hu,ht⟩ :=
    L.priority_case h₁ h₂ h₃ hb hv hs
  exact ⟨x,y,hx,hy,hm,fun z hz => (hmax z hz).1,ht,Or.inl
    ⟨h₁,hn.2,hf,hn',he,hr,hi,hg,hu⟩⟩

end StationaryQueues
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
open Real Filter Topology Set
variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q : ℝ}

def TwoUserMprChannel.swap (C : TwoUserMprChannel) : TwoUserMprChannel :=
  ⟨C.q2_2,C.q1_1,C.q2_12,C.q1_12,C.q12,C.q2_2_le_one,C.q1_1_le_one,
    C.q2_12_nonneg,C.q1_12_nonneg,C.q2_mono,C.q1_mono,C.q12_nonneg,
    by rw [add_comm]; exact C.q12_ge_frechet,C.q12_le_q2,C.q12_le_q1⟩

lemma TwoUserMprChannel.swap_mu (C : TwoUserMprChannel) (p q : ℝ) :
    C.swap.mu1 q p = C.mu2 p q ∧ C.swap.mu2 q p = C.mu1 p q ∧
    C.swap.mu12 q p = C.mu12 p q := by
  unfold mu1 mu2 mu12
  simp only [swap]
  constructor
  · ring
  constructor <;> ring

lemma swap_kernel (A B : ArrivalLaw) (C : TwoUserMprChannel) (p q : ℝ) (u v : ℕ × ℕ) :
    queueKernel B A C.swap q p u v = queueKernel A B C p q u.swap v.swap := by
  obtain ⟨h₁,h₂,h₃⟩ := C.swap_mu p q
  have h₄ : C.swap.nu1 q = C.nu2 q := rfl
  have h₅ : C.swap.nu2 p = C.nu1 p := rfl
  simp only [queueKernel,Prod.fst_swap,Prod.snd_swap,h₁,h₂,h₃,h₄,h₅,
    or_comm (a:=u.1 = 0) (b:=u.2 = 0)]
  ring

namespace StationaryQueues
variable (L : StationaryQueues A B C p q)

def swap : StationaryQueues B A C.swap q p where
  hp1 := L.hp2
  hp2 := L.hp1
  mass s := L.mass s.swap
  nonneg s := L.nonneg s.swap
  total := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr L.total
  invariant r := by
    simp_rw [swap_kernel]
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (L.invariant r.swap)

lemma swap_tails : L.swap.tail1 = L.tail2 ∧ L.swap.tail2 = L.tail1 := by
  constructor <;> funext n
  · exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun u => if n ≤ u.2 then L.mass u else 0)
  exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun u => if n ≤ u.1 then L.mass u else 0)

theorem corrected_rates_swap (ha : A.IsSteep) (hb : B.IsSteep) (h₁ : C.mu1 p q = 0)
    (hs : IsStable2 A.mean B.mean (C.nu1 p) (C.nu2 q) (C.mu1 p q) (C.mu2 p q)) :
    corrected B A C.swap q p L.tail2 L.tail1 := by
  obtain ⟨hμ,hμ',_⟩ := C.swap_mu p q
  rw [← L.swap_tails.1,← L.swap_tails.2]
  apply L.swap.corrected_rates hb ha (hμ'.trans h₁)
  rw [hμ,hμ']
  exact hs.symm

end StationaryQueues
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
