module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Tilt


@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J X : Type} [Fintype J] [Fintype X]
variable {P q : J → ℝ} {H : X → J → ℝ} {s : X → ℝ}

/-- A finite list of single-letter costs, mixed before exponentiation. -/
def blend (H : X → J → ℝ) (s : X → ℝ) (j : J) := ∑ x, s x * H x j

def average (q H : J → ℝ) := ∑ j, q j * H j

def pressure (P : J → ℝ) (H : X → J → ℝ) (s : X → ℝ) :=
  -log (partitionSum P (blend H s) 1)

def probabilityLaws (X : Type) [Fintype X] := {s : X → ℝ | law s}

theorem law_bound (hs : law s) (i : X) : s i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨hs.1 i,(single_le_sum (f := s) (fun j _ => hs.1 j) (mem_univ i)).trans_eq hs.2⟩

theorem laws_compact (X : Type) [Fintype X] : IsCompact (probabilityLaws X) := by
  apply (isCompact_Icc (a := (0:X → ℝ)) (b := 1)).of_isClosed_subset
  · change IsClosed ({s : X → ℝ | 0 ≤ s} ∩ {s | ∑ i, s i = 1})
    exact (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · exact fun _ hs => ⟨hs.1,fun i => (law_bound hs i).2⟩

theorem pure_law [DecidableEq X] (x : X) : Pi.single x (1:ℝ) ∈ probabilityLaws X := by
  constructor
  · intro i; simp [Pi.single_apply]; split <;> norm_num
  · simp

def saddleValue (P : J → ℝ) (H : X → J → ℝ) :=
  sSup (pressure P H '' probabilityLaws X)

theorem average_const (hq : law q) (c : ℝ) : average q (fun _ => c) = c := by
  rw [average, ← sum_mul, hq.2, one_mul]

theorem average_blend (H : X → J → ℝ) (s : X → ℝ) (q : J → ℝ) :
    average q (blend H s) = ∑ x, s x * average q (H x) := by
  simp only [average,blend,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pressure_identity (hp : ∀ j, 0 ≤ P j) (h : 0 < ∑ j, P j)
    (hq : law q) (hs : supported q P) (H : X → J → ℝ) (s : X → ℝ) :
    divergence q (tilted P (blend H s) 1) =
      divergence q P + average q (blend H s) - pressure P H s := by
  let L := blend H s
  let Z := partitionSum P L 1
  have hz : 0 < Z := partition_pos hp h L 1
  have he : pressure P H s = ∑ j, q j * (-log Z) := (average_const hq (-log Z)).symm
  rw [he, divergence, divergence, average, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases (hq.1 j).eq_or_lt with h₀|h₀
  · simp [← h₀]
  have hpj := hs j h₀
  change q j * (log (q j) - log (P j * exp (-1 * L j) / Z)) =
    q j * (log (q j) - log (P j)) + q j * L j - q j * (-log Z)
  rw [log_div (by positivity) hz.ne',log_mul hpj.ne' (exp_pos _).ne',log_exp]
  ring

theorem pressure_le (hp : ∀ j, 0 ≤ P j) (h : 0 < ∑ j, P j)
    (hq : law q) (hs : supported q P) (H : X → J → ℝ) (s : X → ℝ) :
    pressure P H s ≤ divergence q P + average q (blend H s) := by
  apply sub_nonneg.mp
  rw [← pressure_identity hp h hq hs]
  refine divergence_nonneg (tilted_law hp h _ _) hq (fun j hj => ?_)
  exact div_pos (mul_pos (hs j hj) (exp_pos _)) (partition_pos hp h _ _)

theorem line_minimum {B L : J → ℝ}
    (hm : IsMinOn (partitionSum B L) (Set.Icc 0 1) 0) :
    average B L ≤ 0 := by
  have hd : HasDerivAt (partitionSum B L) (∑ j, B j * (exp (-(0:ℝ)*L j)*(-1*L j))) 0 :=
    HasDerivAt.fun_sum fun j _ =>
      (((hasDerivAt_id' (0:ℝ)).neg.mul_const (L j)).exp).const_mul (B j)
  have k := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset
      (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (show (1:ℝ) ∈ Set.Icc 0 1 by simp)))
  simpa [ContinuousLinearMap.toSpanSingleton_apply, average] using k

theorem directional (hp : ∀ j, 0 ≤ P j) (h : 0 < ∑ j, P j) (hs : law s)
    (hm : IsMinOn (fun t => partitionSum P (blend H t) 1) (probabilityLaws X) s) (x : X) :
    average (tilted P (blend H s) 1) (H x) ≤ average (tilted P (blend H s) 1) (blend H s) := by
  classical
  let B j := P j * exp (-1 * blend H s j)
  let L j := H x j - blend H s j
  have hk : 0 < ∑ j, B j := partition_pos hp h _ _
  have hm' : IsMinOn (partitionSum B L) (Set.Icc 0 1) 0 := by
    intro u hu
    let t i := (1-u) * s i + (if x = i then u else 0)
    have ht : t ∈ probabilityLaws X := by
      constructor
      · intro i
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (hs.1 i)) (by split; exact hu.1; exact le_rfl)
      · simp [t, sum_add_distrib, ← mul_sum, hs.2]
    have he : partitionSum B L u = partitionSum P (blend H t) 1 := by
      refine sum_congr rfl fun j _ => ?_
      have ht' : blend H t j = (1-u)*blend H s j + u*H x j := by
        simp [blend,t,add_mul,sum_add_distrib,← mul_sum,mul_assoc,ite_mul]
      rw [show B j = P j * exp (-1*blend H s j) from rfl, mul_assoc, ← exp_add, ht']
      unfold L
      congr 2
      ring
    have hz : partitionSum B L 0 = partitionSum P (blend H s) 1 := by
      simp [partitionSum, B]
    exact hz.le.trans ((hm ht).trans_eq he.symm)
  have hv := line_minimum hm'
  change ∑ j, B j / (∑ k, B k) * H x j ≤ ∑ j, B j / (∑ k, B k) * blend H s j
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact div_le_div_of_nonneg_right (sub_nonpos.mp (by
    simpa only [average,L,mul_sub,sum_sub_distrib] using hv)) hk.le

/-- The optimizer and its Gibbs law form a saddle certificate, also for
subnormalized weights obtained by restricting the support. -/
theorem saddle [Nonempty X] (hp : ∀ j, 0 ≤ P j) (h : 0 < ∑ j, P j) (H : X → J → ℝ) :
    IsGreatest (pressure P H '' probabilityLaws X) (saddleValue P H) ∧
    ∃ q, law q ∧ supported q P ∧
      ∀ x, divergence q P + average q (H x) ≤ saddleValue P H := by
  classical
  have hc : Continuous (fun t => partitionSum P (blend H t) 1) := by
    unfold partitionSum blend; fun_prop
  obtain ⟨s,hs,hm⟩ := (laws_compact X).exists_isMinOn
    ⟨_,pure_law (Classical.arbitrary X)⟩ hc.continuousOn
  have hg : IsGreatest (pressure P H '' probabilityLaws X) (pressure P H s) := by
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact neg_le_neg (log_le_log (partition_pos hp h _ _) (hm ht))
  have he : saddleValue P H = pressure P H s := hg.csSup_eq
  let q := tilted P (blend H s) 1
  have hq : law q := tilted_law hp h _ _
  have hu : supported q P := by
    intro j hj
    by_contra! hz
    have hh : P j = 0 := le_antisymm hz (hp j)
    simp [q,tilted,hh] at hj
  have hd := pressure_identity hp h hq hu H s
  have hz : divergence q (tilted P (blend H s) 1) = 0 := by simp [q,divergence]
  rw [he]
  refine ⟨hg,q,hq,hu,fun x => ?_⟩
  exact (add_le_add_right (directional hp h hs hm x) _).trans_eq (sub_eq_zero.mp (hd.symm.trans hz))

theorem saddle_iff [Nonempty X] (hp : ∀ j, 0 ≤ P j) (h : 0 < ∑ j, P j)
    (H : X → J → ℝ) (R : ℝ) : R ≤ saddleValue P H ↔
    ∀ q, law q → supported q P → ∃ x, R ≤ divergence q P + average q (H x) := by
  obtain ⟨⟨⟨s,hs,he⟩,_⟩,q,hq,hsp,hx⟩ := saddle hp h H
  constructor
  · intro hr p h₁ h₂
    obtain ⟨x,_,hh⟩ := exists_max_image univ (fun x => average p (H x)) univ_nonempty
    refine ⟨x,hr.trans (he.ge.trans ((pressure_le hp h h₁ h₂ H s).trans ?_))⟩
    rw [average_blend]
    apply add_le_add_right
    simpa only [← sum_mul,hs.2,one_mul] using
      sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hh i (mem_univ i)) (hs.1 i)
  · intro hh
    obtain ⟨x,hk⟩ := hh q hq hsp
    exact hk.trans (hx x)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
