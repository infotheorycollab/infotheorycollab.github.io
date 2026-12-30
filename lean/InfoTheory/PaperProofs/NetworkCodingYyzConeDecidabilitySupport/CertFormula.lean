import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertConverse
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertAchievable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

variable {net : MultiSourceDAG V K}

def score (net : MultiSourceDAG V K) (h : Nonlocal net) [NeZero M] (F : Edge V K t M) :=
  Finset.univ.inf' (show (Finset.univ : Finset (Demand net)).Nonempty from
    @Finset.univ_nonempty _ _ (demands h)) fun d =>
    info (fun x : Msg K M => x d.val.2) (view net F d.val.1) / t

def certificates (net : MultiSourceDAG V K) (h : Nonlocal net) : Set ℝ :=
  {x | ∃ t M : ℕ, ∃ ht : 0 < t, ∃ hm : 0 < M,
    letI : NeZero M := ⟨hm.ne'⟩
    ∃ F : Edge V K t M, valid net F ∧ x = score net h F}

lemma score_lt (h : Nonlocal net) [NeZero M] (F : Edge V K t M) (ht : 0 < t) (r : ℝ) :
    r < score net h F ↔ ∀ d : Demand net, t*r <
      info (fun x : Msg K M => x d.val.2) (view net F d.val.1) := by
  simp only [score,Finset.lt_inf'_iff,Finset.mem_univ,true_implies,
    lt_div_iff₀ (by positivity : (0:ℝ) < t),mul_comm r]

lemma hit_iff (h : Nonlocal net) (r : ℝ) :
    Hit net r ↔ ∃ x ∈ certificates net h, r < x := by
  constructor
  · rintro ⟨t,M,ht,hm,hh⟩
    letI : NeZero M := ⟨hm.ne'⟩
    obtain ⟨F,hF,hi⟩ := hh
    exact ⟨_,⟨t,M,ht,hm,F,hF,rfl⟩,(score_lt h F ht r).mpr hi⟩
  rintro ⟨x,⟨t,M,ht,hm,hh⟩,hx⟩
  letI : NeZero M := ⟨hm.ne'⟩
  obtain ⟨F,hF,rfl⟩ := hh
  exact ⟨t,M,ht,hm,F,hF,(score_lt h F ht r).mp hx⟩

lemma sound (h : Nonlocal net) {x : ℝ} (hx : x ∈ certificates net h) :
    x ≤ dagAsympCapacity net := by
  by_contra! e
  obtain ⟨r,hr,hr'⟩ := exists_between e
  have ha := achievable h ((capacity_nonneg net h).trans hr.le)
    ((hit_iff h r).mpr ⟨x,hx,hr'⟩)
  exact hr.not_ge (achievable_le_capacity net h ha)

theorem strict_capacity (h : Nonlocal net) (r : ℝ) :
    r < dagAsympCapacity net ↔ Hit net r := by
  refine ⟨converse,fun hr => ?_⟩
  obtain ⟨x,hx,e⟩ := (hit_iff h r).mp hr
  exact e.trans_le (sound h hx)

/-- Theorem 1(2), supremum over all positive blocklengths and
alphabet sizes, with no specified decoder on the inner code. -/
theorem formula (net : MultiSourceDAG V K) (h : Nonlocal net) :
    dagAsympCapacity net = sSup (certificates net h) := by
  have hb : BddAbove (certificates net h) := ⟨_,fun _ hx => sound h hx⟩
  have hunt (r : ℝ) (hr : r < dagAsympCapacity net) :=
    (hit_iff h r).mp (converse hr)
  obtain ⟨x,hx,_⟩ := hunt (-1) (by linarith [capacity_nonneg net h])
  apply le_antisymm _ (csSup_le ⟨x,hx⟩ fun _ hu => sound h hu)
  by_contra! e
  obtain ⟨y,hy,hey⟩ := hunt _ e
  exact hey.not_ge (le_csSup hb hy)

lemma trial_iff (net : MultiSourceDAG V K) (p q : ℕ) (hq : 0 < q) :
    (∃ b, trial net p q b = true) ↔ Hit net (p/q) := by
  have cmp (t : ℕ) (x : ℝ) : ((p*t:ℕ):ℝ) < (q:ℝ)*x ↔ (t:ℝ)*(p/q) < x := by
    rw [Nat.cast_mul,← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (q:ℝ)),
      mul_comm (t:ℝ),mul_comm x]
  simp only [trial,decide_eq_true_eq,strict_iff,cmp]
  constructor
  · rintro ⟨b,k,F,hF,hh⟩
    exact ⟨k.val+1,b-k.val+1,Nat.succ_pos _,Nat.succ_pos _,F,hF,fun d => hh _ _ d.property⟩
  rintro ⟨t,M,ht,hm,hh⟩
  cases t with
  | zero => omega
  | succ t =>
    cases M with
    | zero => omega
    | succ M =>
      obtain ⟨F,hF,hi⟩ := hh
      refine ⟨M+t,⟨t,by omega⟩,?_⟩
      dsimp only
      rw [show M + t - t = M by omega]
      exact ⟨F,hF,fun v i hv => hi ⟨(v,i),hv⟩⟩

theorem lower (net : MultiSourceDAG V K) (h : Nonlocal net) (p q : ℕ) (hq : 0 < q) :
    (p:ℝ)/q < dagAsympCapacity net ↔ ∃ b, trial net p q b = true :=
  (strict_capacity h _).trans (trial_iff net p q hq).symm

open Lean in
run_cmd do
  for n in #[``score, ``certificates, ``score_lt, ``hit_iff, ``sound, ``strict_capacity, ``formula, ``trial_iff, ``lower] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
