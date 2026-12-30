import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ParallelCapacity
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ContinuityPrefix
import InfoTheory.Bridge.WiretapCoding
import InfoTheory.Bridge.WynerZiv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
open InfoTheory.Bridge Continuity
variable {X Y Z M S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype M] [Fintype S]

/-- A binary erasure channel coded as a keep flag and a zero-padded bit. -/
structure Erasure where
  δ : ℝ
  lo : 0 < δ
  hi : δ < 1 / 2

def keep (d : Erasure) : ProbDist (Fin 2) where
  pmf i := if i = 0 then 1 - d.δ else d.δ
  nonneg i := by split <;> linarith [d.lo,d.hi]
  sum_one := by simp [Fin.sum_univ_two]

def mask (j s : Fin 2) (x : Bool) := if s = j then x else false

def bec (d : Erasure) := tag (keep d) fun i => det (mask 0 i)

abbrev Pair := Fin 2 → Bool

def readBit (j : Fin 2) : DMC Pair Bool := det (fun x => x j)

def selector := tag (ProbDist.uniform (α := Fin 2)) readBit

def legit (d : Erasure) := bob (A := fun _ : Fin 2 => Bool)
  (C := fun _ => Fin 2 × Bool) (fun _ => bec d)

def components (s j : Fin 2) := det (mask j s)

def padded := eve (A := fun _ : Fin 2 => Bool) (B := fun _ => Bool) ProbDist.uniform components

lemma det_det (f : X → Y) (g : Y → Z) : dmcComp (det f) (det g) = det (fun x => g (f x)) := by
  rw [det_comp]; rfl

lemma const_zero (P : ProbDist M) (T : DMC M X) (y : Y) :
    rate P T (det (fun _ => y)) = 0 := by
  classical
  have h (m : M) (z : Y) : (dmcComp T (det (fun _ => y))).trans m z =
      (if y = z then 1 else 0) := by
    simp only [dmcComp,det,← Finset.sum_mul,T.sum_one,one_mul]
  unfold rate
  apply (mutualInfo_eq_zero_iff_indep _).mpr
  rw [dmc_joint_fst]
  apply law_ext; rintro ⟨m,z⟩
  simp only [DMC.joint,ProbDist.prod,ProbDist.snd,h]
  split <;> simp_all [P.sum_one]

lemma tag_rate (q : ProbDist S) (V : S → DMC X Y) (P : ProbDist M) (T : DMC M X) :
    rate P T (tag q V) = ∑ s, q.pmf s * rate P T (V s) := by
  unfold rate; rw [comp_tag,info_tag]

lemma bec_rate (d : Erasure) (P : ProbDist M) (T : DMC M Bool) :
    rate P T (bec d) = (1 - d.δ) * rate P T (det id) := by
  rw [bec,tag_rate,Fin.sum_univ_two]
  simp [keep,show mask 0 0 = id by funext x; simp [mask],
    show mask 0 1 = fun _ => false by funext x; simp [mask],const_zero]

lemma component_rate (j : Fin 2) (P : ProbDist M) (T : DMC M Bool) :
    rate P T (proj (A := fun _ : Fin 2 => Bool) (B := fun _ => Bool)
      ProbDist.uniform components j) = (1 / 2) * rate P T (det id) := by
  rw [proj,tag_rate,Finset.sum_eq_single j]
  · simp [ProbDist.uniform,components,show mask j j = id by funext x; simp [mask]]
  · intro i _ hi; simp [components,show mask j i = fun _ => false by funext x; simp [mask,hi],const_zero]
  · simp

lemma legit_rate (d : Erasure) (j : Fin 2) (P : ProbDist M) (T : DMC M Pair) :
    rate P T (legit d j) = (1 - d.δ) * rate P T (readBit j) := by
  have h : legit d j = dmcComp (readBit j) (bec d) := (det_comp _ _).symm
  rw [h,rate,← assoc,← rate,bec_rate,rate,assoc,readBit,det_det]
  rfl

lemma selector_rate (P : ProbDist M) (T : DMC M Pair) :
    rate P T selector = (rate P T (readBit 0) + rate P T (readBit 1)) / 2 := by
  rw [selector,tag_rate,Fin.sum_univ_two]
  simp [ProbDist.uniform]; ring

theorem mixture_domination (d : Erasure) (P : ProbDist M) (T : DMC M Pair) :
    (rate P T (legit d 0) + rate P T (legit d 1)) / 2 = (1 - d.δ) * rate P T selector ∧
    (1 - d.δ) * rate P T selector ≤ rate P T selector ∧
    (0 < rate P T selector → (1 - d.δ) * rate P T selector < rate P T selector) := by
  refine ⟨?_,?_,?_⟩
  · rw [legit_rate,legit_rate,selector_rate]; ring
  · exact mul_le_of_le_one_left (mutualInfo_nonneg _) (by linarith [d.lo])
  · intro h; exact mul_lt_of_lt_one_left h (by linarith [d.lo])

lemma one_bit (P : ProbDist M) (W : DMC M Bool) : mutualInfo (W.joint P) ≤ 1 := by
  have hu := shannonEntropy_le_log2_card (W.joint P).snd
  have ht : log2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  norm_num [ht] at hu
  have h : 0 ≤ ∑ m, P.pmf m * shannonEntropy (dmcRow W m) :=
    Finset.sum_nonneg fun m _ => mul_nonneg (P.nonneg _) (shannonEntropy_nonneg _)
  rw [mutualInfo,dmc_joint_fst,dmc_joint_shannonEntropy]
  linarith

lemma fair_bit : rate (ProbDist.uniform (α := Bool)) (det id) (det id) = 1 := by
  let U := ProbDist.uniform (α := Bool)
  have hs : ((det id).joint U).snd = U := by
    apply law_ext; intro b; simp [ProbDist.snd,DMC.joint,det]
  have ht : log2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have hu : shannonEntropy U = 1 := by
    have h := (shannonEntropy_eq_log2_card_iff U).mpr rfl
    norm_num [ht] at h
    exact h
  have hz (b : Bool) : shannonEntropy (dmcRow (det id) b) = 0 := by
    cases b <;> norm_num [shannonEntropy,dmcRow,det,negPLogP,log2]
  rw [rate,det_det]
  change mutualInfo ((det id).joint U) = _
  rw [mutualInfo,dmc_joint_fst,dmc_joint_shannonEntropy,hs]
  simp [hz,hu]

theorem single_eq (W : DMC X Y) (E : DMC X Z) (c : ℝ)
    (ub : ∀ {M : Type} [Fintype M] (P : ProbDist M) (T : DMC M X), rate P T W - rate P T E ≤ c)
    {M : Type} [Fintype M] (P : ProbDist M) (T : DMC M X)
    (attain : rate P T W - rate P T E = c) :
    single W E = c := by
  unfold single
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨M,inferInstance,P,T,attain.symm⟩
  · rintro _ ⟨U,i,Q,R,rfl⟩; exact ub Q R

def projBit := proj (A := fun _ : Fin 2 => Bool) (B := fun _ => Bool)
  ProbDist.uniform components

lemma proj_single (d : Erasure) (j : Fin 2) :
    single (bec d) (projBit j) = 1/2 - d.δ := by
  refine single_eq _ _ _ ?_ (ProbDist.uniform (α := Bool)) (det id) ?_
  · intro M _ P T
    rw [bec_rate,projBit,component_rate]
    have hb : rate P T (det id) ≤ 1 := one_bit _ _
    nlinarith [d.hi]
  · rw [bec_rate,projBit,component_rate,fair_bit]; ring

lemma selector_single (d : Erasure) (j : Fin 2) :
    single (legit d j) selector = 1/2 - d.δ := by
  let ins : Bool → Pair := fun b i => if i = j then b else false
  refine single_eq _ _ _ ?_ (ProbDist.uniform (α := Bool)) (det ins) ?_
  · intro M _ P T
    rw [legit_rate,selector_rate]
    have hb : rate P T (readBit j) ≤ 1 := one_bit _ _
    have hl (i : Fin 2) : 0 ≤ rate P T (readBit i) := mutualInfo_nonneg _
    fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] at * <;> nlinarith [d.hi,hl 0,hl 1]
  · rw [legit_rate,selector_rate]
    have hh (i : Fin 2) : rate ProbDist.uniform (det ins) (readBit i) =
        if i = j then 1 else 0 := by
      rw [rate,readBit,det_det]
      split
      next h => simpa [ins,h,rate,det_det] using fair_bit
      next h =>
        have hh := const_zero (ProbDist.uniform (α := Bool)) (det id) false
        simpa [ins,h,rate,det_det] using hh
    rw [hh,hh,hh]
    fin_cases j <;> norm_num <;> ring

open Classical in
def taggedPost (D : S → DMC Y Z) : DMC (S × Y) (S × Z) where
  trans y z := if y.1 = z.1 then (D y.1).trans y.2 z.2 else 0
  nonneg _ _ := by split; exact DMC.nonneg _ _ _; exact le_rfl
  sum_one y := by
    rw [Fintype.sum_prod_type,Finset.sum_eq_single y.1]
    · simp [DMC.sum_one]
    · intro s _ hs; simp [Ne.symm hs]
    · simp

lemma tag_post (q : ProbDist S) (V : S → DMC X Y) (D : S → DMC Y Z) :
    dmcComp (tag q V) (taggedPost D) = tag q (fun s => dmcComp (V s) (D s)) := by
  classical
  apply ext; intro x z
  rcases z with ⟨s,b⟩
  simp only [dmcComp,tag,taggedPost,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp [Finset.mul_sum,mul_assoc]
  · intro t _ ht; simp [ht]
  · simp

lemma tag_map (q : ProbDist S) (V : S → DMC X Y) (f : S → Y → Z) :
    dmcComp (tag q V) (det fun z => (z.1,f z.1 z.2)) =
      tag q (fun s => dmcComp (V s) (det (f s))) := by
  have h : det (fun z : S × Y => (z.1,f z.1 z.2)) =
      taggedPost (fun s => det (f s)) := by
    classical
    apply ext; rintro ⟨s,y⟩ ⟨t,z⟩
    by_cases h : s = t <;> simp [det,taggedPost,h]
  rw [h,tag_post]

theorem degradation (d : Erasure) :
    dmcComp selector (taggedPost (fun _ => bec d)) = tag ProbDist.uniform (legit d) := by
  rw [selector,tag_post]
  simp only [readBit,det_comp]
  rfl

lemma padded_state (s : Fin 2) :
    parallel (A := fun _ : Fin 2 => Bool) (B := fun _ => Bool) (components s) =
      det (fun x : Pair => fun i => mask i s (x s)) := by
  apply ext; intro x y
  fin_cases s <;> simp only [parallel,bundle,components,lift,det,Fin.sum_univ_two]
  all_goals
    have he (a : Pair) : a = y ↔ a 0 = y 0 ∧ a 1 = y 1 := by
      constructor
      · intro h; simp [h]
      · intro h; funext i; fin_cases i; exact h.1; exact h.2
    simp [he,mask,ite_and] <;> split_ifs <;> rfl

theorem selector_capacity (d : Erasure) (ck : CK) (code : Coding) :
    capacity (legit d) selector = 1/2 - d.δ := by
  let f := fun s b i => mask i s b
  let g := fun (s : Fin 2) (y : Pair) => y s
  have hf : dmcComp selector (det fun z => (z.1,f z.1 z.2)) = padded := by
    rw [selector,tag_map,padded,eve]
    simp only [readBit,det_det,padded_state,f]
  have hg : dmcComp padded (det fun z => (z.1,g z.1 z.2)) = selector := by
    rw [padded,eve,tag_map,selector]
    simp only [padded_state,det_det,g,mask,ite_true]
    rfl
  rw [capacity_relabel _ _ _ _ _ hf hg]
  unfold legit padded
  rw [parallel_capacity _ _ _ ck code]
  change Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 =>
    single (bec d) (projBit j)) = _
  simp [proj_single]

/-- No finite conical combination of the two single-letter advantages
can be strictly positive in both coordinates. -/
theorem mixture_cone (d : Erasure) {ι : Type} [Fintype ι]
    {U : ι → Type} [∀ i, Fintype (U i)] (P : ∀ i, ProbDist (U i))
    (T : ∀ i, DMC (U i) Pair) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ¬ ∀ j : Fin 2, 0 < ∑ i, a i *
      (rate (P i) (T i) (legit d j) - rate (P i) (T i) selector) := by
  intro h
  have hp := add_pos (h 0) (h 1)
  rw [← Finset.sum_add_distrib] at hp
  apply hp.not_ge
  apply Finset.sum_nonpos
  intro i _
  rw [← mul_add]
  apply mul_nonpos_of_nonneg_of_nonpos (ha i)
  obtain ⟨he,hu,_⟩ := mixture_domination d (P i) (T i)
  linarith

theorem mixture_capacity (d : Erasure) (ck : CK) (code : Coding) :
    capacity (legit d) selector = 1/2 - d.δ ∧
    (∀ j, single (legit d j) selector = 1/2 - d.δ) ∧ 0 < 1/2 - d.δ :=
  ⟨selector_capacity d ck code,selector_single d,sub_pos.mpr d.hi⟩

open Lean in
run_cmd do
  for n in #[``det_det, ``const_zero, ``tag_rate, ``bec_rate, ``component_rate, ``legit_rate, ``selector_rate, ``mixture_domination, ``one_bit, ``fair_bit, ``single_eq, ``proj_single, ``selector_single, ``tag_post, ``tag_map, ``degradation, ``padded_state, ``selector_capacity, ``mixture_cone, ``mixture_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Parallel
end
