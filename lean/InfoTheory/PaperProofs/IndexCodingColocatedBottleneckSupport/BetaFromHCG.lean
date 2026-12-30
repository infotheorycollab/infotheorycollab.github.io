import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ClosureFirst
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StableRE
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Promised
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialEquivalence
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimDistance
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset Metric Filter Topology

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render UpperCut
namespace BetaFromHCG

def sideMask (g : Digraph) (i : ℕ) : ℕ :=
  ((List.range (count g)).filter (fun j => decide (j ≠ i ∧ (i, j) ∈ g.2))).foldl
    (fun acc j => CertGadget.join (count g) acc (2 ^ j)) 0

lemma prim_sideMask : Primrec₂ sideMask := by
  unfold sideMask
  have hmem : PrimrecPred (fun z : (Digraph × ℕ) × ℕ => z.2 ≠ z.1.2 ∧ (z.1.2, z.2) ∈ z.1.1.2) :=
    (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).not.and
      (CertRec.member.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hfilt : Primrec (fun z : Digraph × ℕ =>
      (List.range (count z.1)).filter (fun j => decide (j ≠ z.2 ∧ (z.2, j) ∈ z.1.2))) :=
    CertGadget.prim_filter (p := fun (z : Digraph × ℕ) j => j ≠ z.2 ∧ (z.2, j) ∈ z.1.2)
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))) hmem
  have hstep : Primrec₂ (fun (z : Digraph × ℕ) (p : ℕ × ℕ) =>
      CertGadget.join (count z.1) p.2 (2 ^ p.1)) :=
    (CertGadget.prim_join
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
      (CertGadget.p2.comp (Primrec.fst.comp Primrec.snd))).to₂
  have hfold := Primrec.list_foldr (Primrec.list_reverse.comp hfilt) (Primrec.const 0) hstep
  exact hfold.to₂.of_eq fun g i => by
    have : ∀ (xs : List ℕ) (a : ℕ),
        xs.foldr (fun j acc => CertGadget.join (count g) acc (2 ^ j)) a =
        xs.reverse.foldl (fun acc j => CertGadget.join (count g) acc (2 ^ j)) a := by
      intro xs
      induction xs with
      | nil => intro a; rfl
      | cons x xs ih =>
        intro a
        simp only [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih]
    simpa [sideMask] using (this ((List.range (count g)).filter
      (fun j => decide (j ≠ i ∧ (i, j) ∈ g.2))).reverse 0).symm

lemma testBit_foldl_join (n : ℕ) (l : List ℕ) (init : ℕ) (hinit : init < 2 ^ n) (k : ℕ) :
    (l.foldl (fun acc j => CertGadget.join n acc (2 ^ j)) init).testBit k =
      if k < n then init.testBit k || l.any (fun j => decide (j = k)) else false := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.any_nil, Bool.or_false]
    split_ifs with hk
    · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hinit (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
  | cons a l ih =>
    simp only [List.foldl_cons, List.any_cons]
    have hlt : CertGadget.join n init (2 ^ a) < 2 ^ n := Nat.mod_lt _ (by positivity)
    rw [ih _ hlt]
    split_ifs with hk
    · have hj : (CertGadget.join n init (2 ^ a)).testBit k =
          (init.testBit k || (2 ^ a).testBit k) := by
        simp [CertGadget.join, Nat.testBit_mod_two_pow, hk, Nat.testBit_or]
      rw [hj, Nat.testBit_two_pow]
      cases init.testBit k <;> cases decide (a = k) <;> cases l.any (fun j => decide (j = k)) <;> rfl
    · rfl

lemma sideMask_eq_bits (g : Digraph) (i : Fin (count g)) :
    sideMask g i.val = CertGadget.bits (Region.known (inst g) i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold sideMask
  rw [testBit_foldl_join (count g) _ 0 (by positivity) k]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hk : k < count g
  · rw [if_pos hk, Bool.eq_iff_iff, List.any_eq_true, CertGadget.mem_bits (Region.known (inst g) i) ⟨k, hk⟩]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq,
      Region.known, mem_filter, mem_univ, true_and, inst, ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨j, ⟨_, hne, hmem⟩, rfl⟩
      exact ⟨fun h => hne h.symm, hmem⟩
    · rintro ⟨hne, hmem⟩
      exact ⟨k, ⟨hk, fun h => hne h.symm, hmem⟩, rfl⟩
  · rw [if_neg hk]
    symm
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (CertGadget.bits_lt _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))

lemma bits_lift {n : ℕ} (A : Finset (Fin n)) :
    CertGadget.bits (IC.lift A) = CertGadget.bits A := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
    rw [Bool.eq_iff_iff, CertGadget.mem_bits (IC.lift A) ⟨k, hk1⟩,
      CertGadget.mem_bits A ⟨k, hk⟩]
    simp only [IC.lift, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨j, hj, heq⟩
      have hval : j.val = k := congrArg Fin.val heq
      have hj' : j = ⟨k, hk⟩ := Fin.ext hval
      rwa [← hj']
    · intro h
      exact ⟨⟨k, hk⟩, h, rfl⟩
  · have h1 : (CertGadget.bits A).testBit k = false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (CertGadget.bits_lt A) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))
    rw [h1]
    by_cases hk1 : k < n + 1
    · rw [Bool.eq_false_iff]
      intro hmem
      have hm := (CertGadget.mem_bits (IC.lift A) ⟨k, hk1⟩).mp hmem
      simp only [IC.lift, Finset.mem_map, Fin.castSuccEmb_apply] at hm
      obtain ⟨j, _, heq⟩ := hm
      have : j.val = k := congrArg Fin.val heq
      omega
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (CertGadget.bits_lt _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk1)))

lemma bits_insert_last {n : ℕ} (A : Finset (Fin n)) :
    CertGadget.bits (insert (Fin.last n) (IC.lift A)) =
      CertGadget.join (n + 1) (2 ^ n) (CertGadget.bits A) := by
  rw [← singleton_union, CertGadget.bits_union, CertGadget.bits_one, Fin.val_last, bits_lift]

/-- Tolerance test for a rational point `v` to be `δ`-feasible for `Region.fixed (inst g)`
with objective `≤ p/(q+1) + δ`, where `δ = 1/(k+1)`. -/
def feasibleAt (g : Digraph) (p q k : ℕ) (v : Radial.Point) : Prop :=
  let n := count g
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  (∀ i < n, |Screening.read v (2 ^ i) - 1| ≤ δ) ∧
  |Screening.read v (2 ^ n - 1) - n| ≤ δ ∧
  |Screening.read v (2 ^ (n + 1) - 1) - n| ≤ δ ∧
  (∀ i < n, |Screening.read v (CertGadget.join (n + 1) (2 ^ n) (CertGadget.join n (2 ^ i) (sideMask g i))) -
      Screening.read v (CertGadget.join (n + 1) (2 ^ n) (sideMask g i))| ≤ 2 * δ) ∧
  Screening.read v (2 ^ n) ≤ (p : ℝ) / ((q + 1 : ℕ) : ℝ) + δ

lemma prim_feasibleAt : PrimrecPred (fun z : (UpperCut.Query × ℕ) × Radial.Point =>
    feasibleAt z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) := by
  let Z := (UpperCut.Query × ℕ) × Radial.Point
  have hg : Primrec (fun z : Z => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hp : Primrec (fun z : Z => z.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hq : Primrec (fun z : Z => z.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hk : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hv : Primrec (fun z : Z => z.2) := Primrec.snd
  have hn : Primrec (fun z : Z => count z.1.1.1) := Primrec.succ.comp (Primrec.fst.comp hg)
  have hδ : Screening.At (fun z : Z => z.1.2 + 1) (fun z : Z => 1 / ((z.1.2 + 1 : ℕ) : ℝ)) :=
    ⟨Primrec.succ.comp hk, fun _ => Nat.succ_pos _, fun _ => 1, fun _ => 0,
      Primrec.const (1 : ℕ), Primrec.const (0 : ℕ), fun _ => by simp⟩
  have hN : Screening.At (fun _ : Z => 1) (fun z : Z => (count z.1.1.1 : ℝ)) := by
    have h := Screening.At.frac hn (Primrec.const 0)
    simpa using h
  have hpq : Screening.At (fun z : Z => z.1.1.2.2 + 1)
      (fun z : Z => (z.1.1.2.1 : ℝ) / ((z.1.1.2.2 + 1 : ℕ) : ℝ)) :=
    ⟨Primrec.succ.comp hq, fun _ => Nat.succ_pos _, _, _, hp, Primrec.const 0, fun _ => by simp⟩
  have habs {α : Type} [Primcodable α] {d1 d2 d3 : α → ℕ} {f1 f2 f3 : α → ℝ}
      (a1 : Screening.At d1 f1) (a2 : Screening.At d2 f2) (a3 : Screening.At d3 f3) :
      PrimrecPred (fun x => |f1 x - f2 x| ≤ f3 x) := by
    refine ((a1.le (a2.add a3)).and (a2.le (a1.add a3))).of_eq fun x => ?_
    rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
  -- Condition 1: ∀ i < n, |read v (2^i) - 1| ≤ δ
  have hc1 : PrimrecPred (fun z : Z => ∀ i < count z.1.1.1,
      |Screening.read z.2 (2 ^ i) - 1| ≤ 1 / ((z.1.2 + 1 : ℕ) : ℝ)) := by
    apply CertRec.allLt hn
    exact habs (Screening.at_read (hv.comp Primrec.fst) (CertGadget.p2.comp Primrec.snd))
      ⟨Primrec.const 1, fun _ => Nat.one_pos, _, _, Primrec.const 1, Primrec.const 0, fun _ => by simp⟩
      ⟨Primrec.succ.comp (hk.comp Primrec.fst), fun _ => Nat.succ_pos _, _, _,
        Primrec.const 1, Primrec.const 0, fun _ => by simp⟩
  -- Condition 2: |read v (2^n - 1) - n| ≤ δ
  have hc2 := habs (Screening.at_read hv (CertGadget.prim_top.comp hn)) hN hδ
  -- Condition 3: |read v (2^(n+1) - 1) - n| ≤ δ
  have hc3 := habs (Screening.at_read hv (CertGadget.prim_top.comp (Primrec.succ.comp hn))) hN hδ
  -- Condition 4: ∀ i < n, |read v (join (n+1) (2^n) (join n (2^i) (sideMask g i))) - ...| ≤ 2*δ
  have hc4 : PrimrecPred (fun z : Z => ∀ i < count z.1.1.1,
      |Screening.read z.2 (CertGadget.join (count z.1.1.1 + 1) (2 ^ count z.1.1.1)
          (CertGadget.join (count z.1.1.1) (2 ^ i) (sideMask z.1.1.1 i))) -
        Screening.read z.2 (CertGadget.join (count z.1.1.1 + 1) (2 ^ count z.1.1.1)
          (sideMask z.1.1.1 i))| ≤
        2 * (1 / ((z.1.2 + 1 : ℕ) : ℝ))) := by
    apply CertRec.allLt hn
    have hn' : Primrec (fun x : Z × ℕ => count x.1.1.1.1) := hn.comp Primrec.fst
    have hsm : Primrec (fun x : Z × ℕ => sideMask x.1.1.1.1 x.2) :=
      prim_sideMask.comp (hg.comp Primrec.fst) Primrec.snd
    have hbase : Primrec (fun x : Z × ℕ =>
        CertGadget.join (count x.1.1.1.1 + 1) (2 ^ count x.1.1.1.1) (sideMask x.1.1.1.1 x.2)) :=
      CertGadget.prim_join (Primrec.succ.comp hn') (CertGadget.p2.comp hn') hsm
    have htop : Primrec (fun x : Z × ℕ =>
        CertGadget.join (count x.1.1.1.1 + 1) (2 ^ count x.1.1.1.1)
          (CertGadget.join (count x.1.1.1.1) (2 ^ x.2) (sideMask x.1.1.1.1 x.2))) :=
      CertGadget.prim_join (Primrec.succ.comp hn') (CertGadget.p2.comp hn')
        (CertGadget.prim_join hn' (CertGadget.p2.comp Primrec.snd) hsm)
    have h2δ : Screening.At (fun x : Z × ℕ => x.1.1.2 + 1)
        (fun x : Z × ℕ => 2 * (1 / ((x.1.1.2 + 1 : ℕ) : ℝ))) :=
      ⟨Primrec.succ.comp (hk.comp Primrec.fst), fun _ => Nat.succ_pos _, _, _,
        Primrec.const 2, Primrec.const 0, fun _ => by simp [div_eq_mul_inv]⟩
    exact habs (Screening.at_read (hv.comp Primrec.fst) htop)
      (Screening.at_read (hv.comp Primrec.fst) hbase) h2δ
  -- Condition 5: read v (2^n) ≤ p/(q+1) + δ
  have hc5 := (Screening.at_read hv (CertGadget.p2.comp hn)).le (hpq.add hδ)
  exact hc1.and (hc2.and (hc3.and (hc4.and hc5)))

lemma feasibleAt_of_close {g : Digraph} {p q k : ℕ} {h : Space (count g + 1)}
    {v : Radial.Point} (hf : h ∈ Region.fixed (inst g))
    (hc : Region.costY h ≤ (p : ℝ) / ((q + 1 : ℕ) : ℝ))
    (hd : dist h (codePoint (count g) v) ≤ 1 / ((k + 1 : ℕ) : ℝ)) :
    feasibleAt g p q k v := by
  let n := count g
  let δ : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hδ : 0 ≤ δ := by positivity
  have hdist (A : Finset (Fin (n + 1))) :
      |codePoint n v A - h A| ≤ δ := by
    have := (dist_pi_le_iff hδ).mp hd A
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this
  have hread (A : Finset (Fin (n + 1))) :
      Screening.read v (CertGadget.bits A) = codePoint n v A := by
    have h := Radial.mask n v ⟨CertGadget.bits A, CertGadget.bits_lt A⟩
    rw [CertGadget.mask_bits] at h
    exact h.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    let i' : Fin n := ⟨i, hi⟩
    have hb : CertGadget.bits (IC.lift ({i'} : Finset (Fin n))) = 2 ^ i := by
      rw [bits_lift, CertGadget.bits_one]
    rw [← hb, hread]
    have h1 : h (IC.lift {i'}) = 1 := hf.1.2.1 i'
    simpa [h1, δ] using hdist (IC.lift {i'})
  · have hb : CertGadget.bits (IC.lift (univ : Finset (Fin n))) = 2 ^ n - 1 := by
      rw [bits_lift, CertGadget.bits_top]; rfl
    rw [← hb, hread]
    have h1 : h (IC.lift univ) = n := hf.1.2.2.1
    rw [← h1]
    exact hdist _
  · have hb : CertGadget.bits (univ : Finset (Fin (n + 1))) = 2 ^ (n + 1) - 1 := by
      rw [CertGadget.bits_top]; rfl
    rw [← hb, hread]
    have h1 : h univ = n := hf.2.trans hf.1.2.2.1
    rw [← h1]
    exact hdist _
  · intro i hi
    let i' : Fin n := ⟨i, hi⟩
    let K := Region.known (inst g) i'
    have hb1 : CertGadget.bits (insert (Fin.last n) (IC.lift K)) =
        CertGadget.join (n + 1) (2 ^ n) (sideMask g i) := by
      rw [bits_insert_last, sideMask_eq_bits g i']
    have hb2 : CertGadget.bits (insert (Fin.last n) (IC.lift (insert i' K))) =
        CertGadget.join (n + 1) (2 ^ n) (CertGadget.join n (2 ^ i) (sideMask g i)) := by
      rw [bits_insert_last, ← singleton_union, CertGadget.bits_union, CertGadget.bits_one,
        sideMask_eq_bits g i']
    rw [← hb2, ← hb1, hread, hread]
    have heq : h (insert (Fin.last n) (IC.lift (insert i' K))) =
        h (insert (Fin.last n) (IC.lift K)) := by
      have ha := hf.1.2.2.2 i'
      simp only [IC.after, contract_apply] at ha
      linarith
    have d1 := hdist (insert (Fin.last n) (IC.lift (insert i' K)))
    have d2 := hdist (insert (Fin.last n) (IC.lift K))
    rw [abs_le] at d1 d2 ⊢
    constructor <;> linarith
  · have hb : CertGadget.bits ({Fin.last n} : Finset (Fin (n + 1))) = 2 ^ n := by
      rw [CertGadget.bits_one, Fin.val_last]
    rw [← hb, hread]
    have d1 := hdist {Fin.last n}
    rw [abs_le] at d1
    unfold Region.costY at hc
    linarith

set_option maxHeartbeats 800000 in
lemma beta_lower_re (hden : ∀ m, 0 < m → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density m)
    (hh : Radial.HCG) :
    REPred (fun x : UpperCut.Query => (x.2.1 : ℝ) / ((x.2.2 + 1 : ℕ) : ℝ) < rate x.1) := by
  obtain ⟨out, hout, hcor⟩ := hh
  let test : UpperCut.Query × ℕ → Prop := fun z =>
    ∀ v ∈ out (count z.1.1, count z.1.1, 0, z.2), ¬ feasibleAt z.1.1 z.1.2.1 z.1.2.2 z.2 v
  have hcomp : ComputablePred test := by
    have hP : PrimrecPred (fun z : (UpperCut.Query × ℕ) × List Radial.Point =>
        ∀ v ∈ z.2, ¬ feasibleAt z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2 v) :=
      CertGadget.allList Primrec.snd (prim_feasibleAt.not.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have hreq : Computable (fun z : UpperCut.Query × ℕ => (count z.1.1, count z.1.1, 0, z.2)) := by
      have hn : Computable (fun z : UpperCut.Query × ℕ => count z.1.1) :=
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
      exact hn.pair (hn.pair ((Computable.const 0).pair Computable.snd))
    exact (hP.decide.to_comp.comp (Computable.id.pair (hout.comp hreq))).computablePred.of_eq
      fun z => by simp [test]
  apply (re_exists_nat hcomp.to_re).of_eq
  rintro ⟨g, p, q⟩
  let n := count g
  have hcf := Region.closure_first (inst g) (hden (n + 1) (Nat.succ_pos _))
  obtain ⟨hmin, hmin_mem, hmin_eq⟩ := hcf.2.2.2.2.2.2.1.1
  constructor
  · rintro ⟨k, hk⟩
    -- Any h in fixed (inst g) has a point v in out (n, n, 0, k) within 1/(k+1)
    by_contra! hle
    have htrunc : hmin ∈ Radial.truncation (n + 1) (n : ℝ) := by
      refine ⟨hmin_mem.1.1, ?_⟩
      rw [hmin_mem.2, hmin_mem.1.2.2.1]
    obtain ⟨hne, hhd⟩ := hcor n n 0 k
    simp only [Nat.cast_zero, zero_add, div_one] at hhd
    have hhd' : hausdorffDist (Radial.truncation (n + 1) (n : ℝ))
        (codePoint n '' {v | v ∈ out (n, n, 0, k)}) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hhd
    have hfin : (codePoint n '' {v | v ∈ out (n, n, 0, k)}).Finite :=
      (out (n, n, 0, k)).finite_toSet.image _
    have hdist_le : infDist hmin (codePoint n '' {v | v ∈ out (n, n, 0, k)}) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      have hne_t : (Radial.truncation (n + 1) (n : ℝ)).Nonempty := ⟨hmin, htrunc⟩
      have hbdd_t := (Radial.compact (n + 1) (n : ℝ)).isBounded
      have hbdd_f := hfin.isBounded
      exact (infDist_le_hausdorffDist_of_mem htrunc (hausdorffEDist_ne_top_of_nonempty_of_bounded
        hne_t hne hbdd_t hbdd_f)).trans hhd'
    obtain ⟨y, hy, hy_eq⟩ := hfin.isCompact.exists_infDist_eq_dist hne hmin
    obtain ⟨v, hv, rfl⟩ := hy
    have hclose : dist hmin (codePoint n v) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← hy_eq]; exact hdist_le
    exact hk v hv (feasibleAt_of_close hmin_mem (by rw [hmin_eq]; exact hle) hclose)
  · intro hlt
    by_contra! hall
    have hex : ∀ k, ∃ v ∈ out (n, n, 0, k), feasibleAt g p q k v := fun k => by
      have := hall k
      simp only [test, not_forall, not_not] at this
      obtain ⟨w, hw, hfw⟩ := this
      exact ⟨w, hw, hfw⟩
    choose v hv hfeas using hex
    -- For each k, pick u k ∈ truncation (n+1) n within 1/(k+1) of codePoint n (v k)
    have hu_ex : ∀ k, ∃ u ∈ Radial.truncation (n + 1) (n : ℝ),
        dist (codePoint n (v k)) u ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      intro k
      obtain ⟨hne, hhd⟩ := hcor n n 0 k
      simp only [Nat.cast_zero, zero_add, div_one] at hhd
      have hcomp_t : IsCompact (Radial.truncation (n + 1) (n : ℝ)) := Radial.compact (n + 1) n
      have hne_t : (Radial.truncation (n + 1) (n : ℝ)).Nonempty :=
        ⟨0, almostEntropic_zero _, Nat.cast_nonneg _⟩
      have hfin : (codePoint n '' {w | w ∈ out (n, n, 0, k)}).Finite :=
        (out (n, n, 0, k)).finite_toSet.image _
      obtain ⟨u, hu, hu_eq⟩ := hcomp_t.exists_infDist_eq_dist hne_t (codePoint n (v k))
      refine ⟨u, hu, ?_⟩
      rw [← hu_eq]
      have hmem : codePoint n (v k) ∈ codePoint n '' {w | w ∈ out (n, n, 0, k)} :=
        ⟨v k, hv k, rfl⟩
      rw [hausdorffDist_comm] at hhd
      have hhd' : hausdorffDist (codePoint n '' {w | w ∈ out (n, n, 0, k)})
          (Radial.truncation (n + 1) (n : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hhd
      exact (infDist_le_hausdorffDist_of_mem hmem (hausdorffEDist_ne_top_of_nonempty_of_bounded
        hne hne_t hfin.isBounded hcomp_t.isBounded)).trans hhd'
    choose u hu hdu using hu_ex
    obtain ⟨u0, hu0, φ, hφ, hlim⟩ := (Radial.compact (n + 1) (n : ℝ)).tendsto_subseq hu
    -- Then codePoint n (v (φ k)) also tends to u0
    have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / (((φ k) + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
      exact (h1.comp hφ.tendsto_atTop).congr fun k => by simp [Function.comp, Nat.cast_add, Nat.cast_one]
    have hv_lim : Tendsto (fun k => codePoint n (v (φ k))) atTop (nhds u0) := by
      rw [Metric.tendsto_nhds] at hlim ⊢
      intro ε hε
      have h1 := hlim (ε / 2) (half_pos hε)
      have h2 := (Metric.tendsto_nhds.mp hzero) (ε / 2) (half_pos hε)
      filter_upwards [h1, h2] with k hk1 hk2
      have hk2' : (1 : ℝ) / (((φ k) + 1 : ℕ) : ℝ) < ε / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
        exact hk2
      change dist (u (φ k)) u0 < ε / 2 at hk1
      exact (dist_triangle _ (u (φ k)) u0).trans_lt (by linarith [hdu (φ k), hk1, hk2'])
    have hread (k : ℕ) (A : Finset (Fin (n + 1))) :
        Screening.read (v k) (CertGadget.bits A) = codePoint n (v k) A := by
      have h := Radial.mask n (v k) ⟨CertGadget.bits A, CertGadget.bits_lt A⟩
      rw [CertGadget.mask_bits] at h
      exact h.symm
    have hcoord (A : Finset (Fin (n + 1))) :
        Tendsto (fun k => codePoint n (v (φ k)) A) atTop (nhds (u0 A)) :=
      (continuous_apply A).continuousAt.tendsto.comp hv_lim
    -- Show u0 ∈ Region.fixed (inst g) and costY u0 ≤ p/(q+1)
    have hu0_fixed : u0 ∈ Region.fixed (inst g) := by
      refine ⟨⟨hu0.1, ?_, ?_, ?_⟩, ?_⟩
      · intro i
        have h1 : ∀ k, |codePoint n (v (φ k)) (IC.lift {i}) - 1| ≤
            1 / (((φ k) + 1 : ℕ) : ℝ) := fun k => by
          have hb : CertGadget.bits (IC.lift ({i} : Finset (Fin n))) = 2 ^ i.val := by
            rw [bits_lift, CertGadget.bits_one]
          rw [← hread, hb]
          exact (hfeas (φ k)).1 i.val i.isLt
        have hlim' := ((hcoord (IC.lift {i})).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        have hle0 : |u0 (IC.lift {i}) - 1| ≤ 0 := le_of_tendsto_of_tendsto hlim' hzero (Eventually.of_forall h1)
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
      · have h1 : ∀ k, |codePoint n (v (φ k)) (IC.lift univ) - n| ≤
            1 / (((φ k) + 1 : ℕ) : ℝ) := fun k => by
          have hb : CertGadget.bits (IC.lift (univ : Finset (Fin n))) = 2 ^ n - 1 := by
            rw [bits_lift, CertGadget.bits_top]; rfl
          rw [← hread, hb]
          exact (hfeas (φ k)).2.1
        have hlim' := ((hcoord (IC.lift univ)).sub (tendsto_const_nhds (x := (n : ℝ)))).abs
        have hle0 : |u0 (IC.lift univ) - n| ≤ 0 := le_of_tendsto_of_tendsto hlim' hzero (Eventually.of_forall h1)
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
      · intro i
        let K := Region.known (inst g) i
        have hb1 : CertGadget.bits (insert (Fin.last n) (IC.lift K)) =
            CertGadget.join (n + 1) (2 ^ n) (sideMask g i.val) := by
          rw [bits_insert_last, sideMask_eq_bits g i]
        have hb2 : CertGadget.bits (insert (Fin.last n) (IC.lift (insert i K))) =
            CertGadget.join (n + 1) (2 ^ n) (CertGadget.join n (2 ^ i.val) (sideMask g i.val)) := by
          rw [bits_insert_last, ← singleton_union, CertGadget.bits_union, CertGadget.bits_one,
            sideMask_eq_bits g i]
        have h1 : ∀ k, |codePoint n (v (φ k)) (insert (Fin.last n) (IC.lift (insert i K))) -
            codePoint n (v (φ k)) (insert (Fin.last n) (IC.lift K))| ≤
            2 * (1 / (((φ k) + 1 : ℕ) : ℝ)) := fun k => by
          rw [← hread, ← hread, hb1, hb2]
          exact (hfeas (φ k)).2.2.2.1 i.val i.isLt
        have hlim' := ((hcoord (insert (Fin.last n) (IC.lift (insert i K)))).sub
          (hcoord (insert (Fin.last n) (IC.lift K)))).abs
        have h2z : Tendsto (fun k : ℕ => 2 * ((1 : ℝ) / (((φ k) + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
          simpa using hzero.const_mul 2
        have hle0 : |u0 (insert (Fin.last n) (IC.lift (insert i K))) -
            u0 (insert (Fin.last n) (IC.lift K))| ≤ 0 :=
          le_of_tendsto_of_tendsto hlim' h2z (Eventually.of_forall h1)
        have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
        simp only [IC.after, contract_apply]
        linarith
      · have h1 : ∀ k, |codePoint n (v (φ k)) univ - n| ≤
            1 / (((φ k) + 1 : ℕ) : ℝ) := fun k => by
          have hb : CertGadget.bits (univ : Finset (Fin (n + 1))) = 2 ^ (n + 1) - 1 := by
            rw [CertGadget.bits_top]; rfl
          rw [← hread, hb]
          exact (hfeas (φ k)).2.2.1
        have hlim' := ((hcoord univ).sub (tendsto_const_nhds (x := (n : ℝ)))).abs
        have hle0 : |u0 univ - n| ≤ 0 := le_of_tendsto_of_tendsto hlim' hzero (Eventually.of_forall h1)
        have hu0_univ : u0 univ = n := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
        have h1' : ∀ k, |codePoint n (v (φ k)) (IC.lift univ) - n| ≤
            1 / (((φ k) + 1 : ℕ) : ℝ) := fun k => by
          have hb : CertGadget.bits (IC.lift (univ : Finset (Fin n))) = 2 ^ n - 1 := by
            rw [bits_lift, CertGadget.bits_top]; rfl
          rw [← hread, hb]
          exact (hfeas (φ k)).2.1
        have hlim'' := ((hcoord (IC.lift univ)).sub (tendsto_const_nhds (x := (n : ℝ)))).abs
        have hle0' : |u0 (IC.lift univ) - n| ≤ 0 := le_of_tendsto_of_tendsto hlim'' hzero (Eventually.of_forall h1')
        have hu0_bef : u0 (IC.lift univ) = n := sub_eq_zero.mp (abs_nonpos_iff.mp hle0')
        exact hu0_univ.trans hu0_bef.symm
    have hu0_cost : Region.costY u0 ≤ (p : ℝ) / ((q + 1 : ℕ) : ℝ) := by
      have h1 : ∀ k, codePoint n (v (φ k)) {Fin.last n} ≤
          (p : ℝ) / ((q + 1 : ℕ) : ℝ) + 1 / (((φ k) + 1 : ℕ) : ℝ) := fun k => by
        have hb : CertGadget.bits ({Fin.last n} : Finset (Fin (n + 1))) = 2 ^ n := by
          rw [CertGadget.bits_one, Fin.val_last]
        rw [← hread, hb]
        exact (hfeas (φ k)).2.2.2.2
      have hlim_rhs : Tendsto (fun k : ℕ => (p : ℝ) / ((q + 1 : ℕ) : ℝ) +
          1 / (((φ k) + 1 : ℕ) : ℝ)) atTop (nhds ((p : ℝ) / ((q + 1 : ℕ) : ℝ))) := by
        simpa using tendsto_const_nhds.add hzero
      exact le_of_tendsto_of_tendsto (hcoord {Fin.last n}) hlim_rhs (Eventually.of_forall h1)
    have hbeta_le : rate g ≤ Region.costY u0 := hcf.2.2.2.2.2.2.1.2 ⟨u0, hu0_fixed, rfl⟩
    linarith

lemma re_or {α : Type} [Primcodable α] {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) :
    REPred (fun x => P x ∨ Q x) := by
  obtain ⟨a, ha, hPa⟩ := re_iff_stage.mp hP
  obtain ⟨b, hb, hQb⟩ := re_iff_stage.mp hQ
  apply re_iff_stage.mpr
  refine ⟨fun x k => a x k || b x k, Primrec.or.to_comp.comp ha hb, fun x => ?_⟩
  simp only [Bool.or_eq_true, exists_or, hPa, hQb]

lemma re_and {α : Type} [Primcodable α] {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) :
    REPred (fun x => P x ∧ Q x) := by
  obtain ⟨a, ha, hPa⟩ := re_iff_stage.mp hP
  obtain ⟨b, hb, hQb⟩ := re_iff_stage.mp hQ
  apply re_iff_stage.mpr
  refine ⟨fun x k => a x (Nat.unpair k).1 && b x (Nat.unpair k).2,
    Primrec.and.to_comp.comp
      (ha.comp Computable.fst (Primrec.fst.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd)))
      (hb.comp Computable.fst (Primrec.snd.to_comp.comp (Primrec.unpair.to_comp.comp Computable.snd))),
    fun x => ?_⟩
  rw [hPa, hQb]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    exact ⟨Nat.pair k1 k2, by simp [Nat.unpair_pair, hk1, hk2]⟩
  · rintro ⟨k, hk1, hk2⟩
    exact ⟨⟨_, hk1⟩, ⟨_, hk2⟩⟩

/-- Combine `UpperCut.upper_re` with any strict rational lower-cut `REPred`
to obtain `Render.uniform`. -/
theorem uniform_of_lower_re
    (hlower : REPred (fun x : UpperCut.Query => (x.2.1 : ℝ) / ((x.2.2 + 1 : ℕ) : ℝ) < rate x.1)) :
    Render.uniform := by
  let fY : Render.Input → UpperCut.Query := fun x =>
    (x.1, x.2.1 * (x.2.2.2 + 1) + (x.2.2.1 + 1), (x.2.2.1 + 1) * (x.2.2.2 + 1) - 1)
  let fN : Render.Input → UpperCut.Query := fun x =>
    (x.1, x.2.1 * (x.2.2.2 + 1) - (x.2.2.1 + 1), (x.2.2.1 + 1) * (x.2.2.2 + 1) - 1)
  have hfY : Primrec fY := by
    have hp : Primrec (fun x : Render.Input => x.2.1) := Primrec.fst.comp Primrec.snd
    have hq : Primrec (fun x : Render.Input => x.2.2.1 + 1) :=
      Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hk : Primrec (fun x : Render.Input => x.2.2.2 + 1) :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.fst.pair
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp hp hk) hq).pair
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp hq hk) (Primrec.const 1)))
  have hfN : Primrec fN := by
    have hp : Primrec (fun x : Render.Input => x.2.1) := Primrec.fst.comp Primrec.snd
    have hq : Primrec (fun x : Render.Input => x.2.2.1 + 1) :=
      Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    have hk : Primrec (fun x : Render.Input => x.2.2.2 + 1) :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.fst.pair
      ((Primrec.nat_sub.comp (Primrec.nat_mul.comp hp hk) hq).pair
        (Primrec.nat_sub.comp (Primrec.nat_mul.comp hq hk) (Primrec.const 1)))
  let Y : Render.Input → Prop := fun x => rate (fY x).1 < ((fY x).2.1 : ℝ) / ((fY x).2.2 + 1 : ℝ)
  let N : Render.Input → Prop := fun x =>
    x.2.1 * (x.2.2.2 + 1) ≤ x.2.2.1 + 1 ∨
    ((fN x).2.1 : ℝ) / (((fN x).2.2 + 1 : ℕ) : ℝ) < rate (fN x).1
  have hY : REPred Y := re_preimage UpperCut.upper_re hfY.to_comp
  have hN : REPred N := by
    have hle : PrimrecPred (fun x : Render.Input => x.2.1 * (x.2.2.2 + 1) ≤ x.2.2.1 + 1) := by
      have hp : Primrec (fun x : Render.Input => x.2.1) := Primrec.fst.comp Primrec.snd
      have hq : Primrec (fun x : Render.Input => x.2.2.1 + 1) :=
        Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      have hk : Primrec (fun x : Render.Input => x.2.2.2 + 1) :=
        Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      exact Primrec.nat_le.comp (Primrec.nat_mul.comp hp hk) hq
    exact re_or hle.computablePred.to_re (re_preimage hlower hfN.to_comp)
  have hY_iff (g : Digraph) (p q k : ℕ) :
      Y (g, p, q, k) ↔ rate g < (p : ℝ) / ((q + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
    have hpos : 0 < (q + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos k)
    have hsub : (((q + 1) * (k + 1) - 1 : ℕ) : ℝ) + 1 = (((q + 1) * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    simp only [Y, fY, hsub]
    have hq' : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk' : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have heq : ((p * (k + 1) + (q + 1) : ℕ) : ℝ) / (((q + 1) * (k + 1) : ℕ) : ℝ) =
        (p : ℝ) / ((q + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [heq]
  have hN_iff (g : Digraph) (p q k : ℕ) :
      N (g, p, q, k) ↔ (p : ℝ) / ((q + 1 : ℕ) : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) < rate g := by
    have hpos : 0 < (q + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos k)
    have hsub : (q + 1) * (k + 1) - 1 + 1 = (q + 1) * (k + 1) := Nat.sub_add_cancel hpos
    have hrate_pos : 0 < rate g := by
      have hge := one_le_beta (inst g) (Nat.succ_pos g.1)
      unfold rate; linarith
    simp only [N, fN, hsub]
    by_cases hle : p * (k + 1) ≤ q + 1
    · simp only [hle, true_or, true_iff]
      have hle' : (p : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      have hq' : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      have hk' : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiff : (p : ℝ) / ((q + 1 : ℕ) : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hq' hk', one_mul]; exact hle'
      linarith
    · simp only [hle, false_or]
      have hlt : q + 1 ≤ p * (k + 1) := Nat.le_of_not_ge hle
      have hq' : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk' : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq : ((p * (k + 1) - (q + 1) : ℕ) : ℝ) / (((q + 1) * (k + 1) : ℕ) : ℝ) =
          (p : ℝ) / ((q + 1 : ℕ) : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt]; push_cast; field_simp
      rw [heq]
  have hcov : ∀ x : Render.Input, Y x ∨ N x := by
    rintro ⟨g, p, q, k⟩
    rw [hY_iff, hN_iff]
    by_cases h : rate g < (p : ℝ) / ((q + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ)
    · exact .inl h
    · exact .inr (by linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity])
  obtain ⟨f, hf, hs⟩ := Algorithm.race hY hN hcov
  refine ⟨f, hf, fun g p q k => ⟨?_, ?_⟩⟩
  · intro hle
    cases e : f (g, p, q, k) with
    | true => rfl
    | false =>
      have h := (hN_iff g p q k).mp ((hs (g, p, q, k)).2 e)
      simp only [rate, Nat.cast_add, Nat.cast_one] at h
      exfalso; linarith
  · intro hge
    cases e : f (g, p, q, k) with
    | false => rfl
    | true =>
      have h := (hY_iff g p q k).mp ((hs (g, p, q, k)).1 e)
      simp only [rate, Nat.cast_add, Nat.cast_one] at h
      exfalso; linarith

theorem uniform_of_hcg
    (hden : ∀ m, 0 < m → InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density m)
    (hh : Radial.HCG) : Render.uniform :=
  uniform_of_lower_re (beta_lower_re hden hh)

end BetaFromHCG

open Lean in
run_cmd do
  for n in #[``BetaFromHCG.sideMask, ``BetaFromHCG.prim_sideMask, ``BetaFromHCG.feasibleAt,
      ``BetaFromHCG.prim_feasibleAt, ``BetaFromHCG.beta_lower_re, ``BetaFromHCG.uniform_of_hcg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
