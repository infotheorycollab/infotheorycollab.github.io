import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LlloyInner
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorGeneral
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CondDist
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CausalPair
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.StrategyTables
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain CondDist GeneralChannel Dialogue Record Packing
open scoped Classical

namespace Xor

def bitAt (h : List BitPair) (i : ℕ) : BitPair :=
  h.reverse.getD i (0, 0)

def word₁ (k : ℕ) (h : List BitPair) : Fin k → Bool :=
  fun i => decide ((bitAt h i.1).1.1 = 1)

def word₂ (k : ℕ) (h : List BitPair) : Fin k → Bool :=
  fun i => decide ((bitAt h i.1).2.1 = 1)

def echo₁ {k : ℕ} (a₁ : Fin k → Bool) (h : List BitPair) : Fin k → Bool × Bool :=
  fun i => (a₁ i, word₂ k h i)

def echo₂ {k : ℕ} (a₂ : Fin k → Bool) (h : List BitPair) : Fin k → Bool × Bool :=
  fun i => (a₂ i, word₁ k h i)

def outY (k : ℕ) (h : List BitPair) : Fin k → Bool :=
  fun i => output (word₁ k h i, word₂ k h i)

def xorTraj {k : ℕ} (a₁ a₂ : Fin k → Bool) (h : List BitPair) : Traj general k :=
  (fun i => (a₁ i, a₂ i), outY k h, echo₁ a₁ h, echo₂ a₂ h)

def b2f (b : Bool) : Fin 2 := if b then 1 else 0

theorem dec_b2f (b : Bool) : decide ((b2f b).1 = 1) = b := by
  cases b <;> decide

theorem b2f_dec (x : Fin 2) : b2f (decide (x.1 = 1)) = x := by
  fin_cases x <;> decide

/-- CausalPair for a fixed public auxiliary value f₀ = (u, u₁, u₂) of an LLLOY law
on the k-use binary XOR-AND superchannel. Each private draw consists of a strategy
tree paired with an independent random compression table (Packing.table). -/
def xorCausalPair {k : ℕ} (L : LlloyLaw general k) (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂) :
    CausalPair k :=
  let I₁ := Strat general.Z₁ general.X₁ k × (Fin k → general.Z₁)
  let I₂ := Strat general.Z₂ general.X₂ k × (Fin k → general.Z₂)
  letI : DecidableEq I₁ := Classical.decEq I₁
  letI : DecidableEq I₂ := Classical.decEq I₂
  let t₁ : ProbDist (I₁ → Fin L.nV₁c × Fin L.nV₁p) :=
    table (fun ix : I₁ => L.pV₁ (f₀.1, f₀.2.1, f₀.2.2, ix.1, ix.2))
  let t₂ : ProbDist (I₂ → Fin L.nV₂c × Fin L.nV₂p) :=
    table (fun iy : I₂ => L.pV₂ (f₀.1, f₀.2.1, f₀.2.2, iy.1, iy.2))
  { M := Strat general.Z₁ general.X₁ k × (I₁ → Fin L.nV₁c × Fin L.nV₁p)
    N := Strat general.Z₂ general.X₂ k × (I₂ → Fin L.nV₂c × Fin L.nV₂p)
    K := Strat general.Z₁ general.X₁ k
    J := Strat general.Z₂ general.X₂ k
    nk := ⟨fun _ _ => false⟩
    nj := ⟨fun _ _ => false⟩
    p := (L.pK₁ (f₀.1, f₀.2.1)).prod t₁
    q := (L.pK₂ (f₀.1, f₀.2.2)).prod t₂
    f := Prod.fst
    g := Prod.fst
    a := fun h rec =>
      if hi : h.length < k then
        b2f (rec.2 ⟨h.length, hi⟩
          (fun j => (rec.1 ⟨j.1, j.2.trans hi⟩, decide ((bitAt h j.1).2.1 = 1))))
      else 0
    b := fun h rec =>
      if hi : h.length < k then
        b2f (rec.2 ⟨h.length, hi⟩
          (fun j => (rec.1 ⟨j.1, j.2.trans hi⟩, decide ((bitAt h j.1).1.1 = 1))))
      else 0
    r := L.nV₁c
    s := L.nV₂c
    v := fun h rec => (rec.2.2 (rec.2.1, echo₁ rec.1 h)).1
    w := fun h rec => (rec.2.2 (rec.2.1, echo₂ rec.1 h)).1 }

/-- Deterministic physical transcript (length k, reversed) of two strategies on XOR-AND. -/
def xorFlow {k : ℕ} (L : LlloyLaw general k) (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (a₁ a₂ : Fin k → Bool) (k₁ : Strat general.Z₁ general.X₁ k)
    (k₂ : Strat general.Z₂ general.X₂ k) : List BitPair :=
  ((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) k []).reverse

private theorem strat_fin_congr {Z X : Type} {k : ℕ} (s : Strat Z X k)
    {a b : ℕ} (hab : a = b) (ha : a < k) (f : ∀ j : ℕ, j < k → Z) :
    s ⟨a, ha⟩ (fun j => f j.1 (j.2.trans ha)) =
    s ⟨b, hab ▸ ha⟩ (fun j => f j.1 (j.2.trans (hab ▸ ha))) := by
  subst hab; rfl

/-- Step-by-step agreement between `Duplex.flow` and causal strategy execution on XOR-AND. -/
theorem bitAt_flow {k : ℕ} (L : LlloyLaw general k) (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (a₁ a₂ : Fin k → Bool) (k₁ : Strat general.Z₁ general.X₁ k)
    (k₂ : Strat general.Z₂ general.X₂ k) :
    ∀ (m : ℕ) (h : List BitPair) (hm : h.length + m ≤ k),
      let t := ((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m h).reverse ++ h
      t.length = h.length + m ∧
      (∀ j : ℕ, j < h.length → bitAt t j = bitAt h j) ∧
      (∀ r : ℕ, ∀ hr : r < m,
        let idx := h.length + r
        have hidx : idx < k := by omega
        bitAt t idx =
          (b2f (k₁ ⟨idx, hidx⟩ (fun j => (a₁ ⟨j.1, j.2.trans hidx⟩, decide ((bitAt t j.1).2.1 = 1)))),
           b2f (k₂ ⟨idx, hidx⟩ (fun j => (a₂ ⟨j.1, j.2.trans hidx⟩, decide ((bitAt t j.1).1.1 = 1))))))
  | 0, h, _ => by
      simp [Duplex.flow]
  | m + 1, h, hm => by
      dsimp only [Duplex.flow]
      have hlen : h.length < k := by omega
      let z : BitPair :=
        ((xorCausalPair L f₀).duplex.a h (a₁, k₁), (xorCausalPair L f₀).duplex.b h (a₂, k₂))
      have ih := bitAt_flow L f₀ a₁ a₂ k₁ k₂ m (z :: h) (by simp; omega)
      dsimp only at ih
      have heq : ((z :: (xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m (z :: h)).reverse ++ h) =
          (((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m (z :: h)).reverse ++ (z :: h)) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [heq]
      refine ⟨by rw [ih.1]; simp; omega, ?_, ?_⟩
      · intro j hj
        rw [ih.2.1 j (by simp; omega)]
        simp only [bitAt, List.reverse_cons]
        have hlt : j < h.reverse.length := by simp [hj]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (h.reverse ++ [z]).length by simp; omega),
          List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left hlt]
      · intro r hr
        cases r with
        | zero =>
          simp only [Nat.add_zero]
          have hzh : bitAt (z :: h) h.length = z := by
            simp only [bitAt, List.reverse_cons]
            have hlt : h.length < (h.reverse ++ [z]).length := by simp
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
            have hlen_rev : h.reverse.length = h.length := List.length_reverse
            rw [List.getElem_append_right (by omega)]
            simp [hlen_rev]
          have ht_z : bitAt (((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m (z :: h)).reverse ++ (z :: h)) h.length = z := by
            rw [ih.2.1 h.length (by simp), hzh]
          rw [ht_z]
          have hpref : ∀ j : Fin h.length,
              bitAt (((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m (z :: h)).reverse ++ (z :: h)) j.1 =
              bitAt h j.1 := by
            intro j
            rw [ih.2.1 j.1 (by simp)]
            simp only [bitAt, List.reverse_cons]
            have hlt : j.1 < h.reverse.length := by simp [j.2]
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show j.1 < (h.reverse ++ [z]).length by simp),
              List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left hlt]
          have hz_eq : z =
              (b2f (k₁ ⟨h.length, hlen⟩ (fun j => ((a₁ ⟨j.1, j.2.trans hlen⟩, decide ((bitAt h j.1).2.1 = 1)) : general.Z₁))),
               b2f (k₂ ⟨h.length, hlen⟩ (fun j => ((a₂ ⟨j.1, j.2.trans hlen⟩, decide ((bitAt h j.1).1.1 = 1)) : general.Z₂)))) :=
            Prod.ext (dif_pos hlen) (dif_pos hlen)
          refine hz_eq.trans (congrArg₂ Prod.mk
            (congrArg b2f (congrArg (k₁ ⟨h.length, hlen⟩) (funext fun j => ?_)))
            (congrArg b2f (congrArg (k₂ ⟨h.length, hlen⟩) (funext fun j => ?_))))
          · exact Prod.ext rfl (congrArg (fun bp : BitPair => decide (bp.2.1 = 1)) (hpref j).symm)
          · exact Prod.ext rfl (congrArg (fun bp : BitPair => decide (bp.1.1 = 1)) (hpref j).symm)
        | succ r' =>
          have hstep := ih.2.2 r' (by omega)
          have hidx_eq : (z :: h).length + r' = h.length + (r' + 1) := by simp; omega
          have ht1 := strat_fin_congr k₁ hidx_eq (by simp; omega)
            (fun j hj => (a₁ ⟨j, hj⟩, decide ((bitAt (((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m (z :: h)).reverse ++ (z :: h)) j).2.1 = 1)))
          have ht2 := strat_fin_congr k₂ hidx_eq (by simp; omega)
            (fun j hj => (a₂ ⟨j, hj⟩, decide ((bitAt (((xorCausalPair L f₀).duplex.flow (a₁, k₁) (a₂, k₂) m (z :: h)).reverse ++ (z :: h)) j).1.1 = 1)))
          exact (congrArg (bitAt _) hidx_eq.symm).trans (hstep.trans (Prod.ext (congrArg b2f ht1) (congrArg b2f ht2)))

/-- Exact characterization of trajDist on the binary XOR-AND channel: given (k₁, k₂),
the trajectory is uniquely determined by the state word (a₁, a₂) via `xorTraj` and `xorFlow`. -/
theorem xor_trajDist_pmf {k : ℕ} (L : LlloyLaw general k) (f₀ : Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    (k₁ : Strat general.Z₁ general.X₁ k) (k₂ : Strat general.Z₂ general.X₂ k) (t : Traj general k) :
    (general.trajDist k₁ k₂).pmf t =
      if t = xorTraj (fun i => (t.1 i).1) (fun i => (t.1 i).2)
        (xorFlow L f₀ (fun i => (t.1 i).1) (fun i => (t.1 i).2) k₁ k₂)
      then (Bridge.iidDist fair k).pmf (fun i => (t.1 i).1) * (Bridge.iidDist fair k).pmf (fun i => (t.1 i).2)
      else 0 := by
  let a₁ : Fin k → Bool := fun i => (t.1 i).1
  let a₂ : Fin k → Bool := fun i => (t.1 i).2
  let h := xorFlow L f₀ a₁ a₂ k₁ k₂
  have hflow := bitAt_flow L f₀ a₁ a₂ k₁ k₂ k [] (by simp)
  simp only [List.append_nil, List.length_nil, zero_add] at hflow
  have hbit : ∀ i : Fin k,
      bitAt h i.1 =
        (b2f (k₁ i (fun j => (a₁ ⟨j.1, j.2.trans i.2⟩, word₂ k h ⟨j.1, j.2.trans i.2⟩))),
         b2f (k₂ i (fun j => (a₂ ⟨j.1, j.2.trans i.2⟩, word₁ k h ⟨j.1, j.2.trans i.2⟩)))) := by
    intro i
    have hi0 : 0 + i.1 = i.1 := zero_add i.1
    have hstep := hflow.2.2 i.1 i.2
    have ht1 := strat_fin_congr k₁ hi0 (by omega)
      (fun j hj => ((a₁ ⟨j, hj⟩, decide ((bitAt h j).2.1 = 1)) : general.Z₁))
    have ht2 := strat_fin_congr k₂ hi0 (by omega)
      (fun j hj => ((a₂ ⟨j, hj⟩, decide ((bitAt h j).1.1 = 1)) : general.Z₂))
    exact hstep.trans (congrArg₂ Prod.mk (congrArg b2f ht1) (congrArg b2f ht2))
  have hw1 : ∀ i : Fin k,
      word₁ k h i = k₁ i (fun j => echo₁ a₁ h ⟨j.1, j.2.trans i.2⟩) := by
    intro i
    simp only [word₁, hbit i, echo₁]
    exact dec_b2f _
  have hw2 : ∀ i : Fin k,
      word₂ k h i = k₂ i (fun j => echo₂ a₂ h ⟨j.1, j.2.trans i.2⟩) := by
    intro i
    simp only [word₂, hbit i, echo₂]
    exact dec_b2f _
  have hiid : (Bridge.iidDist fair k).pmf a₁ * (Bridge.iidDist fair k).pmf a₂ =
      ∏ i : Fin k, general.pS.pmf (t.1 i) := by
    simp only [Bridge.iidDist, general, ProbDist.prod, ← Finset.prod_mul_distrib]
    rfl
  by_cases ht : t = xorTraj a₁ a₂ h
  · rw [if_pos ht, hiid]
    simp only [trajDist, stepPmf]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hy : t.2.1 i = outY k h i := by rw [ht]; rfl
    have hz1 : t.2.2.1 = echo₁ a₁ h := by rw [ht]; rfl
    have hz2 : t.2.2.2 = echo₂ a₂ h := by rw [ht]; rfl
    rw [hy, hz1, hz2, ← hw1 i, ← hw2 i]
    simp [general, diracDist, outY, echo₁, echo₂, a₁, a₂]
  · rw [if_neg ht]
    by_contra hne
    apply ht
    have hstep_ne : ∀ i : Fin k, general.stepPmf k₁ k₂ t i ≠ 0 := by
      intro i hi
      apply hne
      simp only [trajDist]
      exact Finset.prod_eq_zero (mem_univ i) hi
    have heq_step : ∀ i : Fin k,
        t.2.1 i = (output (k₁ i (fun j => t.2.2.1 ⟨j.1, j.2.trans i.2⟩),
                           k₂ i (fun j => t.2.2.2 ⟨j.1, j.2.trans i.2⟩)) : general.Y) ∧
        t.2.2.1 i = ((a₁ i, k₂ i (fun j => t.2.2.2 ⟨j.1, j.2.trans i.2⟩)) : general.Z₁) ∧
        t.2.2.2 i = ((a₂ i, k₁ i (fun j => t.2.2.1 ⟨j.1, j.2.trans i.2⟩)) : general.Z₂) := by
      intro i
      have hs := hstep_ne i
      dsimp only [stepPmf, general, diracDist] at hs
      have hdir := right_ne_zero_of_mul hs
      by_contra hcon
      apply hdir
      rw [if_neg]
      intro hprod
      apply hcon
      rcases Prod.mk.inj hprod with ⟨h1, h23⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩
      exact ⟨h1, h2, h3⟩
    have hind : ∀ m : ℕ, ∀ hm : m < k,
        t.2.2.1 ⟨m, hm⟩ = echo₁ a₁ h ⟨m, hm⟩ ∧ t.2.2.2 ⟨m, hm⟩ = echo₂ a₂ h ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have h1 : (fun j : Fin m => t.2.2.1 ⟨j.1, j.2.trans hm⟩) =
            (fun j : Fin m => echo₁ a₁ h ⟨j.1, j.2.trans hm⟩) := by
          funext j; exact (ih j.1 j.2 (j.2.trans hm)).1
        have h2 : (fun j : Fin m => t.2.2.2 ⟨j.1, j.2.trans hm⟩) =
            (fun j : Fin m => echo₂ a₂ h ⟨j.1, j.2.trans hm⟩) := by
          funext j; exact (ih j.1 j.2 (j.2.trans hm)).2
        obtain ⟨_, hz1, hz2⟩ := heq_step ⟨m, hm⟩
        exact ⟨by rw [hz1, h2, ← hw2 ⟨m, hm⟩]; rfl,
               by rw [hz2, h1, ← hw1 ⟨m, hm⟩]; rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i; exact Prod.ext rfl rfl
    · funext i
      obtain ⟨hy, _, _⟩ := heq_step i
      have h1 : (fun j : Fin i.1 => t.2.2.1 ⟨j.1, j.2.trans i.2⟩) =
          (fun j : Fin i.1 => echo₁ a₁ h ⟨j.1, j.2.trans i.2⟩) := by
        funext j; exact (hind j.1 (j.2.trans i.2)).1
      have h2 : (fun j : Fin i.1 => t.2.2.2 ⟨j.1, j.2.trans i.2⟩) =
          (fun j : Fin i.1 => echo₂ a₂ h ⟨j.1, j.2.trans i.2⟩) := by
        funext j; exact (hind j.1 (j.2.trans i.2)).2
      rw [hy, h1, h2, ← hw1 i, ← hw2 i]; rfl
    · funext i; exact (hind i.1 i.2).1
    · funext i; exact (hind i.1 i.2).2

/-- Build the PublicTests witness for any k-use LLLOY law on the binary XOR-AND channel. -/
def publicTestsOfLlloy {k : ℕ} (L : LlloyLaw general k) : PublicTests k :=
  let eF₀ := Fintype.equivFin (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
  let O₁ := Strat general.Z₂ general.X₂ k × ((Fin k → general.Y) × (Fin k → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₂p
  let O₂ := Strat general.Z₁ general.X₁ k × ((Fin k → general.Y) × (Fin k → general.S)) ×
    Fin L.nV₁c × Fin L.nV₂c × Fin L.nV₁p
  let P : Fin (Fintype.card (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)) → CausalPair k :=
    fun i => xorCausalPair L (eF₀.symm i)
  let g₁ : ∀ i, (P i).Guess₁ := fun i r out rec =>
    L.est₁ rec.2.1 (eF₀.symm i).2.2 (echo₁ rec.1 out.1) out.2.2 r
  let g₂ : ∀ i, (P i).Guess₂ := fun i r out rec =>
    L.est₂ rec.2.1 (eF₀.symm i).2.1 (echo₂ rec.1 out.1) out.2.1 r
  let v₁ : ∀ i, Frame.Result (P i).N (P i).duplex.Out O₁ k := fun _ out rec₂ a₁ =>
    (rec₂.2.1, (outY k out.1, fun r => (a₁ r, rec₂.1 r)), out.2.1, out.2.2,
      (rec₂.2.2 (rec₂.2.1, echo₂ rec₂.1 out.1)).2)
  let v₂ : ∀ i, Frame.Result (P i).M (P i).duplex.Out O₂ k := fun _ out rec₁ a₂ =>
    (rec₁.2.1, (outY k out.1, fun r => (rec₁.1 r, a₂ r)), out.2.1, out.2.2,
      (rec₁.2.2 (rec₁.2.1, echo₁ rec₁.1 out.1)).2)
  { a := wordLaw L.joint (fun ω i => (L.z₂ ω i).2)
      (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω, fun i => (L.s ω i).2))
    b := wordLaw L.joint (fun ω i => (L.z₁ ω i).2)
      (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω, fun i => (L.s ω i).1))
    y := wordLaw L.joint L.y L.s
    j := Fintype.card (Fin L.nU × Fin L.nU₁ × Fin L.nU₂)
    p := (L.joint.map L.f₀).map eF₀
    F := fun i => (P i).frame (g₁ i) (g₂ i)
    T := fun i => (P i).project (g₁ i) (g₂ i) (v₁ i) (v₂ i)
    ok := fun i => (P i).valid (g₁ i) (g₂ i) (v₁ i) (v₂ i)
    private₁ := cmi L.joint L.v₁p L.z₁
      (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω))
    private₂ := cmi L.joint L.v₂p L.z₂
      (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))
    ha := cmi_nonneg _ _ _ _
    hb := cmi_nonneg _ _ _ _
    joint := L.tests.both
    outputDebit :=
      cmi L.joint L.v₁c L.z₁ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω)) +
      cmi L.joint L.v₂c L.z₂ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω)) +
      cmi L.joint L.v₁p L.z₁ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω)) +
      cmi L.joint L.v₂p L.z₂ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))
    hy := add_nonneg (add_nonneg (add_nonneg (cmi_nonneg _ _ _ _) (cmi_nonneg _ _ _ _))
      (cmi_nonneg _ _ _ _)) (cmi_nonneg _ _ _ _) }

end Xor

open Lean in
run_cmd do
  for n in #[``Xor.xorCausalPair, ``Xor.xorFlow, ``Xor.xor_trajDist_pmf, ``Xor.publicTestsOfLlloy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
