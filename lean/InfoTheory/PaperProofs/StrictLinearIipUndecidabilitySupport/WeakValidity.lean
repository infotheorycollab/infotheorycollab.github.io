import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RowEnumeration
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.SymmetricDensity
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.LogarithmDigits

/-! Semidecision of weak invalidity by exact natural-number products.
This discharges the weak-validity complexity input for the frozen code domain. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff
open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

def factor (c : IneqCode) (t : Table) (m : ℕ) :=
  let p := (c.1,t)
  let a := den p ^ den p
  let b := lawCount p m
  let z := c.atMask m
  (a ^ z.1 * b ^ z.2,a ^ z.2 * b ^ z.1)

def violates (c : IneqCode) (t : Table) : Bool :=
  decide ((∏ m ∈ range (2 ^ c.arity), (factor c t m).1) <
    ∏ m ∈ range (2 ^ c.arity), (factor c t m).2)

theorem prim_factor : Primrec₂ (fun (x : IneqCode × Table) m => factor x.1 x.2 m) := by
  let X := (IneqCode × Table) × ℕ
  have hp : Primrec (fun x : X => (x.1.1.1,x.1.2)) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)
  have ha := prim_pow.comp (prim_den.comp hp) (prim_den.comp hp)
  have hb := prim_lawCount.comp hp Primrec.snd
  have hz : Primrec (fun x : X => x.1.1.atMask x.2) :=
    IneqCode.prim_atMask.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hu := Primrec.fst.comp hz
  have hv := Primrec.snd.comp hz
  exact ((Primrec.nat_mul.comp (prim_pow.comp ha hu) (prim_pow.comp hb hv)).pair
    (Primrec.nat_mul.comp (prim_pow.comp ha hv) (prim_pow.comp hb hu))).to₂

theorem prim_violates : Primrec₂ violates := by
  have hn : Primrec (fun x : IneqCode × Table => 2^x.1.arity) :=
    prim_pow2.comp (IneqCode.prim_arity.comp Primrec.fst)
  exact (Primrec.nat_lt.decide.comp (prim_range_prod hn (Primrec.fst.comp prim_factor).to₂)
    (prim_range_prod hn (Primrec.snd.comp prim_factor).to₂)).to₂

theorem factor_pos (c : IneqCode) (t : Table) (m : ℕ) :
    0 < (factor c t m).1 ∧ 0 < (factor c t m).2 := by
  have h : 0 < lawCount (c.1,t) m := by rw [lawCount_eq]; exact massProduct_pos _
  have hd : 0 < den (c.1,t) := Nat.succ_pos _
  dsimp only [factor]
  constructor <;> positivity

theorem log_factor (c : IneqCode) (t : Table) (m : ℕ) :
    let p := (c.1,t)
    Real.log (factor c t m).1 - Real.log (factor c t m).2 =
      (den p * Real.log 2) * ((c.atMask m).value *
        lawVector (Nat.succ_pos _) (rows p) (maskSubset c.arity m)) := by
  let p := (c.1,t)
  have h : 0 < lawCount p m := by rw [lawCount_eq]; exact massProduct_pos _
  have hd : 0 < den p := Nat.succ_pos _
  have he : (den p * Real.log 2) * lawVector (Nat.succ_pos _) (rows p) (maskSubset c.arity m) =
      Real.log (↑(den p ^ den p : ℕ) : ℝ) - Real.log (lawCount p m) := by
    rw [lawCount_eq]
    exact entropy_mult _
  dsimp only [factor]
  rw [mul_left_comm,he]
  simp only [Nat.cast_mul,Nat.cast_pow,SignedCode.value,Int.cast_sub,Int.cast_natCast]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow,p]
  ring


private theorem mul_neg_iff_of_pos_left {x y : ℝ} (hx : 0 < x) : x * y < 0 ↔ y < 0 := by
  simpa using (mul_lt_mul_iff_right₀ hx (b := y) (c := 0))

theorem violates_iff (c : IneqCode) (t : Table) :
    violates c t = true ↔ pairing c.vector (lawVector (Nat.succ_pos _) (rows (c.1,t))) < 0 := by
  have h₁ (m) : (0:ℝ) < (factor c t m).1 := Nat.cast_pos.mpr (factor_pos c t m).1
  have h₂ (m) : (0:ℝ) < (factor c t m).2 := Nat.cast_pos.mpr (factor_pos c t m).2
  rw [violates,decide_eq_true_eq,← Nat.cast_lt (α := ℝ),Nat.cast_prod,Nat.cast_prod,
    ← Real.log_lt_log_iff (prod_pos (fun i _ => h₁ i)) (prod_pos (fun i _ => h₂ i)),
    Real.log_prod (fun i _ => (h₁ i).ne'),Real.log_prod (fun i _ => (h₂ i).ne'),
    ← sub_neg,← sum_sub_distrib,← Fin.sum_univ_eq_sum_range]
  rw [IneqCode.pairing_vector,IneqCode.evaluate]
  have hd : 0 < (den (c.1,t) : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Real.log_pos (by norm_num))
  conv_rhs => rw [← mul_neg_iff_of_pos_left hd,mul_sum]
  simp only [log_factor,IneqCode.coefficients]

theorem negative_law (c : IneqCode) (hc : ¬ IIP c) :
    ∃ N, ∃ t ∈ tables c.1 N, violates c t = true := by
  rw [weak_iff_dual,mem_dual_iff_slice] at hc
  push Not at hc
  obtain ⟨v,hv,hn⟩ := hc
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (continuous_pairing_right c.vector).continuousAt
    (-(pairing c.vector v)) (neg_pos.mpr hn)
  obtain ⟨N,w,⟨d,k,hd,hdN,hk,hkN,x,hp,rfl⟩,hw⟩ := law_density c.1 v hv δ hδ
  have h := he (by rw [dist_comm]; exact hw : dist (normProfile (lawVector hd x)) v < δ)
  rw [Real.dist_eq,abs_lt] at h
  have hg : pairing c.vector (normProfile (lawVector hd x)) < 0 := by linarith only [h.2]
  have eq : normProfile (lawVector hd x) = (lawVector hd x univ)⁻¹ • lawVector hd x := by
    ext S; simp [normProfile,div_eq_inv_mul]
  rw [eq,pairing_smul_right,mul_neg_iff_of_pos_left (inv_pos.mpr hp)] at hg
  cases d with
  | zero => omega
  | succ d =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨xs,hxs,hx⟩ := rows_on_table hdN hkN x
      refine ⟨N,(d,k,xs),hxs,(violates_iff _ _).mpr ?_⟩
      rw [hx]
      exact hg

theorem weak_validity_core : CoREPred IIP := by
  let test (c : IneqCode) (N : ℕ) := (tables c.1 N).any (violates c)
  have ht : Primrec₂ test :=
    (Primrec.list_any (prim_tables.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (prim_violates.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  refine re_iff_stage.mpr ⟨test,ht.to_comp,fun c => ?_⟩
  simp only [test,List.any_eq_true]
  refine ⟨negative_law c,?_⟩
  rintro ⟨N,t,_,h⟩ hv
  exact ((violates_iff _ _).mp h).not_ge ((weak_iff_dual c).mp hv _
    (entropic_almostEntropic (entropic_of_rows ProbDist.uniform (rows (c.1,t)))))

end Cutoff

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.prim_violates,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.log_factor,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.violates_iff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.negative_law,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.weak_validity_core] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
