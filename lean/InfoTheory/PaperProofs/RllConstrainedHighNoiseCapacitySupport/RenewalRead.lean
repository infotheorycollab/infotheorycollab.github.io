import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalChain
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSeeds

/-! Physical block reader of Appendix C, with N = n+1. The last
cell continues alternating for U more bits. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

abbrev Descriptor (n L : ℕ) := Fin (L+1) × Words (n+1)

variable {n L : ℕ}

def cellNumber (n L i : ℕ) : Fin (n+1) :=
  ⟨min (i/L) n,by omega⟩

def blockCell (L : ℕ) (x : Words (n+1)) (j : Fin (n+1)) (o : ℕ) :=
  if j.val = 0 then alternateBit (x j) o else
    cellBit (L-1) o (x ⟨j.val-1,by omega⟩) (x j)

def dataBit (L : ℕ) (x : Words (n+1)) (i : ℕ) :=
  blockCell L x (cellNumber n L i) (i - (cellNumber n L i).val * L)

def blockRead (x : Descriptor n L) (i : ℕ) :=
  if i < 6 then decide (i = 4) else
  if i < (n+1)*L + x.1.val + 6 then dataBit L x.2 (i-6) else
    decide (i = (n+1)*L + x.1.val + 7)

def renewalBlocks (n L : ℕ) : Blocks (Descriptor n L) where
  fresh := (ProbDist.uniform (α := Fin (L+1))).prod (iidDist fairSeed (n+1))
  last x := (n+1)*L + x.1.val + 7
  read := blockRead

lemma cellNumber_local (hL : 0 < L) (j : Fin (n+1)) {o : ℕ}
    (ho : o < L ∨ j.val = n) : cellNumber n L (j.val*L+o) = j := by
  apply Fin.ext
  unfold cellNumber
  simp only [Nat.mul_comm j.val L, Nat.add_comm (L*j.val),Nat.add_mul_div_left _ _ hL]
  rcases ho with ho|ho
  · rw [Nat.div_eq_of_lt ho,zero_add,min_eq_left (by omega)]
  rw [ho,min_eq_right (Nat.le_add_left _ _)]

lemma data_local (hL : 0 < L) (x : Words (n+1)) (j : Fin (n+1)) {o : ℕ}
    (ho : o < L ∨ j.val = n) :
    dataBit L x (j.val*L+o) = blockCell L x j o := by
  rw [dataBit,cellNumber_local hL j ho,Nat.add_sub_cancel_left]

lemma renewal_average (f : Descriptor n L → ℝ) :
    av (renewalBlocks n L).fresh f = av (ProbDist.uniform (α := Fin (L+1)))
      (fun u => av (iidDist fairSeed (n+1)) (fun x => f (u,x))) := by
  unfold av
  rw [Fintype.sum_prod_type]
  simp only [renewalBlocks,ProbDist.prod,mul_sum,mul_assoc]

lemma mean_uniform (L : ℕ) :
    av (ProbDist.uniform (α := Fin (L+1))) (fun u => (u.val:ℝ)) = L/2 := by
  let P := ProbDist.uniform (α := Fin (L+1))
  have he : av P (fun u => (u.rev.val:ℝ)) = av P (fun u => (u.val:ℝ)) := by
    unfold av
    conv => rhs; rw [← Equiv.sum_comp (Fin.revPerm (n := L+1))]
    rfl
  have h : av P (fun u => (u.rev.val:ℝ)) =
      av P (fun u => (L:ℝ) - u.val) := by
    congr 1
    funext u
    rw [Fin.val_rev,show L+1-(u.val+1) = L-u.val by omega,Nat.cast_sub (by omega)]
  rw [av_sub,av_const,he] at h
  change av P _ = _
  linarith

theorem renewal_mean (n L : ℕ) :
    (renewalBlocks n L).mean = ((n:ℝ)+1+1/2)*L+8 := by
  unfold Blocks.mean
  rw [renewal_average]
  simp only [renewalBlocks,av_const,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have e (u : Fin (L+1)) :
      ((n:ℝ)+1)*L+u.val+↑(7:ℕ)+1 = u.val - (-(((n:ℝ)+1)*L+8)) := by norm_num; ring
  simp only [e,av_sub,mean_uniform,av_const]
  ring

end
run_cmd do
  for result in #[``cellNumber_local, ``data_local, ``renewal_average, ``mean_uniform,
      ``renewal_mean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
