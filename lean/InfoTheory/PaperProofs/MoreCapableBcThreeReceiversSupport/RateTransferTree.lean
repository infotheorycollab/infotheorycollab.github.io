import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferUniform
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

variable {M N K : Type} [Fintype M] [Fintype N] [Fintype K] [Nonempty M] [Nonempty N] [Nonempty K]


def branch (x : M → N → K → X) : Tower X where
  U := K
  weight := ProbDist.uniform
  inner k := equal fun j => (equal (fun i => point (x i j k))).mix

def mean3 (f : M → N → K → ℝ) :=
  unif fun k => unif fun j => unif fun i => f i j k

lemma mean3_congr {f g : M → N → K → ℝ} (h : ∀ i j k, f i j k ≤ g i j k) :
    mean3 f ≤ mean3 g :=
  unif_mono fun k => unif_mono fun j => unif_mono fun i => h i j k

lemma mean3_first (f : M → N → K → ℝ) :
    mean3 (fun j i k => f i j k) = mean3 f := by
  unfold mean3
  congr 1
  funext k
  exact unif_comm (fun i j => f i j k)

lemma mean3_last (f : M → N → K → ℝ) :
    mean3 (fun i k j => f i j k) = mean3 f :=
  unif_comm (fun j k => unif fun i => f i j k)

lemma branch_row (x : M → N → K → X) (a : X) :
    (branch x).outer.mix.pmf a = mean3 (fun i j k => (point (x i j k)).pmf a) := rfl

lemma miss_equal (A : DMC X Y) (p : M → ProbDist X) (f : Y → Prop) :
    miss A (equal p).mix f = unif (fun i => miss A (p i) f) :=
  miss_mix A (equal p) f

lemma fano_outer (C : DMC X T) (x : M → N → K → X) (dec : T → K) :
    log2 (Fintype.card K) ≤ (branch x).outer.info C + 1 +
      mean3 (fun i j k => error C (x i j k) (fun y => dec y = k)) * log2 (Fintype.card K) := by
  let p := fun k : K => (equal (fun j : N => (equal (fun i : M => point (x i j k))).mix)).mix
  have h := layer_fano C p dec
  have e (k : K) : miss C (p k) (fun y => dec y = k) =
      unif (fun j => unif (fun i => error C (x i j k) (fun y => dec y = k))) := by
    simp only [p,miss_equal,point_miss]
  simp only [e] at h
  exact h

lemma fano_middle (B : DMC X Z) (x : M → N → K → X) (dec : Z → N) :
    log2 (Fintype.card N) ≤ (branch x).middle B + 1 +
      mean3 (fun i j k => error B (x i j k) (fun y => dec y = j)) * log2 (Fintype.card N) := by
  let f := fun k : K => (equal (fun j : N => (equal (fun i : M => point (x i j k))).mix)).info B
  let g := fun k => unif fun j => unif fun i => error B (x i j k) (fun y => dec y = j)
  have h (k : K) : log2 (Fintype.card N) ≤ f k + 1 + g k * log2 (Fintype.card N) := by
    let p := fun j => (equal (fun i => point (x i j k))).mix
    have e (j : N) : miss B (p j) (fun y => dec y = j) =
        unif (fun i => error B (x i j k) (fun y => dec y = j)) := by
      simp only [p,miss_equal,point_miss]
    have hf := layer_fano B p dec
    simp only [e] at hf
    exact hf
  have he : unif f = (branch x).middle B := by
    unfold f Layer.info
    rw [unif_sub]
    rfl
  have hm := unif_fano f g h
  rwa [he] at hm

lemma fano_inner (A : DMC X Y) (x : M → N → K → X) (dec : Y → M) :
    log2 (Fintype.card M) ≤ (branch x).avg A + 1 +
      mean3 (fun i j k => error A (x i j k) (fun y => dec y = i)) * log2 (Fintype.card M) := by
  let f := fun k j => A.mutualInfo (equal (fun i => point (x i j k))).mix
  let g := fun k j => unif fun i => error A (x i j k) (fun y => dec y = i)
  exact unif_fano (fun k => unif (f k)) (fun k => unif (g k))
    (fun k => unif_fano (f k) (g k) (fun j => fano_first A (fun i => x i j k) dec))

open Lean in
run_cmd do
  for n in #[``branch, ``mean3, ``mean3_congr, ``mean3_first, ``mean3_last, ``branch_row, ``miss_equal, ``fano_outer, ``fano_middle, ``fano_inner] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
