import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.RateTransferTree
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
open Real Set Filter Topology

open InfoTheory.Known
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

variable {M N K : Type} [Fintype M] [Fintype N] [Fintype K] [Nonempty M] [Nonempty N] [Nonempty K]


variable {A : DMC X Y} {B : DMC X Z} {C : DMC X T} {x : M → N → K → X}
  {a b c e : ℝ}

def safe (M : Type) [Fintype M] (e : ℝ) :=
  log2 (Fintype.card M) - 1 - e * log2 (Fintype.card M)

structure Reliable (A : DMC X Y) (B : DMC X Z) (C : DMC X T)
    (x : M → N → K → X) (a b c e : ℝ) : Prop where
  low : a ≤ safe M e
  mid : b ≤ safe N e
  top : c ≤ safe K e
  first : ∃ dec : Y → M, mean3 (fun i j k => error A (x i j k) (fun y => dec y = i)) ≤ e
  second : ∃ dec : Z → N, mean3 (fun i j k => error B (x i j k) (fun y => dec y = j)) ≤ e
  third : ∃ dec : T → K, mean3 (fun i j k => error C (x i j k) (fun y => dec y = k)) ≤ e

lemma Reliable.left (h : Reliable A B C x a b c e) :
    Reliable B A C (fun j i k => x i j k) b a c e := by
  refine ⟨h.mid,h.low,h.top,?_,?_,?_⟩
  · obtain ⟨d,hd⟩ := h.second
    exact ⟨d,(mean3_first _).le.trans hd⟩
  · obtain ⟨d,hd⟩ := h.first
    exact ⟨d,(mean3_first _).le.trans hd⟩
  · obtain ⟨d,hd⟩ := h.third
    exact ⟨d,(mean3_first _).le.trans hd⟩

lemma Reliable.right (h : Reliable A B C x a b c e) :
    Reliable A C B (fun i k j => x i j k) a c b e := by
  refine ⟨h.low,h.top,h.mid,?_,?_,?_⟩
  · obtain ⟨d,hd⟩ := h.first
    exact ⟨d,(mean3_last _).le.trans hd⟩
  · obtain ⟨d,hd⟩ := h.third
    exact ⟨d,(mean3_last _).le.trans hd⟩
  · obtain ⟨d,hd⟩ := h.second
    exact ⟨d,(mean3_last _).le.trans hd⟩

lemma safe_le {r m : ℝ} (hr : a ≤ safe M e) (hm : m ≤ e)
    (h : log2 (Fintype.card M) ≤ r + 1 + m * log2 (Fintype.card M)) : a ≤ r := by
  have hn : 0 ≤ log2 (Fintype.card M) := by
    rw [← shannonEntropy_uniform]
    exact Bridge.shannonEntropy_nonneg _
  unfold safe at hr
  linarith [mul_le_mul_of_nonneg_right hm hn]

lemma Reliable.ordered (h : Reliable A B C x a b c e) :
    Ordered A B C (branch x).outer.mix a b c := by
  obtain ⟨da,ha⟩ := h.first
  obtain ⟨db,hb⟩ := h.second
  obtain ⟨dc,hc⟩ := h.third
  exact ⟨_,rfl,safe_le h.low ha (fano_inner A x da),safe_le h.mid hb (fano_middle B x db),
    safe_le h.top hc (fano_outer C x dc)⟩

lemma dist_ext {p q : ProbDist X} (h : ∀ a, p.pmf a = q.pmf a) : p = q := by
  cases p; cases q; congr; exact funext h

lemma mix_left (x : M → N → K → X) :
    (branch (fun j i k => x i j k)).outer.mix = (branch x).outer.mix :=
  dist_ext fun a => mean3_first (fun i j k => (point (x i j k)).pmf a)

lemma mix_right (x : M → N → K → X) :
    (branch (fun i k j => x i j k)).outer.mix = (branch x).outer.mix :=
  dist_ext fun a => mean3_last (fun i j k => (point (x i j k)).pmf a)

lemma outer_left (x : M → N → K → X) (A : DMC X Y) :
    (branch (fun j i k => x i j k)).outer.avg A = (branch x).outer.avg A := by
  apply Finset.sum_congr rfl
  intro k _
  have e : (branch (fun j i k => x i j k)).outer.row k = (branch x).outer.row k := by
    apply dist_ext
    intro a
    exact unif_comm (fun i j => (point (x i j k)).pmf a)
  rw [e]
  rfl

lemma Reliable.tree (h : Reliable A B C x a b c e) :
    a ≤ (branch x).avg A ∧ b ≤ (branch x).middle B ∧ c ≤ (branch x).outer.info C := by
  obtain ⟨da,ha⟩ := h.first
  obtain ⟨db,hb⟩ := h.second
  obtain ⟨dc,hc⟩ := h.third
  exact ⟨safe_le h.low ha (fano_inner A x da),safe_le h.mid hb (fano_middle B x db),
    safe_le h.top hc (fano_outer C x dc)⟩

theorem Reliable.orders (h : Reliable A B C x a b c e) :
    Orders A B C (branch x).outer.mix a b c := by
  refine ⟨h.ordered,?_,?_,?_,?_,?_,?_⟩
  · rw [← mix_right x]; exact h.right.ordered
  · rw [← mix_left x]; exact h.left.ordered
  · rw [← mix_left x,← mix_right]; exact h.left.right.ordered
  · rw [← mix_right x,← mix_left]; exact h.right.left.ordered
  · rw [← mix_left x,← mix_right,← mix_left]; exact h.left.right.left.ordered
  · intro hab
    refine ⟨branch x,rfl,h.tree.1,h.tree.2.1,h.tree.2.2,?_⟩
    have ha := h.left.tree.2.1
    have hb := h.left.tree.1
    unfold Tower.middle at ha
    rw [outer_left] at ha
    linarith only [ha,hb,tower_mc hab (branch (fun j i k => x i j k))]

open Lean in
run_cmd do
  for n in #[``safe, ``Reliable, ``Reliable.left, ``Reliable.right, ``safe_le, ``Reliable.ordered, ``dist_ext, ``mix_left, ``mix_right, ``outer_left, ``Reliable.tree, ``Reliable.orders] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.RateTransfer
end
