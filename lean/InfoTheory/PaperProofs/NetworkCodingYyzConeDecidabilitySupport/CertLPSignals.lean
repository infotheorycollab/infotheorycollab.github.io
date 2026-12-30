import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPTight
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

open Gadget
variable {n : ℕ} [NeZero n] {g : Finset (Fin n) → ℝ}

lemma input_safe (hg : Poly g) (x : Sig n) : Safe g (inputs x) := by
  cases x with
  | w p => exact (safe_vs g _).add_src hg _
  | helper p => exact safe_vs g _
  | _ => exact safe_src hg _

theorem local_map (hg : Poly g) (x : Sig n) : Gets (rank g) (inputs x) {sig x} := by
  apply ((input_safe hg x).tight hg).covers hg
  · cases x <;> simp [inputs,sig,src,biUnion_insert,points_vs,points]
  cases x <;> simp [inputs,sig,src,biUnion_insert,extra_vs,extra]

lemma gets_full {S : Finset (Label n)} (hg : Poly g) (ht : Tight g S)
    (hp : S.biUnion points = univ) (he : S.biUnion extra = ∅) :
    Gets (rank g) S {src (full n)} := by
  apply gets_of_le (rank_poly hg)
  change cap (base g) (weight g) _ ≤ rank g S
  rw [show rank g S = base g S from ht]
  apply (cap_le (base g) (weight g) (Subset.refl _)).trans
  simp [base,biUnion_insert,hp,he,free,mass,src,extra,points]

lemma auxiliary (hg : Poly g) (A : Finset (Fin n)) (z : Sig n)
    (hp : points (sig z) = univ) (he : extra (sig z) = ∅)
    (hc : cost g z = g univ - g A) :
    Gets (rank g) (insert (sig z) (vs A)) {src (full n)} := by
  have ht : Tight g (insert (sig z) (vs A)) := by
    apply (safe_vs g A).tight_insert hg
    change _ ≤ base g (vs A) + cost g z
    simp [base,biUnion_insert,points_vs,extra_vs,hp,he,hc,mass]
  apply gets_full hg ht
  · simp [biUnion_insert,hp]
  simp [extra_vs,he,biUnion_insert]

lemma from_w_src (hg : Poly g) (p : Pair n) :
    Gets (rank g) {sig (.w p),src p.val.1} (vs p.val.1.val) := by
  have ht : Tight g {sig (.w p),src p.val.1} := by
    apply (safe_src hg p.val.1).tight_insert hg
    rw [src_eq hg]
    simp [base,biUnion_insert,sig,src,points,extra,proper p,mass,free,weight,cost]
  apply ht.covers hg
  · simp [points_vs,biUnion_insert,points,sig,src]
  simp [extra_vs]

lemma from_w_vs (hg : Poly g) (p : Pair n) :
    Gets (rank g) (insert (sig (.w p)) (vs p.val.1.val)) {src p.val.1} := by
  have ht : Tight g (insert (sig (.w p)) (vs p.val.1.val)) := by
    apply (safe_vs g _).tight_insert hg
    simp [base,biUnion_insert,points_vs,extra_vs,sig,points,extra,proper p,mass,free,weight,cost]
  apply ht.covers hg
  · simp [src,points,proper p]
  simp [extra_vs,biUnion_insert,sig,src,extra]

lemma from_helper (hg : Poly g) (p : Pair n) :
    Gets (rank g) {sig (.helper p),sig (.v p.val.2)} (vs p.val.1.val) := by
  have hv : Safe g {sig (.v p.val.2)} := by simpa [vs] using safe_vs g {p.val.2}
  have hn : insert p.val.2 p.val.1.val ∪ {p.val.2} = insert p.val.2 p.val.1.val :=
    union_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self ..))
  have ht : Tight g {sig (.helper p),sig (.v p.val.2)} := by
    apply hv.tight_insert hg
    simp [base,biUnion_insert,sig,points,extra,mass,weight,cost,hn]
  apply ht.covers hg
  · simp [points_vs,biUnion_insert,sig,points,hn,subset_insert]
  simp [extra_vs]

theorem decode (hg : Poly g) (p : Sink n) :
    Gets (rank g) (side p) {src (target p)} := by
  have hu := rank_poly hg
  cases p with
  | all =>
    exact gets_full hg ((safe_vs g univ).tight hg) (points_vs _) (extra_vs _)
  | one A => exact auxiliary hg A.val.val (.e A) rfl rfl rfl
  | upper q =>
    have hv : Gets (rank g) (side (.upper q)) (vs q.val.1.val) :=
      (from_w_src hg q).more hu (by intro x hx; simp [side] at hx ⊢; tauto)
    have he : Gets (rank g) (side (.upper q)) {sig (.prime q)} := gets_of_sub _ (by simp [side])
    exact (gets_insert hu he hv).then_get hu (auxiliary hg _ (.prime q) rfl rfl rfl)
  | lower q =>
    have hv : Gets (rank g) (side (.lower q)) (vs q.val.1.val) :=
      (from_helper hg q).more hu (by intro x hx; simp [side] at hx ⊢; tauto)
    have he : Gets (rank g) (side (.lower q)) {sig (.w q)} := gets_of_sub _ (by simp [side])
    exact (gets_insert hu he hv).then_get hu (from_w_vs hg q)

open Lean in
run_cmd do
  for n in #[``input_safe, ``local_map, ``gets_full, ``auxiliary, ``from_w_src, ``from_w_vs, ``from_helper, ``decode] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end
