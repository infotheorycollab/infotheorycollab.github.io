import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPRecover
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GadgetIC
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
open Finset
open scoped Classical
variable {Z W : Type} [DecidableEq Z] [DecidableEq W]

open Gadget

lemma cover_poly {r : Finset W → ℝ} (hr : Poly r) (f : Z → Finset W) :
    Poly (fun S => r (S.biUnion f)) where
  empty_eq_zero := by simp [hr.empty_eq_zero]
  mono _ _ h := hr.mono (biUnion_subset_biUnion_of_subset_left f h)
  submod S U := by
    have e : (S ∪ U).biUnion f = S.biUnion f ∪ U.biUnion f := by
      ext; simp; grind
    rw [e]
    exact (add_le_add le_rfl (hr.mono (subset_inter
      (biUnion_subset_biUnion_of_subset_left f inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left f inter_subset_right)))).trans
        (hr.submod _ _)

lemma mass_poly {w : Z → ℝ} (hw : ∀ z, 0 ≤ w z) : Poly (mass w) where
  empty_eq_zero := by simp [mass]
  mono _ _ h := mass_mono hw h
  submod S T := (modular w S T).le

variable {n : ℕ} [NeZero n]

/-- Free source labels correspond to all nonempty proper sets. The full
source instead carries the polymatroid on n base coordinates. -/
def points : Label n → Finset (Fin n)
  | .inl A => if A = full n then univ else ∅
  | .inr (.v i) => {i}
  | .inr (.e _) | .inr (.prime _) => univ
  | .inr (.w p) => p.val.1.val
  | .inr (.helper p) => insert p.val.2 p.val.1.val

def extra : Label n → Finset (Part n)
  | .inl A => {A}
  | .inr (.w p) => {p.val.1}
  | _ => ∅

def free (g : Finset (Fin n) → ℝ) (A : Part n) :=
  if A = full n then 0 else g A.val

def base (g : Finset (Fin n) → ℝ) (S : Finset (Label n)) :=
  g (S.biUnion points) + mass (free g) (S.biUnion extra)

def rank (g : Finset (Fin n) → ℝ) := cap (base g) (weight g)

variable {g : Finset (Fin n) → ℝ}

lemma base_poly (hg : Poly g) : Poly (base g) := by
  have hw : ∀ A, 0 ≤ free g A := by
    intro A
    unfold free
    split <;> first | exact le_rfl | exact hg.nonneg _
  exact (cover_poly hg points).add (cover_poly (mass_poly hw) extra)

lemma proper (p : Pair n) : p.val.1 ≠ full n := by
  intro e
  exact p.property (by rw [e]; exact mem_univ _)

lemma weight_nonneg (hg : Poly g) (z : Label n) : 0 ≤ weight g z := by
  rcases z with A|x
  · exact hg.nonneg _
  cases x with
  | v i => exact hg.nonneg _
  | w p => exact hg.nonneg _
  | helper p =>
    exact sub_nonneg.mpr (hg.mono (singleton_subset_iff.mpr (mem_insert_self ..)))
  | _ => exact sub_nonneg.mpr (hg.mono (subset_univ _))

lemma rank_poly (hg : Poly g) : Poly (rank g) :=
  cap_poly (base_poly hg) (weight_nonneg hg)

lemma src_eq (hg : Poly g) (A : Part n) : base g {src A} = g A.val := by
  by_cases h : A = full n
  · subst A
    simp [base,mass,src,points,extra,free,full]
  simp [base,mass,src,points,extra,free,h,hg.empty_eq_zero]

lemma base_bound (hg : Poly g) (z : Label n) : weight g z ≤ base g {z} := by
  rcases z with A|x
  · exact (src_eq hg A).symm.le
  cases x with
  | v i => simp [base,mass,points,extra,weight,cost]
  | w p => simp [base,mass,points,extra,weight,cost,free,proper p,hg.nonneg]
  | helper p =>
    simp [base,mass,points,extra,weight,cost,hg.nonneg]
  | _ => simp [base,mass,points,extra,weight,cost,hg.nonneg]

theorem single (hg : Poly g) (z : Label n) : rank g {z} = weight g z :=
  cap_single (base_poly hg) z (base_bound hg z)

lemma points_vs (A : Finset (Fin n)) : (vs A).biUnion points = A := by
  ext i
  simp [vs,sig,points]

lemma extra_vs (A : Finset (Fin n)) : (vs A).biUnion extra = ∅ := by
  ext i
  simp [vs,sig,extra]

open Lean in
run_cmd do
  for n in #[``cover_poly, ``mass_poly, ``points, ``extra, ``free, ``base, ``rank, ``base_poly, ``proper, ``weight_nonneg, ``rank_poly, ``src_eq, ``base_bound, ``single, ``points_vs, ``extra_vs] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertLP
end
