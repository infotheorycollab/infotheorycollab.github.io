import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Region
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open IC Filter Topology
namespace Region
variable {n : ℕ} (G : IndexCodingInstance n) {h : Space (n+1)}

theorem closed_free : IsClosed (free G) := by
  have ev (A : Finset (Fin (n+1))) := continuous_apply A (A:=fun _ => ℝ)
  have hs : IsClosed {x : Space (n+1) | ∀ i : Fin n, before x {i} = 1} :=
    closed_all fun i => isClosed_eq (ev (lift {i})) continuous_const
  have ht : IsClosed {x : Space (n+1) | before x univ = n} :=
    isClosed_eq (ev (lift univ)) continuous_const
  have ha (A : Finset (Fin n)) : Continuous (fun x : Space (n+1) => after x A) :=
    (ev (insert (Fin.last n) (lift A))).sub (ev {Fin.last n})
  have hd : IsClosed {x : Space (n+1) | ∀ i,
      after x (insert i (known G i)) = after x (known G i)} :=
    closed_all fun i => isClosed_eq (ha _) (ha _)
  exact (almost_cone _).closed.inter (hs.inter (ht.inter hd))

theorem compact_fixed : IsCompact (fixed G) := by
  have he : IsClosed {x : Space (n+1) | x univ = before x univ} :=
    isClosed_eq (continuous_apply _) (continuous_apply (lift univ))
  exact isCompact_Icc.of_isClosed_subset ((closed_free G).inter he)
    (fun _ h => bounded G (fixed_sub G h))

theorem compact_capped : IsCompact (capped G) := by
  have he : IsClosed {x : Space (n+1) | costY x ≤ n} :=
    isClosed_le (continuous_apply {Fin.last n}) continuous_const
  exact isCompact_Icc.of_isClosed_subset ((closed_free G).inter he) (fun _ => bounded G)

theorem convex_free : Convex ℝ (free G) := by
  intro x hx y hy a b ha hb hab
  have c := almost_cone (n+1)
  refine ⟨c.add (c.scale ha hx.1) (c.scale hb hy.1),?_,?_,?_⟩
  · intro i
    change a*before x {i} + b*before y {i} = 1
    rw [hx.2.1 i,hy.2.1 i,mul_one,mul_one,hab]
  · change a*before x univ + b*before y univ = _
    rw [hx.2.2.1,hy.2.2.1,← add_mul,hab,one_mul]
  intro i
  have he (A : Finset (Fin n)) : after (a • x + b • y) A = a*after x A + b*after y A := by
    simp only [after,contract_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,he,hx.2.2.2 i,hy.2.2.2 i]

theorem convex_fixed : Convex ℝ (fixed G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_free G hx.1 hy.1 ha hb hab,?_⟩
  change a*x univ + b*y univ = a*before x univ + b*before y univ
  rw [hx.2,hy.2]

theorem convex_capped : Convex ℝ (capped G) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_free G hx.1 hy.1 ha hb hab,?_⟩
  change a*costY x + b*costY y ≤ _
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by rw [← add_mul,hab,one_mul])

end Region

open Lean in
run_cmd do
  for n in #[``Region.closed_free, ``Region.compact_fixed, ``Region.compact_capped, ``Region.convex_free, ``Region.convex_fixed, ``Region.convex_capped] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
