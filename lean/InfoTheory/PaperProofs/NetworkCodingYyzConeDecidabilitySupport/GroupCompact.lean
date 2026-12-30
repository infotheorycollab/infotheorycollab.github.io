import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupRank
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupLimit

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace IC
variable {n : ℕ} (I : IC n) {r : ℝ}

def approx (h : Space (n+1)) (r ε : ℝ) :=
  InAlmostEntropicCone (n+1) h ∧
  before h univ = ∑ i, before h {i} ∧
  (∀ i, (I.w i:ℝ)*r - ε ≤ before h {i} ∧ before h {i} ≤ (I.w i:ℝ)*I.bc + ε) ∧
  h {Fin.last n} ≤ I.bc + ε ∧
  (∀ p ∈ I.demands, after h (insert p.1 p.2) = after h p.2)

def bound : ℝ := (∑ i, ((I.w i:ℝ)*I.bc + 1)) + (I.bc + 1)
def box : Set (Space (n+1)) := Set.Icc 0 (fun _ => I.bound)
lemma bounded {h : Space (n+1)} {ε : ℝ} (ha : I.approx h r ε) (he : ε ≤ 1) :
    h ∈ I.box := by
  obtain ⟨hh,hi,hw,hb,_⟩ := ha
  have hp := Known.almostEntropic_isPolymatroid hh
  have hu : insert (Fin.last n) (lift univ) = univ := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    intro j
    simp [lift]
  have hk : h (insert (Fin.last n) (lift univ)) ≤ h (lift univ) + h {Fin.last n} := by
    simpa using bounded_union hp (lift univ) {Fin.last n}
  rw [hu] at hk
  have hs : before h univ ≤ ∑ i, ((I.w i:ℝ)*I.bc + 1) := by
    rw [hi]
    exact sum_le_sum fun i _ => (hw i).2.trans (by linarith)
  exact ⟨fun A => (hp.1.ge.trans (hp.2.1 _ _ (empty_subset A))), fun A =>
    (hp.2.1 _ _ (subset_univ A)).trans (hk.trans (add_le_add hs (hb.trans (by linarith))))⟩

def projection : Set (ℝ × ℝ) := {z | ∃ h : I.box, I.approx h.val z.1 z.2}

lemma closed_projection : IsClosed I.projection := by
  letI : CompactSpace I.box := isCompact_iff_compactSpace.mp isCompact_Icc
  let F := {z : (ℝ × ℝ) × I.box | I.approx z.2.val z.1.1 z.1.2}
  have hF : IsClosed F := by
    have hv : Continuous (fun z : (ℝ × ℝ) × I.box => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have ev (A : Finset (Fin (n+1))) := (continuous_apply A (A:=fun _ => ℝ)).comp hv
    have hi : IsClosed {z : (ℝ × ℝ) × I.box |
        before z.2.val univ = ∑ i, before z.2.val {i}} :=
      isClosed_eq (ev (lift univ)) (continuous_finsetSum _ fun i _ => ev (lift {i}))
    have hw : IsClosed {z : (ℝ × ℝ) × I.box | ∀ i,
        (I.w i:ℝ)*z.1.1 - z.1.2 ≤ before z.2.val {i} ∧
          before z.2.val {i} ≤ (I.w i:ℝ)*I.bc + z.1.2} := by
      apply closed_all
      intro i
      exact (isClosed_le (by fun_prop) (ev (lift {i}))).inter
        (isClosed_le (ev (lift {i})) (by fun_prop))
    have hb : IsClosed {z : (ℝ × ℝ) × I.box |
        z.2.val {Fin.last n} ≤ (I.bc:ℝ) + z.1.2} :=
      isClosed_le (ev _) (by fun_prop)
    have hd : IsClosed {z : (ℝ × ℝ) × I.box | ∀ p ∈ I.demands,
        after z.2.val (insert p.1 p.2) = after z.2.val p.2} := by
      apply closed_all_mem
      intro p
      exact isClosed_eq ((ev (side (insert p.1 p.2))).sub (ev {Fin.last n}))
        ((ev (side p.2)).sub (ev {Fin.last n}))
    exact ((almost_cone _).closed.preimage hv).inter (hi.inter (hw.inter (hb.inter hd)))
  have he : I.projection = Prod.fst '' F := by
    ext z
    exact ⟨fun ⟨h,hh⟩ => ⟨(z,h),hh,rfl⟩,fun ⟨⟨_,h⟩,hh,rfl⟩ => ⟨h,hh⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hF

lemma outer_iff : r ∈ I.outerRates ↔ 0 ≤ r ∧ (r,0) ∈ I.projection := by
  have he (h) : I.approx h r 0 ↔ I.feasible h r := by simp [approx,feasible]
  constructor
  · rintro ⟨hr,h,hh⟩
    exact ⟨hr,⟨h,I.bounded ((he h).mpr hh) zero_le_one⟩,(he h).mpr hh⟩
  rintro ⟨hr,h,hh⟩
  exact ⟨hr,_,(he _).mp hh⟩

lemma zero_to_outer (hr : r ∈ I.zeroRates) : r ∈ I.outerRates := by
  refine I.outer_iff.mpr ⟨hr.1,?_⟩
  have ht : Tendsto (fun e : ℝ => (r,e)) (𝓝[>] (0:ℝ)) (𝓝 (r,0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  refine I.closed_projection.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with ε hε hu
  obtain ⟨C,a,ha,hl,hh,hb⟩ := hr.2 ε hε
  have hk : I.approx (a • C.rank) r ε := by
    refine ⟨(almost_cone _).scale ha.le C.almost,?_,?_,?_,?_⟩
    · have hi := C.independent
      unfold before at hi
      simp only [before,Pi.smul_apply,smul_eq_mul,hi,mul_sum]
    · intro i
      change (I.w i:ℝ)*r - ε ≤ a * before C.rank {i} ∧ a * before C.rank {i} ≤ _
      rw [C.single]
      exact ⟨hl i,hh i⟩
    · exact (mul_le_mul_of_nonneg_left C.broadcast ha.le).trans hb
    intro p hp
    have e := C.receiver p hp
    simp only [after,contract_apply] at e
    simp only [after,contract_apply,Pi.smul_apply,smul_eq_mul,← mul_sub,e]
  exact ⟨⟨_,I.bounded hk (le_of_lt hu)⟩,hk⟩

theorem zero_eq_outer (d : Density (n+1)) : I.zero = I.outer := by
  have he : I.zeroRates = I.outerRates := Set.ext fun _ =>
    ⟨I.zero_to_outer,I.achieved d⟩
  rw [zero,outer,he]

lemma outer_closed : IsClosed I.outerRates := by
  have he : I.outerRates = Set.Ici 0 ∩ (fun z => (z,(0:ℝ))) ⁻¹' I.projection :=
    Set.ext fun _ => I.outer_iff
  rw [he]
  exact isClosed_Ici.inter (I.closed_projection.preimage (by fun_prop))

theorem outer_attained (hb : BddAbove I.outerRates) :
    ∃ h, I.feasible h I.outer :=
  (I.outer_closed.csSup_mem ⟨_,I.zero_to_outer I.zero_mem⟩ hb).2

end IC

open Lean in
run_cmd do
  for n in #[``IC.outer_attained, ``IC.zero_eq_outer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
