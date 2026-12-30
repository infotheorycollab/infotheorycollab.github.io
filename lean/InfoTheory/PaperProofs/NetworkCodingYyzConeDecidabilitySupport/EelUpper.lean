import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelContraction
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.NetworkCone

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace System
open IC
variable {n : ℕ} (D : System n) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : D.edges.Nonempty)

/-- The three receiver families. Local requests are discarded. -/
def eel (hp : 0 < p) (hq : 0 < q) (he : D.edges.Nonempty) : IC n where
  w i := if i ∈ D.src then p else q
  pos i := by split <;> assumption
  bc := q * D.edges.card
  hbc := Nat.mul_pos hq (card_pos.mpr he)
  demands := (D.edges.image fun e => (e,D.src)) ∪
    (D.edges.image fun e => (e,D.prev e)) ∪ D.demands.filter (fun z => z.1 ∉ z.2)

lemma eel_nonempty : (D.eel hp hq he).demands.Nonempty := by
  obtain ⟨e,hm⟩ := he
  exact ⟨(e,D.src),mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨e,hm,rfl⟩))⟩

lemma eel_nonlocal : ∀ z ∈ (D.eel hp hq he).demands, z.1 ∉ z.2 := by
  intro z hz
  rcases mem_union.mp hz with h|h
  · rcases mem_union.mp h with h|h
    · obtain ⟨e,hm,rfl⟩ := mem_image.mp h
      exact mem_compl.mp hm
    obtain ⟨e,hm,rfl⟩ := mem_image.mp h
    have hi := mem_compl.mp hm
    exact fun h' => (lt_irrefl e) (D.order e hi e h' hi)
  exact (mem_filter.mp h).2

variable {D hp hq he} {h : Space (n+1)} {r : ℝ}

lemma eel_all (hf : (D.eel hp hq he).feasible h r) :
    after h univ = after h D.src := by
  have hz : D.edges ∪ D.src = univ := by simp [edges]
  rw [←hz]
  apply after_closed hf.1
  intro e hm
  exact hf.2.2.2.2 (e,D.src) (mem_union_left _
    (mem_union_left _ (mem_image.mpr ⟨e,hm,rfl⟩)))

lemma eel_budget (hf : (D.eel hp hq he).feasible h r) :
    before h D.src + (∑ e ∈ D.edges, before h {e}) ≤ after h D.src + (q:ℝ)*D.edges.card := by
  have ha := before_le_after hf.1 univ
  rw [eel_all hf,hf.2.1,← sum_add_sum_compl D.src] at ha
  rw [before_sum hf.1 hf.2.1]
  have hb : h {Fin.last n} ≤ (q:ℝ)*D.edges.card := by
    simpa only [eel,Nat.cast_mul] using hf.2.2.2.1
  exact ha.trans (add_le_add le_rfl hb)

lemma eel_floor (hf : (D.eel hp hq he).feasible h r) (e : Fin n) (hm : e ∈ D.edges) :
    (q:ℝ)*r ≤ before h {e} := by
  simpa [eel,show e ∉ D.src from mem_compl.mp hm] using (hf.2.2.1 e).1

lemma eel_sum (hf : (D.eel hp hq he).feasible h r) :
    (q:ℝ)*D.edges.card*r ≤ ∑ e ∈ D.edges, before h {e} := by
  have hl := sum_le_sum (s:=D.edges) (eel_floor hf)
  rw [sum_const,nsmul_eq_mul] at hl
  linarith

theorem eel_le_one (hf : (D.eel hp hq he).feasible h r) : r ≤ 1 := by
  have ha : (0:ℝ) < q := by exact_mod_cast hq
  have hb : (0:ℝ) < D.edges.card := by exact_mod_cast card_pos.mpr he
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith [eel_budget hf,eel_sum hf,after_le hf.1 D.src]

lemma eel_source_eq (hf : (D.eel hp hq he).feasible h 1) :
    after h D.src = before h D.src := by
  exact le_antisymm (after_le hf.1 _) (by linarith [eel_budget hf,eel_sum hf])

lemma eel_source_single (hf : (D.eel hp hq he).feasible h 1) (i : Fin n) (hi : i ∈ D.src) :
    after h {i} = before h {i} := by
  have e := sum_bound (Known.almostEntropic_isPolymatroid (after_ae hf.1)) D.src
  rw [eel_source_eq hf,before_sum hf.1 hf.2.1] at e
  have hz : (∑ j ∈ D.src, (before h {j} - after h {j})) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (le_antisymm e (sum_le_sum fun _ _ => after_le hf.1 _))
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sub_nonneg.mpr (after_le hf.1 _))).mp hz i hi)).symm

lemma eel_edge_single (hf : (D.eel hp hq he).feasible h 1) (i : Fin n) (hi : i ∈ D.edges) :
    before h {i} = q := by
  have hz : (∑ j ∈ D.edges, (before h {j} - (q:ℝ)*1)) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith [eel_sum hf,eel_budget hf,eel_source_eq hf]
  simpa using sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j hj =>
    sub_nonneg.mpr (eel_floor hf j hj))).mp hz i hi)

/-- At rate one the received broadcast has zero information about the
original sources. Contracting it therefore recovers a valid network rank. -/
theorem eel_extract (hf : (D.eel hp hq he).feasible h 1) :
    ∃ x ∈ D.outer, D.positiveRank x ((p:ℝ)/q) := by
  have ho : after h ∈ D.outer := by
    refine ⟨after_ae hf.1,?_,?_⟩
    · unfold independent
      rw [eel_source_eq hf,before_sum hf.1 hf.2.1]
      exact sum_congr rfl fun i hi => (eel_source_single hf i hi).symm
    intro e hmem
    exact hf.2.2.2.2 (e,D.prev e) (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨e,hmem,rfl⟩)))
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  refine ⟨(q:ℝ)⁻¹ • after h,D.outer_cone.scale (by positivity) ho,?_,by positivity,?_,?_⟩
  · intro z hz
    by_cases hi : z.1 ∈ z.2
    · rw [insert_eq_of_mem hi]
    simp only [Pi.smul_apply,hf.2.2.2.2 z (mem_union_right _ (mem_filter.mpr ⟨hz,hi⟩))]
  · intro i hi
    have hm : (p:ℝ) ≤ before h {i} := by simpa [eel,hi] using (hf.2.2.1 i).1
    rw [Pi.smul_apply,smul_eq_mul,eel_source_single hf i hi,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hm hq'.le
  intro e hmem
  rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,div_le_iff₀ hq',one_mul]
  exact (after_le hf.1 _).trans_eq (eel_edge_single hf e hmem)

end System

open Lean in
run_cmd do
  for n in #[``System.eel_le_one, ``System.eel_extract] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
