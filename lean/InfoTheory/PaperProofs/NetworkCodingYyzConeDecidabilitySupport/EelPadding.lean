import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.EelCode

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology Finset
open scoped Classical

namespace System
variable {n : ℕ} {D : System n} {p q : ℕ} {hp : 0 < p} {hq : 0 < q}
    {he : D.edges.Nonempty} {h : Space n}

abbrev Pad (a d : ℝ) := Fin ⌈d/a⌉₊ → ZMod 2

lemma pad_bits (a d : ℝ) : bits (Pad a d) = ⌈d/a⌉₊ := by
  unfold Pad bits log2
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

lemma pad_limit {a : ℕ → ℝ} (hp : ∀ k, 0 < a k) (ha : Tendsto a atTop (𝓝 0))
    {d : ℝ} (hd : 0 ≤ d) : Tendsto (fun k => a k * bits (Pad (a k) d)) atTop (𝓝 d) := by
  have hu := ha.const_add d
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro k
    dsimp only
    rw [pad_bits,mul_comm]
    exact (div_le_iff₀ (hp k)).mp (Nat.le_ceil _)
  intro k
  dsimp only
  rw [pad_bits]
  have hlt := Nat.ceil_lt_add_one (div_nonneg hd (hp k).le)
  have m := mul_lt_mul_of_pos_left hlt (hp k)
  rw [mul_add,mul_div_cancel₀ _ (hp k).ne',mul_one] at m
  exact m.le

def slack (D : System n) (q : ℕ) (h : Space n) (i : Fin n) :=
  if i ∈ D.src then 0 else (q:ℝ) - h {i}

lemma slack_sum (D : System n) (q : ℕ) (h : Space n) (hi : D.independent h) :
    ∑ i, (h {i} + D.slack q h i) = h D.src + (q:ℝ)*D.edges.card := by
  rw [← sum_add_sum_compl D.src]
  have a : (∑ i ∈ D.src, (h {i} + D.slack q h i)) = h D.src := by
    rw [hi]
    exact sum_congr rfl fun i hm => by simp [slack,hm]
  have b : (∑ i ∈ D.srcᶜ, (h {i} + D.slack q h i)) = ∑ _ ∈ D.srcᶜ, (q:ℝ) :=
    sum_congr rfl fun i hm => by simp [slack,mem_compl.mp hm]
  rw [a,b,sum_const,nsmul_eq_mul,mul_comm]
  rfl

lemma correction_vanish (ho : h ∈ D.outer) (hd : D.decoded h)
    (d : Fin n × Finset (Fin n)) (hm : d ∈ (D.eel hp hq he).demands) :
    h (insert d.1 d.2) = h d.2 := by
  rcases mem_union.mp hm with h'|h'
  · rcases mem_union.mp h' with h'|h'
    · obtain ⟨e,_,rfl⟩ := mem_image.mp h'
      have hm := D.outer_poly ho
      exact le_antisymm ((hm.2.1 _ _ (subset_univ _)).trans_eq (total_eq_sources hm ho.2.2))
        (hm.2.1 _ _ (subset_insert ..))
    obtain ⟨e,hem,rfl⟩ := mem_image.mp h'
    exact ho.2.2 e hem
  exact hd d (mem_filter.mp h').1

theorem eel_construct (d : Density n) (hp : 0 < p) (hq : 0 < q) (he : D.edges.Nonempty)
    (ho : h ∈ D.outer) (hcap : D.capped h) (hf : D.positiveRank h ((p:ℝ)/q)) :
    1 ∈ (D.eel hp hq he).zeroRates := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let v := (q:ℝ) • h
  have hv : v ∈ D.outer := D.outer_cone.scale hq'.le ho
  have hd : D.decoded v := by
    intro z hz
    simp [v,hf.1 z hz]
  obtain ⟨T,a,ha,h0,ht⟩ := d v hv.1
  let A k i := Pad (a k) (D.slack q v i)
  let I := D.eel hp hq he
  choose C hc hu using fun k => D.direct_code (T k) (A k) I
  have hn (i) : 0 ≤ D.slack q v i := by
    unfold slack
    split
    · exact le_rfl
    rename_i hi
    apply sub_nonneg.mpr
    change (q:ℝ)*h {i} ≤ q
    exact mul_le_of_le_one_right hq'.le (hf.2.2.2 i (mem_compl.mpr hi))
  have hm (i) : Tendsto (fun k => a k * bits ((C k).X i)) atTop
      (𝓝 (v {i} + D.slack q v i)) := by
    simp_rw [hc,mul_add]
    exact (ht _).add (pad_limit ha h0 (hn i))
  have hs (i) : (I.w i:ℝ)*1 ≤ v {i} + D.slack q v i := by
    by_cases hi : i ∈ D.src
    · have hk := (div_le_iff₀ hq').mp (hf.2.2.1 i hi)
      simp [I,eel,hi,slack,v,mul_comm]
      linarith
    simp [I,eel,hi,slack]
  have hs' (i) : v {i} + D.slack q v i ≤ (I.w i:ℝ)*I.bc := by
    have hb : (1:ℝ) ≤ I.bc := by exact_mod_cast I.hbc
    by_cases hi : i ∈ D.src
    · have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
      have hk := mul_le_mul_of_nonneg_left (hcap i hi) hq'.le
      have hp'' := mul_le_mul_of_nonneg_right hp' (show (0:ℝ) ≤ I.bc by positivity)
      simp only [I,eel,if_pos hi,slack,v,Pi.smul_apply,smul_eq_mul,Nat.cast_mul] at hp'' ⊢
      linarith
    simp only [I,eel,if_neg hi,slack,add_sub_cancel]
    exact le_mul_of_one_le_right hq'.le hb
  have hx : Tendsto (fun k => a k * totalBits (T k) (A k)) atTop
      (𝓝 (v D.src + (q:ℝ)*D.edges.card)) := by
    rw [← slack_sum D q v hv.2.1]
    apply IC.sum_limit (x:=fun k i => bits (Alphabet (T k) (A k) i))
    intro i _
    simpa only [hc,Alphabet,bits_prod,Cosets.singleton] using hm i
  have hu' (k) : 0 ≤ totalBits (T k) (A k) := by
    apply sum_nonneg
    intro i _
    unfold bits log2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)) (Real.log_pos one_lt_two).le
  have hh := IC.overhead_limit ha hu' h0 hx
  have hz : Tendsto (fun k => a k * correction I (T k).rank) atTop (𝓝 0) := by
    let y (k : ℕ) (z : Fin n × Finset (Fin n)) :=
      (T k).rank (insert z.1 z.2) - (T k).rank z.2
    have hy : ∀ z ∈ I.demands, Tendsto (fun k => a k * y k z) atTop (𝓝 0) := by
      intro z hmem
      have hy := (ht (insert z.1 z.2)).sub (ht z.2)
      rw [correction_vanish hv hd z hmem,sub_self] at hy
      simpa only [y,mul_sub] using hy
    simpa only [correction,y,sum_const_zero] using
      IC.sum_limit (x:=y) (u:=fun _ => 0) I.demands hy
  have hw := ((hx.sub (ht D.src)).add hh).add hz
  rw [add_sub_cancel_left,add_zero,add_zero] at hw
  refine I.limit_code zero_le_one ha hm (fun i => ⟨hs i,hs' i⟩) ?_ hw (by simp [I,eel])
  intro k
  refine (mul_le_mul_of_nonneg_left (hu k) (ha k).le).trans_eq ?_
  simp only [mul_add,mul_sub]

end System

open Lean in
run_cmd do
  for n in #[``System.eel_construct] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
