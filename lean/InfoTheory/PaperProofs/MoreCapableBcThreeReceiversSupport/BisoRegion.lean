import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoOrder

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

variable {L M N : Law} {Y Z T : Type} [Fintype Y] [Fintype Z] [Fintype T]
  {A : DMC Bool Y} {B : DMC Bool Z} {C : DMC Bool T}

/-- Inputs supplied by the coding theorem, merging converse and rate transfer. -/
structure Inputs (A : DMC Bool Y) (B : DMC Bool Z) (C : DMC Bool T) : Prop where
  theta : ∀ (r : Rate) (l : Tower Bool), Positive r →
    r.2.2 ≤ l.outer.info C → r.2.1 ≤ l.middle B →
    r.1 + r.2.1 ≤ l.middle B + l.avg A → r.1 + r.2.1 ≤ l.outer.avg A →
    r.1 + r.2.1 + r.2.2 ≤ A.mutualInfo l.outer.mix → r ∈ supMC A B C
  outer : capacity A B C ⊆ outerA A B C
  inner : supMC A B C ⊆ capacity A B C
  merge : ∀ r ∈ capacity A B C, (r.1+r.2.1,r.2.2) ∈ pairRegion A C

def inequalities (L M N : Law) (r : Rate) (x y : ℝ) :=
  r.2.2 ≤ N.cap - N.f y ∧ r.2.1 ≤ M.f y - M.f x ∧ r.1+r.2.1 ≤ L.f y ∧
  r.1+r.2.1 ≤ M.f y - M.f x + L.f x ∧ r.1+r.2.1+r.2.2 ≤ L.cap

def region (L M N : Law) : Set Rate :=
  {r | Positive r ∧ ∃ x y, x ∈ Half ∧ y ∈ Half ∧ x ≤ y ∧ inequalities L M N r x y}

lemma weighted {U : Type} [Fintype U] (w : ProbDist U) {b : ℝ} {v : U → ℝ}
    (hv : ∀ i, v i ∈ Icc 0 b) : (∑ i, w.pmf i * v i) ∈ Icc 0 b := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg _) (hv i).1,?_⟩
  calc
    _ ≤ ∑ i, w.pmf i * b := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hv i).2 (w.nonneg i)
    _ = b := by rw [← Finset.sum_mul,w.sum_one,one_mul]

lemma Rep.avg (ha : Rep A L) (l : Layer Bool) : l.avg A ∈ Icc 0 L.cap :=
  weighted l.weight fun i => ha.bounds (l.row i)

lemma Rep.inner (ha : Rep A L) (l : Tower Bool) : l.avg A ∈ Icc 0 L.cap :=
  weighted l.weight fun i => ha.avg (l.inner i)

lemma jensen (ha : Rep A L) (hb : Rep B M) {H : ℝ → ℝ}
    (hH : ConvexOn ℝ (Icc 0 L.cap) H) (he : ∀ q ∈ Half, H (L.f q) = M.f q)
    (l : Layer Bool) : H (l.avg A) ≤ l.avg B := by
  have hj := hH.map_sum_le (p := fun i => A.mutualInfo (l.row i))
    (fun i _ => l.weight.nonneg i) l.weight.sum_one (fun i _ => ha.bounds _)
  simp only [smul_eq_mul,across ha hb he] at hj
  exact hj

lemma Compare.lower (h : Compare L M) (ha : Rep A L) (hb : Rep B M)
    (l : Tower Bool) {x : ℝ} (hx : x ∈ Half) (heq : L.f x = l.avg A) :
    M.f x ≤ l.avg B := by
  obtain ⟨H,hH,he⟩ := h
  have hj := hH.map_sum_le (p := fun i => (l.inner i).avg A)
    (fun i _ => l.weight.nonneg i) l.weight.sum_one (fun i _ => ha.avg _)
  simp only [smul_eq_mul] at hj
  rw [← he x hx, heq]
  exact hj.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (jensen ha hb hH he (l.inner i)) (l.weight.nonneg i))

lemma Compare.upper (h : Compare L M) (ha : Rep A L) (hb : Rep B M)
    (l : Layer Bool) {y : ℝ} (hy : y ∈ Half) (hm : M.live)
    (hle : l.avg B ≤ M.f y) : l.avg A ≤ L.f y := by
  obtain ⟨H,hH,he⟩ := h
  obtain ⟨x,hx,e⟩ := L.pre (ha.avg l)
  have hxy := (jensen ha hb hH he l).trans hle
  rw [←e,he x hx] at hxy
  rw [←e]
  exact L.mono hx hy (((Law.strict hm).le_iff_le hx hy).mp hxy)

lemma live_of_mc (h : MC A B) (ha : Rep A L) (hb : Rep B M) (hm : M.live) : L.live := by
  have p : M.f 0 < M.f (1/2) := Law.strict hm zero_mem half_mem (by norm_num)
  have e := h (ProbDist.bernoulli (1/2) (by norm_num) (by norm_num))
  rw [ha,hb] at e
  change M.f (1/2) ≤ L.f (1/2) at e
  by_contra hn
  rw [Law.dead hn] at e
  rw [Law.zero] at p
  exact p.not_ge e

lemma converse (ha : Rep A L) (hb : Rep B M) (hc : Rep C N)
    (hab : Compare L M) (hbc : Compare M N) (hmc : MC B C)
    (h : Inputs A B C) : capacity A B C ⊆ region L M N := by
  intro r hr
  obtain ⟨hp,l,h3,h2,h12,ht⟩ := h.outer hr
  obtain ⟨_,_,p,hp3,hp12,_⟩ := h.merge r hr
  change r.2.2 ≤ p.info C at hp3
  change r.1 + r.2.1 ≤ p.avg A at hp12
  unfold Layer.info at h3 hp3
  unfold Tower.middle at h2 h12
  have gy : ∃ y ∈ Half, N.f y = N.cap - r.2.2 ∧ (y = 1/2 ∨ N.live) := by
    by_cases hn : N.live
    · obtain ⟨y,hy,e⟩ := N.pre (show N.cap-r.2.2 ∈ Icc 0 N.cap from
        ⟨by linarith [(hc.bounds l.outer.mix).2,(hc.avg l.outer).1],by linarith [hp.2.2]⟩)
      exact ⟨y,hy,e,Or.inr hn⟩
    refine ⟨_,half_mem,?_,Or.inl rfl⟩
    have z : N.cap = 0 := Law.dead hn _
    change N.cap = _
    linarith [(hc.bounds l.outer.mix).2,(hc.avg l.outer).1,hp.2.2]
  obtain ⟨y,hy,e,hyn⟩ := gy
  have u : p.avg A ≤ L.f y ∧ l.outer.avg B ≤ M.f y := by
    rcases hyn with rfl|hn
    · exact ⟨(ha.avg _).2,(hb.avg _).2⟩
    have hm := live_of_mc hmc hb hc hn
    exact ⟨hab.upper ha hb p hy hm (hbc.upper hb hc p hy hn
      (by linarith [(hc.bounds p.mix).2])), hbc.upper hb hc l.outer hy hn
      (by linarith [(hc.bounds l.outer.mix).2])⟩
  obtain ⟨x,hx,ex⟩ := L.pre (ha.inner l)
  have low := hab.lower ha hb l hx ex
  have hxy : x ≤ y := by
    rcases hyn with rfl|hn
    · exact hx.2
    exact ((Law.strict (live_of_mc hmc hb hc hn)).le_iff_le hx hy).mp
      (by linarith [hp.2.1,u.2])
  refine ⟨hp,x,y,hx,hy,hxy,?_,?_,hp12.trans u.1,?_,ht.trans (ha.bounds _).2⟩
  all_goals linarith [u.2]

open Lean in
run_cmd do
  for n in #[``converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
