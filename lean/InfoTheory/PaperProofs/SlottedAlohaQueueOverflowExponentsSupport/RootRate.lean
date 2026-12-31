import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.PerronRoot

/-! A unique finite-box Perron crossing and its consequence for the
stationary queue, using no assumptions about the eigenvalue curve. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box.Killed
open Set Real Filter Topology Finset Function Drift
variable {ι Ω S : Type*} [Fintype ι] [Nonempty ι] {x y b : ℝ}
variable (K : Killed ι Ω) {v : ι → ℝ}

lemma no_larger (hx : 1 < x) (hf : K.FiniteAt x) (hy : x < y) (hf' : K.FiniteAt y)
    (hv : Pos v) (hh : v ≤ K.T x v) (hl : K.loops) (hp : K.paths) :
    ¬ Perron (K.T y) := by
  rintro ⟨w,hw,he⟩
  obtain ⟨u,hu,hs⟩ := K.sub_strict hx hf hy hf' hv hh hl
  obtain ⟨a,ha,hl',j,hj⟩ := scale_touch hu.nt hw
  have ht := K.primitive (one_pos.trans (hx.trans hy)) hf' (K.self hl) hp
  have hg := ht.mono hl' j
  rw [ht.scale _ ha,he] at hg
  exact (hs j).not_ge (hg.trans_eq hj.symm)

theorem unique (hb : 1 < b) (hf : K.FiniteAt b) (hr : (1:ι → ℝ) ≤ K.T b 1)
    (hl : K.loops) (hp : K.paths) (he : K.exit) :
    ∃ x ∈ Ioc 1 b, Perron (K.T x) ∧
      (∀ y > 1, K.FiniteAt y → Perron (K.T y) → y = x) ∧
      (∀ y ≥ 1, ∀ u, Nontriv u → u ≤ K.T y u → x ≤ y) := by
  have ha (t : ℝ) (ht : t ∈ Icc 1 b) :=
    K.primitive (one_pos.trans_le ht.1) (K.smaller hb.le hf ht) (K.self hl) hp
  obtain ⟨x,hx,hfix,hm⟩ := crossing K.T hb ha (K.joint hb.le hf) (K.left he).1 (K.left he).2 hr
  refine ⟨x,hx,hfix,?_,?_⟩
  · intro y hy hf' hy'
    rcases lt_trichotomy y x with h|h|h
    · obtain ⟨v,hv,hv'⟩ := hy'
      exact False.elim (h.not_ge (hm y ⟨hy.le,h.le.trans hx.2⟩ v hv.nt hv'.ge))
    · exact h
    obtain ⟨v,hv,hv'⟩ := hfix
    exact False.elim (K.no_larger hx.1 (K.smaller hb.le hf ⟨hx.1.le,hx.2⟩)
      h hf' hv hv'.ge hl hp hy')
  intro y hy u hu hu'
  rcases le_total b y with h|h
  · exact hx.2.trans h
  exact hm y ⟨hy,h⟩ u hu hu'

structure Linked (P : Stationary S Ω) (Q : S → ℕ) where
  phase : S → Option ι
  high : ∃ i, ∀ n, ∃ s, 0 < P.mass s ∧ n ≤ Q s ∧ phase s = some i
  slot : ∀ s, 0 < Q s → ∀ i, phase s = some i → ∀ o,
    P.prob s o = K.p i o ∧ phase (P.next s o) = K.next i o ∧
      (Q (P.next s o):ℤ) = K.inc i o + Q s

theorem upper {P : Stationary S Ω} {Q : S → ℕ} (h : K.Linked P Q)
    (hx : 1 < x) (hf : K.FiniteAt x) (hl : K.loops) (hv : Pos v) (hh : v ≤ K.T x v) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, -((n:ℝ)⁻¹ * log (P.tail Q n)) ≤ log x + ε := by
  have hx' := one_pos.trans hx
  obtain ⟨j,_,hj⟩ := exists_max_image Finset.univ v univ_nonempty
  suffices Nonempty (PhaseTest P ι Q x) from this.some.upper hx
  refine ⟨⟨fun s => ext v (h.phase s),?_,v j,hv j,?_,?_,K.p,K.nn,K.total,K.ratio x v,
    K.ratio_nn hx' hv,K.variation hx hv hl,fun i =>
      ⟨_,(one_le_div (hv i)).mpr (hh i),K.ratio_sum hx' hf v i⟩,?_⟩⟩
  · intro s
    cases h.phase s with
    | none => exact le_rfl
    | some i => exact (hv i).le
  · intro s
    cases h.phase s with
    | none => exact (hv j).le
    | some i => exact hj i (mem_univ _)
  · obtain ⟨i,hi⟩ := h.high
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v j/v i) hx
    obtain ⟨s,hs,hq,hsi⟩ := hi n
    refine ⟨s,hs,?_⟩
    rw [hsi]
    exact (div_lt_iff₀' (hv i)).mp (hn.trans_le (pow_le_pow_right₀ hx.le hq))
  intro s hs hg
  cases hi : h.phase s with
  | none => simp [hi,ext] at hg
  | some i =>
    refine ⟨i,fun o => ?_⟩
    obtain ⟨he,ht,hd⟩ := h.slot s hs i hi o
    refine ⟨he,?_⟩
    have hu := congrArg (fun z : ℤ => x^z) hd
    simp only [zpow_add₀ hx'.ne',zpow_natCast] at hu
    rw [ht,hu,ratio]
    simp only [ext]
    have := hv i
    field_simp
    <;> ring

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box.Killed
end
