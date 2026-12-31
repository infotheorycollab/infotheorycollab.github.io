import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.FinitePhase

/-! Order arguments for positive finite operators. Primitivity is stated in
terms of a single iterate taking every strict ordered pair to a pair that is
strict on every coordinate. This is positivity of all entries of that power. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box
open Set Real Filter Topology Finset Function
variable {ι : Type*} [Fintype ι] [Nonempty ι]
abbrev Op (ι : Type*) := (ι → ℝ) → ι → ℝ

def Nontriv (u : ι → ℝ) := (∀ i, 0 ≤ u i) ∧ ∃ i, 0 < u i
def Pos (u : ι → ℝ) := ∀ i, 0 < u i
def Strict (u v : ι → ℝ) := ∀ i, u i < v i

structure Primitive (T : Op ι) : Prop where
  zero : T 0 = 0
  scale : ∀ a : ℝ, 0 < a → ∀ u, T (a • u) = a • T u
  mono : Monotone T
  power : ∃ n : ℕ, 0 < n ∧ ∀ u v : ι → ℝ, u ≤ v → (∃ j, u j < v j) →
    Strict (T^[n] u) (T^[n] v)

variable {T : Op ι} {u v : ι → ℝ}

lemma Pos.nt (h : Pos u) : Nontriv u :=
  ⟨fun i => (h i).le,⟨Classical.arbitrary _,h _⟩⟩

lemma scale_touch (hu : Nontriv u) (hv : Pos v) :
    ∃ a : ℝ, 0 < a ∧ u ≤ a • v ∧ ∃ i, u i = (a • v) i := by
  obtain ⟨j,hj⟩ := hu.2
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => u i / v i) univ_nonempty
  refine ⟨_,(div_pos hj (hv _)).trans_le (hi _ (mem_univ j)),fun k =>
    (div_le_iff₀ (hv _)).mp (hi _ (mem_univ k)),i,?_⟩
  exact (div_mul_cancel₀ _ (hv i).ne').symm

lemma Primitive.scale_iter (h : Primitive T) (n : ℕ) {a : ℝ} (ha : 0 < a) (v : ι → ℝ) :
    T^[n] (a • v) = a • T^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,h.scale a ha]

lemma Primitive.separate (h : Primitive T) (hu : Nontriv u) (hv : Pos v)
    (hl : u ≤ T u) (hr : T v ≤ v) (he : ∃ i, T v i < v i) : False := by
  obtain ⟨a,ha,hle,j,hj⟩ := scale_touch hu hv
  obtain ⟨n,_,hn⟩ := h.power
  have ht := hn _ _ hr he j
  rw [← iterate_succ_apply,iterate_succ_apply'] at ht
  have hp : ∀ k : ℕ, u ≤ a • T^[k] v := by
    intro k
    induction k with
    | zero => exact hle
    | succ k ih =>
      rw [iterate_succ_apply',← h.scale _ ha]
      exact hl.trans (h.mono ih)
  have hs : ∀ k : ℕ, T^[k] v ≤ v := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (h.mono ih).trans hr
  have hg : T^[n+1] v j < v j := by rw [iterate_succ_apply'];exact ht.trans_le (hs n j)
  exact (mul_lt_mul_of_pos_left hg ha).not_ge (hj.symm.trans_le (hp (n+1) j))

def Perron (T : Op ι) := ∃ v, Pos v ∧ T v = v

lemma Primitive.fixed_or_strict (h : Primitive T) (hu : Nontriv u) (hl : u ≤ T u) :
    (Pos u ∧ T u = u) ∨ ∃ v, Pos v ∧ Strict v (T v) := by
  obtain ⟨n,_,hn⟩ := h.power
  have hz := hn 0 u hu.1 hu.2
  rw [iterate_fixed h.zero] at hz
  by_cases he : T u = u
  · rw [iterate_fixed he] at hz
    exact Or.inl ⟨hz,he⟩
  have hs : ∃ j, u j < T u j := by
    by_contra! hm
    exact he (le_antisymm hm hl)
  have ht := hn _ _ hl hs
  rw [← iterate_succ_apply,iterate_succ_apply'] at ht
  exact Or.inr ⟨_,hz,ht⟩


def normed (u : ι → ℝ) := u ∈ Icc (0 : ι → ℝ) 1 ∧ ∑ i, u i = 1

lemma normed.nt (hn : normed u) : Nontriv u := by
  refine ⟨hn.1.1,?_⟩
  by_contra! hh
  have he := sum_nonpos (s:=Finset.univ) (fun i _ => hh i)
  linarith [hn.2]

lemma normalize (h : Primitive T) (hu : Nontriv u) (hl : u ≤ T u) :
    ∃ v, normed v ∧ v ≤ T v := by
  obtain ⟨j,hj⟩ := hu.2
  let a := ∑ i, u i
  have ha : 0 < a := hj.trans_le (single_le_sum (fun i _ => hu.1 i) (mem_univ _))
  refine ⟨a⁻¹ • u,⟨⟨fun i => mul_nonneg (inv_pos.mpr ha).le (hu.1 i),?_⟩,?_⟩,?_⟩
  · intro i
    exact (inv_mul_le_iff₀ ha).mpr (by
      simp only [Pi.one_apply,mul_one]
      exact single_le_sum (fun k _ => hu.1 k) (mem_univ _))
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ ha.ne'
  rw [h.scale _ (inv_pos.mpr ha)]
  exact fun i => mul_le_mul_of_nonneg_left (hl i) (inv_pos.mpr ha).le

variable (F : ℝ → Op ι) {b : ℝ}

def Joint (F : ℝ → Op ι) (b : ℝ) :=
  ContinuousOn (fun z : ℝ × (ι → ℝ) => F z.1 z.2) ((Icc 1 b) ×ˢ Set.univ)

theorem crossing (hb : 1 < b) (hp : ∀ x ∈ Icc 1 b, Primitive (F x))
    (hc : Joint F b)
    (hleft : F 1 1 ≤ 1) (hexit : ∃ i, F 1 1 i < 1)
    (hright : (1 : ι → ℝ) ≤ F b 1) :
    ∃ x ∈ Ioc 1 b, Perron (F x) ∧
      ∀ y ∈ Icc 1 b, ∀ u, Nontriv u → u ≤ F y u → x ≤ y := by
  let B := (Icc 1 b) ×ˢ (Icc (0 : ι → ℝ) 1)
  let A := {z ∈ B | z.2 ≤ F z.1 z.2}
  let S := A ∩ {z | ∑ i, z.2 i = 1}
  have hk : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have ha : IsClosed A := hk.isClosed.isClosed_le continuousOn_snd
    (hc.mono (fun z hz => ⟨hz.1,Set.mem_univ _⟩))
  have hs : IsCompact S :=
    (hk.of_isClosed_subset ha (fun _ hz => hz.1)).inter_right
      (isClosed_eq (by fun_prop) continuous_const)
  have hu : Pos (1 : ι → ℝ) := fun _ => one_pos
  obtain ⟨v,hv,hv'⟩ := normalize (hp b (right_mem_Icc.mpr hb.le)) hu.nt hright
  have hne : S.Nonempty := ⟨(b,v),⟨⟨right_mem_Icc.mpr hb.le,hv.1⟩,hv'⟩,hv.2⟩
  obtain ⟨⟨x,u⟩,⟨⟨⟨hx,hi⟩,hl⟩,hsum⟩,hm⟩ := hs.exists_isMinOn hne continuous_fst.continuousOn
  have hn : normed u := ⟨hi,hsum⟩
  have hm' (y : ℝ) (hy : y ∈ Icc 1 b) (w : ι → ℝ) (hw : Nontriv w) (hw' : w ≤ F y w) :
      x ≤ y := by
    obtain ⟨z,hz,hz'⟩ := normalize (hp y hy) hw hw'
    exact hm (show (y,z) ∈ S from ⟨⟨⟨hy,hz.1⟩,hz'⟩,hz.2⟩)
  have hg : 1 < x := by
    refine lt_of_le_of_ne hx.1 ?_
    rintro rfl
    exact (hp 1 hx).separate hn.nt hu hl hleft hexit
  refine ⟨x,⟨hg,hx.2⟩,?_,hm'⟩
  rcases (hp x hx).fixed_or_strict hn.nt hl with h|⟨w,hw,hw'⟩
  · exact ⟨_,h⟩
  have ht : Tendsto (fun y : ℝ => (y,w)) (𝓝[<] x) (𝓝 (x,w)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk_nhds continuousAt_const)
  have hi' : ∀ᶠ y : ℝ in 𝓝[<] x, y ∈ Ioo 1 x := Ioo_mem_nhdsLT hg
  have hf := (hc (x,w) ⟨hx,Set.mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hi'.mono fun y hy =>
      ⟨⟨hy.1.le,hy.2.le.trans hx.2⟩,Set.mem_univ _⟩⟩)
  have hstrict : ∀ᶠ y : ℝ in 𝓝[<] x, ∀ i, w i < F y w i :=
    eventually_all.mpr fun i => (tendsto_pi_nhds.mp hf i).eventually (lt_mem_nhds (hw' i))
  obtain ⟨y,hy,he⟩ := (hi'.and hstrict).exists
  exact False.elim (hy.2.not_ge (hm' y ⟨hy.1.le,hy.2.le.trans hx.2⟩ w hw.nt (fun i => (he i).le)))

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Box
end
