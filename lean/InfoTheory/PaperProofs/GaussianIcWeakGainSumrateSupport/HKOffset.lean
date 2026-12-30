import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.Limits

/-!
# Theorem 8: the high-power offset of the Gaussian Han--Kobayashi sum rate
-/

noncomputable section
namespace InfoTheory.PaperProofs.GaussianIcWeakGainSumrate

open Real Set Filter Topology
open InfoTheory.Problems.GaussianInterferenceChannel
open InfoTheory.Known.Certificates.GaussianInterferenceChannel (cap cap_mono cap_nonneg cap_zero
  avg_cap_le)
open scoped BigOperators

/-- The two full-output rows of a phase at inverse noise levels `(x, y)`, relative to `½ log₂ P`. -/
def rowVec (g j L₁ L₂ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 * log2 L₁ + 1 / 2 * log2 (B0 g p.1 p.2), 1 / 2 * log2 L₂ + 1 / 2 * log2 (A0 j p.1 p.2))

/-- The half-open parameter square. -/
def hbox : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1

/-- Row pairs of finite phase laws. -/
def lawSet (g j L₁ L₂ : ℝ) : Set (ℝ × ℝ) := convexHull ℝ (rowVec g j L₁ L₂ '' hbox)

/-- Best guaranteed row over finite phase laws. -/
def lawVal (g j L₁ L₂ : ℝ) : ℝ := sSup ((fun q : ℝ × ℝ => min q.1 q.2) '' lawSet g j L₁ L₂)

variable {g j L₁ L₂ : ℝ}

lemma B0_le (hg : 0 < g) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    B0 g x y ≤ 1 + 1 / g := by
  unfold B0
  have : x * (1 - y) / g ≤ 1 / g := by
    apply div_le_div_of_nonneg_right _ hg.le; nlinarith
  linarith

lemma law_fst_le (hg : 0 < g) {q : ℝ × ℝ} (hq : q ∈ lawSet g j L₁ L₂) :
    q.1 ≤ 1 / 2 * log2 L₁ + 1 / 2 * log2 (1 + 1 / g) := by
  have c : Convex ℝ {q : ℝ × ℝ | q.1 ≤ 1 / 2 * log2 L₁ + 1 / 2 * log2 (1 + 1 / g)} :=
    convex_halfSpace_le (f := fun q : ℝ × ℝ => q.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  refine convexHull_min ?_ c hq
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  have := log2_le (B0_pos hg hx.1.le hy.1 hy.2) (B0_le hg hx.1.le hx.2 hy.1.le hy.2)
  simp only [mem_setOf_eq, rowVec]
  linarith

lemma law_bdd (hg : 0 < g) : BddAbove ((fun q : ℝ × ℝ => min q.1 q.2) '' lawSet g j L₁ L₂) :=
  ⟨_, by rintro _ ⟨q, hq, rfl⟩; exact (min_le_left _ _).trans (law_fst_le hg hq)⟩

lemma law_nonempty : (lawSet g j L₁ L₂).Nonempty :=
  ⟨_, subset_convexHull ℝ _ ⟨(1, 1), ⟨by simp, by simp⟩, rfl⟩⟩

/-- Every achievable sum rate is dominated by a finite phase law. -/
lemma region_le_law {a b τ₁ τ₂ P R₁ R₂ : ℝ} (ha : 0 < a ^ 2) (hb : 0 < b ^ 2) (h₁ : 0 < τ₁)
    (h₂ : 0 < τ₂) (hP : 0 < P) (h : InGaussianHKRegion a b (P * τ₁) (P * τ₂) R₁ R₂) :
    ∃ q ∈ lawSet (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁),
      R₁ + R₂ ≤ Lp P + min q.1 q.2 + 1 / 2 * log2 (1 + 1 / (P * min (τ₁ + a ^ 2 * τ₂)
        (τ₂ + b ^ 2 * τ₁))) := by
  obtain ⟨m, w, p₁, p₂, x, y, hw, hw1, hh, hP₁, hP₂, s1, s2⟩ := region_two_rows ha hb h
  set g := a ^ 2
  set j := b ^ 2
  set L₁ := τ₁ + g * τ₂ with hL₁
  set L₂ := τ₂ + j * τ₁ with hL₂
  have L1 : 0 < L₁ := by positivity
  have L2 : 0 < L₂ := by positivity
  have bx (i) : (x i, y i) ∈ hbox := by
    obtain ⟨n1, n2, x0, x1, y0, y1⟩ := hh i
    exact ⟨⟨lt_of_lt_of_le (by positivity) x0, x1⟩, ⟨lt_of_lt_of_le (by positivity) y0, y1⟩⟩
  refine ⟨∑ i, w i • rowVec g j L₁ L₂ (x i, y i), (convex_convexHull ℝ _).sum_mem
    (fun i _ => hw i) hw1 fun i _ => subset_convexHull ℝ _ ⟨_, bx i, rfl⟩, ?_⟩
  have lin (u v : Fin m → ℝ) (c α β : ℝ) (hc : 0 ≤ c) (hu : ∑ i, w i * u i ≤ P * α)
      (hv : ∑ i, w i * v i ≤ P * β) : ∑ i, w i * (u i + c * v i) ≤ (α + c * β) * P := by
    have : ∑ i, w i * (u i + c * v i) = ∑ i, w i * u i + c * ∑ i, w i * v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; nlinarith [mul_le_mul_of_nonneg_left hv hc]
  have J1 := avg_cap_le (N := fun _ => 1) hw hw1 (x := fun i => p₁ i + g * p₂ i)
    (fun i => add_nonneg (hh i).1 (mul_nonneg ha.le (hh i).2.1)) (fun _ => le_rfl)
    (lin _ _ _ _ _ ha.le hP₁ hP₂)
  have J2 := avg_cap_le (N := fun _ => 1) hw hw1 (x := fun i => p₂ i + j * p₁ i)
    (fun i => add_nonneg (hh i).2.1 (mul_nonneg hb.le (hh i).1)) (fun _ => le_rfl)
    (lin _ _ _ _ _ hb.le hP₂ hP₁)
  simp only [div_one] at J1 J2
  rw [← hL₁, cap_sub_Lp L1 hP] at J1
  rw [← hL₂, cap_sub_Lp L2 hP] at J2
  have mL : 0 < min L₁ L₂ := lt_min L1 L2
  have er {L : ℝ} (hL : min L₁ L₂ ≤ L) :
      log2 (1 + 1 / (P * L)) ≤ log2 (1 + 1 / (P * min L₁ L₂)) := by
    have : 0 < L := mL.trans_le hL
    refine log2_le (by positivity) ?_
    have := one_div_le_one_div_of_le (by positivity : 0 < P * min L₁ L₂)
      (mul_le_mul_of_nonneg_left hL hP.le)
    linarith
  have e1 := er (min_le_left L₁ L₂)
  have e2 := er (min_le_right L₁ L₂)
  have c1 : (∑ i, w i • rowVec g j L₁ L₂ (x i, y i)).1 =
      1 / 2 * log2 L₁ + ∑ i, w i * (1 / 2 * log2 (B0 g (x i) (y i))) := by
    rw [Prod.fst_sum]
    simp only [rowVec, Prod.smul_mk, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]
  have c2 : (∑ i, w i • rowVec g j L₁ L₂ (x i, y i)).2 =
      1 / 2 * log2 L₂ + ∑ i, w i * (1 / 2 * log2 (A0 j (x i) (y i))) := by
    rw [Prod.snd_sum]
    simp only [rowVec, Prod.smul_mk, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]
  rw [c1, c2]
  simp only [mul_add, Finset.sum_add_distrib] at s1 s2 J1 J2
  rcases min_choice (1 / 2 * log2 L₁ + ∑ i, w i * (1 / 2 * log2 (B0 g (x i) (y i))))
    (1 / 2 * log2 L₂ + ∑ i, w i * (1 / 2 * log2 (A0 j (x i) (y i)))) with e | e <;> rw [e] <;>
    linarith

/-- Every finite phase law is attained asymptotically at full power and equal rates. -/
lemma law_le_sumHK {a b τ₁ τ₂ : ℝ} (ha : 0 < a ^ 2) (hb : 0 < b ^ 2) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂)
    {q : ℝ × ℝ} (hq : q ∈ lawSet (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁)) :
    ∃ f : ℝ → ℝ, Tendsto (fun P => f P - Lp P) atTop (𝓝 (min q.1 q.2)) ∧
      ∀ᶠ P in atTop, f P ≤ sumHK a b (P * τ₁) (P * τ₂) := by
  obtain ⟨ι, hι, w', z', hw', hw1', hz', rfl⟩ := mem_convexHull_iff_exists_fintype.mp hq
  let e := (Fintype.equivFin ι).symm
  set m := Fintype.card ι
  let w : Fin m → ℝ := fun i => w' (e i)
  have hw : ∀ i, 0 ≤ w i := fun i => hw' _
  have hw1 : ∑ i, w i = 1 := (Equiv.sum_comp e w').trans hw1'
  have hz : ∀ i : Fin m, ∃ p ∈ hbox, rowVec (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁) p =
      z' (e i) := fun i => hz' _
  choose p hp hpz using hz
  have E : ∑ i, w' i • z' i = ∑ i, w i • z' (e i) :=
    (Equiv.sum_comp e fun i => w' i • z' i).symm
  rw [E]
  set g := a ^ 2 with hg
  set j := b ^ 2 with hj
  set L₁ := τ₁ + g * τ₂ with hL₁
  set L₂ := τ₂ + j * τ₁ with hL₂
  have L1 : 0 < L₁ := by positivity
  have L2 : 0 < L₂ := by positivity
  let u : Fin m → ℝ := fun i => (1 / (p i).1 - 1) / j
  let v : Fin m → ℝ := fun i => (1 / (p i).2 - 1) / g
  have u0 (i) : 0 ≤ u i := div_nonneg (sub_nonneg.2 (by
    rw [le_div_iff₀ (hp i).1.1, one_mul]; exact (hp i).1.2)) hb.le
  have v0 (i) : 0 ≤ v i := div_nonneg (sub_nonneg.2 (by
    rw [le_div_iff₀ (hp i).2.1, one_mul]; exact (hp i).2.2)) ha.le
  have xu (i) : 1 / (1 + j * u i) = (p i).1 := by
    have := (hp i).1.1.ne'
    simp only [u]; field_simp; ring
  have yv (i) : 1 / (1 + g * v i) = (p i).2 := by
    have := (hp i).2.1.ne'
    simp only [v]; field_simp; ring
  have Nu (i) : 0 < 1 + j * u i := by have := u0 i; positivity
  have Nv (i) : 0 < 1 + g * v i := by have := v0 i; positivity
  -- averaged rows as functions of the power
  let A₁ : ℝ → ℝ := fun P => ∑ i, w i * cap ((P * τ₁ - u i + u i) / (1 + g * v i))
  let A₂ : ℝ → ℝ := fun P => ∑ i, w i * cap ((P * τ₂ - v i + v i) / (1 + j * u i))
  let S₁ : ℝ → ℝ := fun P => ∑ i, w i * (cap ((P * τ₁ - u i + u i + g * (P * τ₂ - v i)) /
    (1 + g * v i)) + cap (v i / (1 + j * u i)))
  let S₂ : ℝ → ℝ := fun P => ∑ i, w i * (cap (u i / (1 + g * v i)) +
    cap ((P * τ₂ - v i + v i + j * (P * τ₁ - u i)) / (1 + j * u i)))
  let S₃ : ℝ → ℝ := fun P => ∑ i, w i * (cap ((u i + g * (P * τ₂ - v i)) / (1 + g * v i)) +
    cap ((v i + j * (P * τ₁ - u i)) / (1 + j * u i)))
  let T₁ : ℝ → ℝ := fun P => ∑ i, w i * (cap ((P * τ₁ - u i + u i + g * (P * τ₂ - v i)) /
    (1 + g * v i)) + cap (u i / (1 + g * v i)) +
    cap ((v i + j * (P * τ₁ - u i)) / (1 + j * u i)))
  let T₂ : ℝ → ℝ := fun P => ∑ i, w i * (cap ((P * τ₂ - v i + v i + j * (P * τ₁ - u i)) /
    (1 + j * u i)) + cap (v i / (1 + j * u i)) +
    cap ((u i + g * (P * τ₂ - v i)) / (1 + g * v i)))
  -- single-term limits
  have t5 (i) := cap_grow (α := g * τ₂) (N := 1 + g * v i) (u i - g * v i) (by positivity) (Nv i)
  have t6 (i) := cap_grow (α := j * τ₁) (N := 1 + j * u i) (v i - j * u i) (by positivity) (Nu i)
  have r3 (i P) : L₁ * P + -(g * v i) = P * τ₁ - u i + u i + g * (P * τ₂ - v i) := by
    rw [hL₁]; ring
  have r4 (i P) : L₂ * P + -(j * u i) = P * τ₂ - v i + v i + j * (P * τ₁ - u i) := by
    rw [hL₂]; ring
  have r5 (i P) : g * τ₂ * P + (u i - g * v i) = u i + g * (P * τ₂ - v i) := by ring
  have r6 (i P) : j * τ₁ * P + (v i - j * u i) = v i + j * (P * τ₁ - u i) := by ring
  have r1 (i P) : τ₁ * P + 0 = P * τ₁ - u i + u i := by ring
  have r2 (i P) : τ₂ * P + 0 = P * τ₂ - v i + v i := by ring
  have t1 (i) : Tendsto (fun P => cap ((P * τ₁ - u i + u i) / (1 + g * v i)) - Lp P) atTop
      (𝓝 (1 / 2 * log2 (τ₁ / (1 + g * v i)))) := by
    have h := cap_grow (α := τ₁) (N := 1 + g * v i) 0 h₁ (Nv i)
    simp only [r1 i] at h
    exact h
  have t2 (i) : Tendsto (fun P => cap ((P * τ₂ - v i + v i) / (1 + j * u i)) - Lp P) atTop
      (𝓝 (1 / 2 * log2 (τ₂ / (1 + j * u i)))) := by
    have h := cap_grow (α := τ₂) (N := 1 + j * u i) 0 h₂ (Nu i)
    simp only [r2 i] at h
    exact h
  have t3 (i) : Tendsto (fun P => cap ((P * τ₁ - u i + u i + g * (P * τ₂ - v i)) / (1 + g * v i)) -
      Lp P) atTop (𝓝 (1 / 2 * log2 (L₁ / (1 + g * v i)))) := by
    have h := cap_grow (α := L₁) (N := 1 + g * v i) (-(g * v i)) L1 (Nv i)
    simp only [r3 i] at h
    exact h
  have t4 (i) : Tendsto (fun P => cap ((P * τ₂ - v i + v i + j * (P * τ₁ - u i)) / (1 + j * u i)) -
      Lp P) atTop (𝓝 (1 / 2 * log2 (L₂ / (1 + j * u i)))) := by
    have h := cap_grow (α := L₂) (N := 1 + j * u i) (-(j * u i)) L2 (Nu i)
    simp only [r4 i] at h
    exact h
  simp only [r5] at t5
  simp only [r6] at t6
  have lA₁ := avg_grow (c := 1) hw1 fun i => (t1 i).congr fun P => by rw [one_mul]
  have lA₂ := avg_grow (c := 1) hw1 fun i => (t2 i).congr fun P => by rw [one_mul]
  have lS₃ := avg_grow (c := 2) hw1 fun i => ((t5 i).add (t6 i)).congr (f₂ := fun P =>
    cap ((u i + g * (P * τ₂ - v i)) / (1 + g * v i)) +
    cap ((v i + j * (P * τ₁ - u i)) / (1 + j * u i)) - 2 * Lp P) fun P => by ring
  have lT₁ := avg_grow (c := 2) hw1 fun i => (((t3 i).add (t6 i)).add_const
    (cap (u i / (1 + g * v i)))).congr (f₂ := fun P =>
    cap ((P * τ₁ - u i + u i + g * (P * τ₂ - v i)) /
    (1 + g * v i)) + cap (u i / (1 + g * v i)) +
    cap ((v i + j * (P * τ₁ - u i)) / (1 + j * u i)) - 2 * Lp P) fun P => by ring
  have lT₂ := avg_grow (c := 2) hw1 fun i => (((t4 i).add (t5 i)).add_const
    (cap (v i / (1 + j * u i)))).congr (f₂ := fun P =>
    cap ((P * τ₂ - v i + v i + j * (P * τ₁ - u i)) /
    (1 + j * u i)) + cap (v i / (1 + j * u i)) +
    cap ((u i + g * (P * τ₂ - v i)) / (1 + g * v i)) - 2 * Lp P) fun P => by ring
  -- the two binding rows
  have big : ∀ᶠ P in atTop, 0 < P ∧ ∀ i, u i ≤ P * τ₁ ∧ v i ≤ P * τ₂ := by
    refine (eventually_gt_atTop 0).and (eventually_all.mpr fun i => ?_)
    filter_upwards [eventually_ge_atTop (u i / τ₁), eventually_ge_atTop (v i / τ₂)] with P k1 k2
    exact ⟨(div_le_iff₀ h₁).mp k1, (div_le_iff₀ h₂).mp k2⟩
  have c1 : (∑ i, w i • z' (e i)).1 =
      1 / 2 * log2 L₁ + ∑ i, w i * (1 / 2 * log2 (B0 g (p i).1 (p i).2)) := by
    rw [Prod.fst_sum]
    simp only [← hpz, rowVec, Prod.smul_mk, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]
  have c2 : (∑ i, w i • z' (e i)).2 =
      1 / 2 * log2 L₂ + ∑ i, w i * (1 / 2 * log2 (A0 j (p i).1 (p i).2)) := by
    rw [Prod.snd_sum]
    simp only [← hpz, rowVec, Prod.smul_mk, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]
  have g1 := cap_grow (α := L₁) (N := 1) 0 L1 one_pos
  have g2 := cap_grow (α := L₂) (N := 1) 0 L2 one_pos
  simp only [add_zero, div_one] at g1 g2
  have lS₁ : Tendsto (fun P => S₁ P - Lp P) atTop (𝓝 (∑ i, w i • z' (e i)).1) := by
    rw [c1]
    refine (g1.add_const _).congr' ?_
    filter_upwards [big] with P hP
    have : S₁ P = ∑ i, w i * (cap (L₁ * P) + 1 / 2 * log2 (B0 g (p i).1 (p i).2)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [phase_S1 ha hb (sub_nonneg.2 (hP.2 i).1) (u0 i) (sub_nonneg.2 (hP.2 i).2) (v0 i),
          xu, yv, show P * τ₁ - u i + u i + g * (P * τ₂ - v i + v i) = L₁ * P by rw [hL₁]; ring]
    rw [this]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]; ring
  have lS₂ : Tendsto (fun P => S₂ P - Lp P) atTop (𝓝 (∑ i, w i • z' (e i)).2) := by
    rw [c2]
    refine (g2.add_const _).congr' ?_
    filter_upwards [big] with P hP
    have : S₂ P = ∑ i, w i * (cap (L₂ * P) + 1 / 2 * log2 (A0 j (p i).1 (p i).2)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [phase_S2 ha hb (sub_nonneg.2 (hP.2 i).1) (u0 i) (sub_nonneg.2 (hP.2 i).2) (v0 i),
          xu, yv, show P * τ₂ - v i + v i + j * (P * τ₁ - u i + u i) = L₂ * P by rw [hL₂]; ring]
    rw [this]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hw1, one_mul]; ring
  let R : ℝ → ℝ := fun P => min (S₁ P) (S₂ P)
  have lR : Tendsto (fun P => R P - Lp P) atTop
      (𝓝 (min (∑ i, w i • z' (e i)).1 (∑ i, w i • z' (e i)).2)) :=
    (lS₁.min lS₂).congr fun P => min_sub_sub_right _ _ _
  have sc (c : ℝ) : Tendsto (fun P => c * R P - c * Lp P) atTop
      (𝓝 (c * min (∑ i, w i • z' (e i)).1 (∑ i, w i • z' (e i)).2)) :=
    (lR.const_mul c).congr fun P => by ring
  refine ⟨R, lR, ?_⟩
  have one : Tendsto (fun P => R P - 1 * Lp P) atTop
      (𝓝 (min (∑ i, w i • z' (e i)).1 (∑ i, w i • z' (e i)).2)) := lR.congr fun P => by ring
  have zer : Tendsto (fun P : ℝ => (0 : ℝ) - 0 * Lp P) atTop (𝓝 0) := by simp
  filter_upwards [big, eventually_slack lA₁ (sc (1 / 2)) (by norm_num),
    eventually_slack lA₂ (sc (1 / 2)) (by norm_num), eventually_slack lS₃ one (by norm_num),
    eventually_slack lT₁ (sc (3 / 2)) (by norm_num), eventually_slack lT₂ (sc (3 / 2)) (by norm_num),
    eventually_slack one zer (by norm_num)] with P hP k1 k2 k3 k4 k5 k6
  have mem : InGaussianHKRegion a b (P * τ₁) (P * τ₂) (1 / 2 * R P) (1 / 2 * R P) := by
    refine ⟨by linarith, by linarith, m, w, fun i => P * τ₁ - u i, u, fun i => P * τ₂ - v i, v,
      hw, hw1, fun i => ⟨sub_nonneg.2 (hP.2 i).1, u0 i, sub_nonneg.2 (hP.2 i).2, v0 i⟩, ?_, ?_,
      k1, k2, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [sub_add_cancel, ← Finset.sum_mul, hw1, one_mul, le_refl]
    · simp only [sub_add_cancel, ← Finset.sum_mul, hw1, one_mul, le_refl]
    · exact (show 1 / 2 * R P + 1 / 2 * R P = R P by ring).trans_le (min_le_left _ _)
    · exact (show 1 / 2 * R P + 1 / 2 * R P = R P by ring).trans_le (min_le_right _ _)
    · exact (show 1 / 2 * R P + 1 / 2 * R P = R P by ring).trans_le k3
    · exact (show 2 * (1 / 2 * R P) + 1 / 2 * R P = 3 / 2 * R P by ring).trans_le k4
    · exact (show 1 / 2 * R P + 2 * (1 / 2 * R P) = 3 / 2 * R P by ring).trans_le k5
  have := le_sumHK mem
  linarith

/-- The offset exists and equals the value over finite phase laws. -/
theorem hk_offset_law {a b τ₁ τ₂ : ℝ} (ha : 0 < a ^ 2) (hb : 0 < b ^ 2) (h₁ : 0 < τ₁)
    (h₂ : 0 < τ₂) :
    Tendsto (fun P => sumHK a b (P * τ₁) (P * τ₂) - Lp P) atTop
      (𝓝 (lawVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) := by
  have bd := law_bdd (j := b ^ 2) (L₁ := τ₁ + a ^ 2 * τ₂) (L₂ := τ₂ + b ^ 2 * τ₁) ha
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨_, ⟨q, hq, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (law_nonempty.image _) hc
    obtain ⟨f, hf, hle⟩ := law_le_sumHK ha hb h₁ h₂ hq
    filter_upwards [hf.eventually (lt_mem_nhds hlt), hle] with P k1 k2
    linarith
  · have mL : 0 < min (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁) := lt_min (by positivity) (by positivity)
    have er : Tendsto (fun P : ℝ => lawVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁) +
        1 / 2 * log2 (1 + 1 / (P * min (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁)))) atTop
        (𝓝 (lawVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) := by
      have k : Tendsto (fun P : ℝ => 1 + 1 / (P * min (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))) atTop
          (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds (x := (1 : ℝ)).div_atTop (tendsto_id.atTop_mul_const mL))
        simpa using this
      have := ((log2_cont one_pos).tendsto.comp k).const_mul (1 / 2)
      have z : log2 1 = 0 := by simp [log2]
      rw [z, mul_zero] at this
      simpa using this.const_add (lawVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁))
    filter_upwards [er.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with P k1 hP
    refine lt_of_le_of_lt ?_ k1
    rw [sub_le_iff_le_add]
    refine sumHK_le (by positivity) (by positivity) fun R₁ R₂ h => ?_
    obtain ⟨q, hq, hle⟩ := region_le_law ha hb h₁ h₂ hP h
    have := le_csSup bd ⟨q, hq, rfl⟩
    simp only at this
    unfold lawVal
    linarith

/-! ### Minimax -/

/-- Separation: one weight certifies the value. -/
lemma law_dual (hg : 0 < g) : ∃ l ∈ Icc (0 : ℝ) 1, ∀ q ∈ lawSet g j L₁ L₂,
    l * q.1 + (1 - l) * q.2 ≤ lawVal g j L₁ L₂ := by
  set V := lawVal g j L₁ L₂ with hV
  have oc : Convex ℝ (Ioi V ×ˢ Ioi V : Set (ℝ × ℝ)) := (convex_Ioi V).prod (convex_Ioi V)
  have oo : IsOpen (Ioi V ×ˢ Ioi V : Set (ℝ × ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have dj : Disjoint (Ioi V ×ˢ Ioi V : Set (ℝ × ℝ)) (lawSet g j L₁ L₂) := by
    rw [Set.disjoint_left]
    rintro q ⟨h1, h2⟩ hq
    have := le_csSup (law_bdd (j := j) (L₁ := L₁) (L₂ := L₂) hg) ⟨q, hq, rfl⟩
    exact absurd (lt_min h1 h2) (not_lt.mpr this)
  obtain ⟨f, u, f1, f2⟩ := geometric_hahn_banach_open oc oo (convex_convexHull ℝ _) dj
  have ff (q : ℝ × ℝ) : f q = q.1 * f (1, 0) + q.2 * f (0, 1) := by
    conv_lhs => rw [show q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp]
    rw [map_add, map_smul, map_smul]; rfl
  set α := f (1, 0)
  set β := f (0, 1)
  have H (s t : ℝ) (hs : V < s) (ht : V < t) : s * α + t * β < u := by
    have := f1 (s, t) ⟨hs, ht⟩
    rwa [ff] at this
  have α0 : α ≤ 0 := by
    by_contra h
    rw [not_le] at h
    have := H (max (V + 1) ((u - (V + 1) * β) / α)) (V + 1)
      (lt_of_lt_of_le (by linarith) (le_max_left _ _)) (by linarith)
    have k := mul_le_mul_of_nonneg_right (le_max_right (V + 1) ((u - (V + 1) * β) / α)) h.le
    rw [div_mul_cancel₀ _ h.ne'] at k
    linarith
  have β0 : β ≤ 0 := by
    by_contra h
    rw [not_le] at h
    have := H (V + 1) (max (V + 1) ((u - (V + 1) * α) / β)) (by linarith)
      (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have k := mul_le_mul_of_nonneg_right (le_max_right (V + 1) ((u - (V + 1) * α) / β)) h.le
    rw [div_mul_cancel₀ _ h.ne'] at k
    linarith
  have lim : V * α + V * β ≤ u := by
    by_contra h
    rw [not_le] at h
    set δ := V * α + V * β - u
    have δ0 : 0 < δ := by simp only [δ]; linarith
    have den : 0 < 1 - α - β := by linarith
    have := H (V + δ / (1 - α - β)) (V + δ / (1 - α - β)) (by linarith [div_pos δ0 den])
      (by linarith [div_pos δ0 den])
    have e : δ / (1 - α - β) * (1 - α - β) = δ := div_mul_cancel₀ _ den.ne'
    have : δ < δ / (1 - α - β) * (-α - β) := by
      have : δ = V * α + V * β - u := rfl
      linarith
    nlinarith [div_pos δ0 den]
  have ne : 0 < -α - β := by
    rcases (show 0 ≤ -α - β by linarith).eq_or_lt with h | h
    · exfalso
      have a0 : α = 0 := by linarith
      have b0 : β = 0 := by linarith
      obtain ⟨q, hq⟩ := law_nonempty (g := g) (j := j) (L₁ := L₁) (L₂ := L₂)
      have k1 := f2 q hq
      have k2 := H (V + 1) (V + 1) (by linarith) (by linarith)
      rw [ff, a0, b0] at k1
      rw [a0, b0] at k2
      linarith
    · exact h
  refine ⟨-α / (-α - β), ⟨by apply div_nonneg <;> linarith, by rw [div_le_one ne]; linarith⟩,
    fun q hq => ?_⟩
  have k := f2 q hq
  rw [ff] at k
  have : -α / (-α - β) * q.1 + (1 - -α / (-α - β)) * q.2 = (-α * q.1 - β * q.2) / (-α - β) := by
    field_simp; ring
  rw [this, div_le_iff₀ ne]
  linarith

/-- The inner objective of Theorem 8; `rpow` has `0 ^ 0 = 1`. -/
def dualObj (g j l : ℝ) (p : ℝ × ℝ) : ℝ := B0 g p.1 p.2 ^ l * A0 j p.1 p.2 ^ (1 - l)

/-- The function of `λ` minimised in Theorem 8. -/
def dualVal (g j L₁ L₂ l : ℝ) : ℝ :=
  1 / 2 * log2 (L₁ ^ l * L₂ ^ (1 - l)) +
    1 / 2 * log2 (sSup (dualObj g j l '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))

lemma dualObj_cont (g j : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : Continuous (dualObj g j l) := by
  have c1 : Continuous fun p : ℝ × ℝ => B0 g p.1 p.2 := by unfold B0; fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => A0 j p.1 p.2 := by unfold A0; fun_prop
  exact ((Real.continuous_rpow_const hl.1).comp c1).mul
    ((Real.continuous_rpow_const (by linarith [hl.2])).comp c2)

lemma dual_max (g j : ℝ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsGreatest (dualObj g j l '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (dualObj g j l p) := by
  obtain ⟨p, hp, hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (⟨(1, 1), by simp, by simp⟩ : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty)
    (dualObj_cont g j hl).continuousOn
  exact ⟨p, hp, ⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hm hq⟩

lemma log2_rpow_mul {x y l : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x ^ l * y ^ (1 - l)) = l * log2 x + (1 - l) * log2 y := by
  rw [log2_mul' (rpow_pos_of_pos hx _) (rpow_pos_of_pos hy _)]
  simp only [log2]
  rw [log_rpow hx, log_rpow hy]; ring

lemma row_dual (hg : 0 < g) (hj : 0 < j) (h₁ : 0 < L₁) (h₂ : 0 < L₂) {p : ℝ × ℝ} (hp : p ∈ hbox)
    (l : ℝ) : l * (rowVec g j L₁ L₂ p).1 + (1 - l) * (rowVec g j L₁ L₂ p).2 =
      1 / 2 * log2 (L₁ ^ l * L₂ ^ (1 - l)) + 1 / 2 * log2 (dualObj g j l p) := by
  unfold dualObj
  rw [log2_rpow_mul h₁ h₂, log2_rpow_mul (B0_pos hg hp.1.1.le hp.2.1 hp.2.2)
    (show 0 < A0 j p.1 p.2 from B0_pos hj hp.2.1.le hp.1.1 hp.1.2)]
  simp only [rowVec]; ring

lemma dualObj_pos (hg : 0 < g) (hj : 0 < j) {p : ℝ × ℝ} (hp : p ∈ hbox) (l : ℝ) :
    0 < dualObj g j l p :=
  mul_pos (rpow_pos_of_pos (B0_pos hg hp.1.1.le hp.2.1 hp.2.2) _)
    (rpow_pos_of_pos (B0_pos hj hp.2.1.le hp.1.1 hp.1.2 : 0 < A0 j p.1 p.2) _)

theorem law_minimax (hg : 0 < g) (hj : 0 < j) (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    IsLeast (dualVal g j L₁ L₂ '' Icc 0 1) (lawVal g j L₁ L₂) := by
  have sub : hbox ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  -- weak duality
  have weak : ∀ l ∈ Icc (0 : ℝ) 1, lawVal g j L₁ L₂ ≤ dualVal g j L₁ L₂ l := by
    intro l hl
    refine csSup_le (law_nonempty.image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    have half : l * q.1 + (1 - l) * q.2 ≤ dualVal g j L₁ L₂ l := by
      have c : Convex ℝ {q : ℝ × ℝ | l * q.1 + (1 - l) * q.2 ≤ dualVal g j L₁ L₂ l} :=
        convex_halfSpace_le (f := fun q : ℝ × ℝ => l * q.1 + (1 - l) * q.2)
          ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩ _
      refine convexHull_min ?_ c hq
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨r, hr, hm⟩ := dual_max g j hl
      rw [mem_setOf_eq, row_dual hg hj h₁ h₂ hp, dualVal, hm.csSup_eq]
      have := log2_le (dualObj_pos hg hj hp l) (hm.2 ⟨p, sub hp, rfl⟩)
      linarith
    have m1 := mul_le_mul_of_nonneg_left (min_le_left q.1 q.2) hl.1
    have m2 := mul_le_mul_of_nonneg_left (min_le_right q.1 q.2) (sub_nonneg.2 hl.2)
    simp only
    linarith
  refine ⟨?_, by rintro _ ⟨l, hl, rfl⟩; exact weak l hl⟩
  obtain ⟨l, hl, h⟩ := law_dual (j := j) (L₁ := L₁) (L₂ := L₂) hg
  refine ⟨l, hl, le_antisymm ?_ (weak l hl)⟩
  set V := lawVal g j L₁ L₂
  set c := 1 / 2 * log2 (L₁ ^ l * L₂ ^ (1 - l)) with hc
  -- bound on the half-open box, then on its closure
  have bd : ∀ p ∈ hbox, dualObj g j l p ≤ exp (2 * (V - c) * log 2) := by
    intro p hp
    have k := h _ (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)
    rw [row_dual hg hj h₁ h₂ hp, ← hc] at k
    rw [← log_le_iff_le_exp (dualObj_pos hg hj hp l)]
    have : log (dualObj g j l p) = log2 (dualObj g j l p) * log 2 := by
      simp only [log2]; rw [div_mul_cancel₀ _ l2.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) l2.le
  have cl : closure hbox = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [hbox, closure_prod_eq, closure_Ioc zero_ne_one]
  have bd' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      dualObj g j l p ≤ exp (2 * (V - c) * log 2) := by
    intro p hp
    rw [← cl] at hp
    exact closure_minimal (t := {p | dualObj g j l p ≤ exp (2 * (V - c) * log 2)}) bd
      (isClosed_le (dualObj_cont g j hl) continuous_const) hp
  obtain ⟨r, hr, hm⟩ := dual_max g j hl
  have pos : 0 < dualObj g j l r := lt_of_lt_of_le
    (dualObj_pos hg hj (p := (1, 1)) ⟨by simp, by simp⟩ l) (hm.2 ⟨(1, 1), by simp, rfl⟩)
  rw [dualVal, hm.csSup_eq, ← hc]
  have := log2_le pos (bd' r hr)
  have e : log2 (exp (2 * (V - c) * log 2)) = 2 * (V - c) := by
    simp only [log2]; rw [log_exp, mul_div_cancel_right₀ _ l2.ne']
  rw [e] at this
  linarith

/-- **Theorem 8.**  The offset exists, the inner maxima are attained, and the outer minimum
is attained and equals the offset. -/
theorem hk_offset {a b τ₁ τ₂ : ℝ} (ha : 0 < a ^ 2) (hb : 0 < b ^ 2) (h₁ : 0 < τ₁)
    (h₂ : 0 < τ₂) : ∃ G : ℝ,
    Tendsto (fun P => sumHK a b (P * τ₁) (P * τ₂) - Lp P) atTop (𝓝 G) ∧
    IsLeast (dualVal (a ^ 2) (b ^ 2) (τ₁ + a ^ 2 * τ₂) (τ₂ + b ^ 2 * τ₁) '' Icc 0 1) G :=
  ⟨_, hk_offset_law ha hb h₁ h₂, law_minimax ha hb (by positivity) (by positivity)⟩

end InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
end
