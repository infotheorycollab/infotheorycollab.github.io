import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Main
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.GraphCap
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InfoBounds
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Count

/-!
# Strictly positive noise does not remove the graph

Every vertex of `G` is replaced by `m` interchangeable copies.  The jammer reveals a pair of
inputs containing the transmitted one, through heavy uniform noise, and contaminates the row a
little so that all hull intersections are stable.  Many copies make the information term exceed
`log₂ Θ(G)`; the graph term does not see the copies.
-/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

section hull
variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

lemma rowHull_ge {W : AVC S X Y} {x : X} {v : Y → ℝ} (hv : v ∈ rowHull W x) (f : Y → ℝ) {l : ℝ}
    (h : ∀ s, l ≤ ∑ y, (W s).trans x y * f y) : l ≤ ∑ y, v y * f y := by
  obtain ⟨q, hq0, hq1, hq⟩ := mem_rowHull_iff hv
  calc l = ∑ s, q s * l := by rw [← Finset.sum_mul, hq1, one_mul]
    _ ≤ ∑ s, q s * ∑ y, (W s).trans x y * f y :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hq0 s)
    _ = ∑ y, v y * f y := by
        simp only [hq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => by ring

lemma abs_sum_pert {u v f : Y → ℝ} {r M : ℝ} (h : ∑ y, |u y - v y| ≤ r) (hf : ∀ y, |f y| ≤ M)
    (hM : 0 ≤ M) : |∑ y, u y * f y - ∑ y, v y * f y| ≤ r * M := by
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ y, |u y * f y - v y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |u y - v y| * M := Finset.sum_le_sum fun y _ => by
        rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h hM

end hull

/-- Replace each vertex by a clique of `m` copies. -/
def blowUp {V : Type*} (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ G.Adj p.1 q.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm fun h => h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ)

/-- Pairs the jammer may reveal at input `x`. -/
def Legal (e : (V × Fin m) × (V × Fin m)) (x : V × Fin m) : Prop :=
  (e.1 = x ∨ e.2 = x) ∧ (e.1 = e.2 ∨ (blowUp G m).Adj e.1 e.2)

/-- The pair revealed at `x` when the jammer asks for `e`. -/
noncomputable def reveal (e : (V × Fin m) × (V × Fin m)) (x : V × Fin m) :
    (V × Fin m) × (V × Fin m) := if Legal G m e x then e else (x, x)

lemma reveal_legal (e : (V × Fin m) × (V × Fin m)) (x : V × Fin m) :
    Legal G m (reveal G m e x) x := by
  unfold reveal
  split_ifs with h
  · exact h
  · exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- Reveal a pair with probability `c` through uniform noise, contaminated by `t δ_y`. -/
noncomputable def noisyLaw (c t : ℝ) (e y₀ y : (V × Fin m) × (V × Fin m)) : ℝ :=
  (1 - t) * ((1 - c) / Fintype.card ((V × Fin m) × (V × Fin m)) + c * (if y = e then 1 else 0)) +
    t * (if y = y₀ then 1 else 0)

lemma noisyLaw_apply [Nonempty (V × Fin m)] (c t : ℝ) (e y₀ : (V × Fin m) × (V × Fin m))
    (f : (V × Fin m) × (V × Fin m) → ℝ) :
    ∑ y, noisyLaw m c t e y₀ y * f y =
      (1 - t) * (1 - c) / Fintype.card ((V × Fin m) × (V × Fin m)) * ∑ y, f y +
        (1 - t) * c * f e + t * f y₀ := by
  unfold noisyLaw
  have : ∀ y, ((1 - t) * ((1 - c) / Fintype.card ((V × Fin m) × (V × Fin m)) +
      c * (if y = e then 1 else 0)) + t * (if y = y₀ then 1 else 0)) * f y =
      (1 - t) * (1 - c) / Fintype.card ((V × Fin m) × (V × Fin m)) * f y +
        (1 - t) * c * (if y = e then f y else 0) + t * (if y = y₀ then f y else 0) := by
    intro y; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The centre AVC. -/
noncomputable def noisyAVC [Nonempty (V × Fin m)] (c t : ℝ) (hc : 0 ≤ c ∧ c ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    AVC (((V × Fin m) × (V × Fin m)) × ((V × Fin m) × (V × Fin m))) (V × Fin m)
      ((V × Fin m) × (V × Fin m)) := fun s =>
  { trans := fun x y => noisyLaw m c t (reveal G m s.1 x) s.2 y
    nonneg := fun x y => by
      unfold noisyLaw
      have h1 : 0 ≤ 1 - t := by linarith [ht.2]
      have h2 : 0 ≤ 1 - c := by linarith [hc.2]
      have h3 := hc.1
      have h4 := ht.1
      positivity
    sum_one := fun x => by
      have h := noisyLaw_apply m c t (reveal G m s.1 x) s.2 fun _ => 1
      simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      rw [h]
      have : (Fintype.card ((V × Fin m) × (V × Fin m)) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      field_simp; ring }

variable {G m}

/-- Contamination puts the common law of a legal pair inside every nearby hull. -/
lemma common_mem_hull [Nonempty (V × Fin m)] {c t r : ℝ} {hc : 0 ≤ c ∧ c ≤ 1} {ht : 0 ≤ t ∧ t ≤ 1}
    (hr : r ≤ t / Fintype.card ((V × Fin m) × (V × Fin m)))
    {W : AVC (((V × Fin m) × (V × Fin m)) × ((V × Fin m) × (V × Fin m))) (V × Fin m)
      ((V × Fin m) × (V × Fin m))}
    (hW : ∀ s x, ∑ y, |(W s).trans x y - (noisyAVC G m c t hc ht s).trans x y| ≤ r)
    {e : (V × Fin m) × (V × Fin m)} {x : V × Fin m} (he : Legal G m e x) :
    (fun y => (1 - t) * ((1 - c) / Fintype.card ((V × Fin m) × (V × Fin m)) +
      c * (if y = e then 1 else 0)) + t / Fintype.card ((V × Fin m) × (V × Fin m))) ∈
      rowHull W x := by
  set D : ℝ := (Fintype.card ((V × Fin m) × (V × Fin m)) : ℝ) with hD
  have hDpos : 0 < D := by rw [hD]; exact_mod_cast Fintype.card_pos
  set Z : (V × Fin m) × (V × Fin m) → ℝ := fun y => (1 - t) * ((1 - c) / D +
      c * (if y = e then 1 else 0)) + t / D with hZ
  by_contra hnot
  obtain ⟨F, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_rowHull W x)
    (isCompact_rowHull W x).isClosed hnot
  set f : (V × Fin m) × (V × Fin m) → ℝ := fun y => F (Pi.single y 1) with hf
  have hF : ∀ w : (V × Fin m) × (V × Fin m) → ℝ, F w = ∑ y, w y * f y := by
    intro w
    conv_lhs => rw [show w = ∑ y, w y • (Pi.single y 1 : (V × Fin m) × (V × Fin m) → ℝ) by
      funext z; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨y₁, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨y₂, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hrow := h1 _ (row_mem_rowHull W (e, y₁) x)
  rw [hF] at hrow h2
  -- unperturbed row
  have e1 : ∑ y, (noisyAVC G m c t hc ht (e, y₁)).trans x y * f y =
      (1 - t) * (1 - c) / D * ∑ y, f y + (1 - t) * c * f e + t * f y₁ := by
    have := noisyLaw_apply m c t (reveal G m e x) y₁ f
    rw [show reveal G m e x = e from if_pos he] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    change noisyLaw m c t (reveal G m e x) y₁ y * _ = _
    rw [show reveal G m e x = e from if_pos he]
  have e2 : ∑ y, Z y * f y =
      (1 - t) * (1 - c) / D * ∑ y, f y + (1 - t) * c * f e + t / D * ∑ y, f y := by
    have : ∀ y, Z y * f y = (1 - t) * (1 - c) / D * f y +
        (1 - t) * c * (if y = e then f y else 0) + t / D * f y := by
      intro y; simp only [hZ]; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have e3 : ∑ y, f y ≤ (D - 1) * f y₁ + f y₂ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₂)]
    have h3 : ∑ y ∈ Finset.univ.erase y₂, f y ≤ ∑ _y ∈ Finset.univ.erase y₂, f y₁ :=
      Finset.sum_le_sum fun y _ => hmax y (Finset.mem_univ y)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos] at h3
    push_cast at h3
    linarith
  -- perturbation, measured against the centred functional
  have e4 : ∑ y, (noisyAVC G m c t hc ht (e, y₁)).trans x y * f y - r * (f y₁ - f y₂) ≤
      ∑ y, (W (e, y₁)).trans x y * f y := by
    have hp := abs_sum_pert (hW (e, y₁) x) (f := fun y => f y - f y₂) (M := f y₁ - f y₂)
      (fun y => by
        rw [abs_of_nonneg (by linarith [hmin y (Finset.mem_univ y)])]
        linarith [hmax y (Finset.mem_univ y)])
      (by linarith [hmax y₂ (Finset.mem_univ y₂)])
    have hc1 : ∀ U : DMC (V × Fin m) ((V × Fin m) × (V × Fin m)),
        ∑ y, U.trans x y * (f y - f y₂) = ∑ y, U.trans x y * f y - f y₂ := by
      intro U
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, U.sum_one, one_mul]
    rw [hc1, hc1] at hp
    linarith [(abs_le.mp hp).1]
  have e5 : r * (f y₁ - f y₂) ≤ t / D * (f y₁ - f y₂) :=
    mul_le_mul_of_nonneg_right hr (by linarith [hmax y₂ (Finset.mem_univ y₂)])
  have e6 : t / D * ∑ y, f y ≤ t * f y₁ - t / D * (f y₁ - f y₂) := by
    have h3 := mul_le_mul_of_nonneg_left e3 (div_nonneg ht.1 hDpos.le)
    have h4 : t / D * ((D - 1) * f y₁ + f y₂) = t * f y₁ - t / D * (f y₁ - f y₂) := by
      field_simp; ring
    linarith
  linarith

/-- Membership indicator of an input in a revealed pair. -/
noncomputable def inPair (x : V × Fin m) (y : (V × Fin m) × (V × Fin m)) : ℝ :=
  if y.1 = x ∨ y.2 = x then 1 else 0

lemma inPair_mem (x : V × Fin m) (y : (V × Fin m) × (V × Fin m)) :
    0 ≤ inPair x y ∧ inPair x y ≤ 1 := by unfold inPair; split_ifs <;> norm_num

/-- **Noise does not remove the graph.** For every finite graph `G` and every `a ∈ (0,1)` there is
an AVC with an open neighbourhood all of whose members have every transition probability above
`(1-a)/|𝒴|` and deterministic maximal-error capacity exactly `log₂ Θ(G)`. -/
theorem noise_floor [Nonempty V] (G : SimpleGraph V) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ (m : ℕ) (W₀ : AVC (((V × Fin m) × (V × Fin m)) × ((V × Fin m) × (V × Fin m)))
        (V × Fin m) ((V × Fin m) × (V × Fin m))) (r : ℝ), 0 < m ∧ 0 < r ∧
      ∀ W : AVC (((V × Fin m) × (V × Fin m)) × ((V × Fin m) × (V × Fin m)))
          (V × Fin m) ((V × Fin m) × (V × Fin m)),
        (∀ s x, ∑ y, |(W s).trans x y - (W₀ s).trans x y| ≤ r) →
        (∀ s x y, (1 - a) / Fintype.card ((V × Fin m) × (V × Fin m)) < (W s).trans x y) ∧
        hullGraph W = blowUp G m ∧
        avcDetMaxCapacity W = log2 (shannonCapacity G) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΘ1 := Known.one_le_shannonCapacity G
  -- number of copies
  obtain ⟨m, hm⟩ := exists_nat_ge
    (2 * Real.exp ((Real.log 2 + Real.log (shannonCapacity G)) / (a / 4)))
  have hm' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hmpos : 0 < m := by exact_mod_cast hm'
  haveI : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  set D : ℝ := (Fintype.card ((V × Fin m) × (V × Fin m)) : ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast Fintype.card_pos
  have hDpos : 0 < D := by linarith
  have hc : 0 ≤ a / 2 ∧ a / 2 ≤ 1 := ⟨by linarith, by linarith⟩
  have ht : 0 ≤ a / 4 ∧ a / 4 ≤ 1 := ⟨by linarith, by linarith⟩
  have hrle : a / (16 * D) ≤ a / 16 := by gcongr; linarith
  refine ⟨m, noisyAVC G m (a / 2) (a / 4) hc ht, a / (16 * D), hmpos, by positivity,
    fun W hW => ?_⟩
  have hentry : ∀ s x y, (1 - a) / D < (W s).trans x y := by
    intro s x y
    have h1 := Finset.single_le_sum (f := fun y => |(W s).trans x y -
      (noisyAVC G m (a / 2) (a / 4) hc ht s).trans x y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ y)
    have h2 := (abs_le.mp (h1.trans (hW s x))).1
    have h3 : (1 - a / 4) * ((1 - a / 2) / D) ≤
        (noisyAVC G m (a / 2) (a / 4) hc ht s).trans x y := by
      change _ ≤ noisyLaw m (a / 2) (a / 4) _ _ y
      unfold noisyLaw
      have i1 : 0 ≤ (1 - a / 4) * (a / 2 * (if y = reveal G m s.1 x then (1 : ℝ) else 0)) := by
        have : 0 ≤ 1 - a / 4 := by linarith
        positivity
      have i2 : 0 ≤ a / 4 * (if y = s.2 then (1 : ℝ) else 0) := by positivity
      rw [mul_add]; linarith
    have h4 : (1 - a) / D < (1 - a / 4) * ((1 - a / 2) / D) - a / (16 * D) := by
      rw [show (1 - a / 4) * ((1 - a / 2) / D) - a / (16 * D) =
        ((1 - a / 4) * (1 - a / 2) - a / 16) / D by field_simp]
      refine div_lt_div_of_pos_right ?_ hDpos
      nlinarith
    linarith
  have hshare : ∀ e x, Legal G m e x → _ := fun e x he =>
    common_mem_hull (r := a / (16 * D)) (hc := hc) (ht := ht) (by
      rw [div_div]; exact div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)) hW he
  -- expectation of a bounded statistic under any row
  have hstat : ∀ s x (f : (V × Fin m) × (V × Fin m) → ℝ), (∀ y, |f y| ≤ 1) →
      |∑ y, (W s).trans x y * f y - ((1 - a / 4) * (1 - a / 2) / D * ∑ y, f y +
        (1 - a / 4) * (a / 2) * f (reveal G m s.1 x) + a / 4 * f s.2)| ≤ a / 16 := by
    intro s x f hf
    have h := abs_sum_pert (hW s x) hf zero_le_one
    have h2 := noisyLaw_apply m (a / 2) (a / 4) (reveal G m s.1 x) s.2 f
    change |_ - ∑ y, noisyLaw m (a / 2) (a / 4) (reveal G m s.1 x) s.2 y * f y| ≤ _ at h
    rw [h2] at h
    exact h.trans (by linarith)
  have hgraph : hullGraph W = blowUp G m := by
    ext x x'
    constructor
    · rintro ⟨hne, v, hv, hv'⟩
      by_contra hnadj
      set f : (V × Fin m) × (V × Fin m) → ℝ := fun y => inPair x y - inPair x' y with hf
      have hf1 : ∀ y, |f y| ≤ 1 := fun y => by
        have h1 := inPair_mem x y; have h2 := inPair_mem x' y
        rw [abs_le]; simp only [hf]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      -- a legal pair at `x` never contains `x'`
      have hexcl : ∀ e, Legal G m e x → ¬ (e.1 = x' ∨ e.2 = x') := by
        rintro ⟨e1, e2⟩ ⟨h1, h2⟩ h3
        try simp only at h1 h2 h3
        rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
        · exact hne rfl
        · exact h2.elim hne hnadj
        · exact h2.elim (fun h => hne h.symm) fun h => hnadj h.symm
        · exact hne rfl
      have hexcl' : ∀ e, Legal G m e x' → ¬ (e.1 = x ∨ e.2 = x) := by
        rintro ⟨e1, e2⟩ ⟨h1, h2⟩ h3
        try simp only at h1 h2 h3
        rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
        · exact hne rfl
        · exact h2.elim (fun h => hne h.symm) fun h => hnadj h.symm
        · exact h2.elim hne hnadj
        · exact hne rfl
      set k₀ := (1 - a / 4) * (1 - a / 2) / D * ∑ y, f y
      have hx : k₀ + ((1 - a / 4) * (a / 2) - a / 4 - a / 16) ≤ ∑ y, v y * f y := by
        refine rowHull_ge hv f fun s => ?_
        have h1 := (abs_le.mp (hstat s x f hf1)).1
        have hL := reveal_legal G m s.1 x
        have h2 : f (reveal G m s.1 x) = 1 := by
          simp only [hf, inPair, if_pos hL.1, if_neg (hexcl _ hL)]; norm_num
        rw [h2] at h1
        have h3 := (abs_le.mp (hf1 s.2)).1
        have h4 : -(a / 4) ≤ a / 4 * f s.2 := by nlinarith
        linarith
      have hx' : -k₀ + ((1 - a / 4) * (a / 2) - a / 4 - a / 16) ≤ ∑ y, v y * (-f y) := by
        refine rowHull_ge hv' (fun y => -f y) fun s => ?_
        have h1 := (abs_le.mp (hstat s x' f hf1)).2
        have hL := reveal_legal G m s.1 x'
        have h2 : f (reveal G m s.1 x') = -1 := by
          simp only [hf, inPair, if_pos hL.1, if_neg (hexcl' _ hL)]; norm_num
        rw [h2] at h1
        have h3 := (abs_le.mp (hf1 s.2)).2
        have h4 : a / 4 * f s.2 ≤ a / 4 := by nlinarith
        simp only [mul_neg, Finset.sum_neg_distrib]
        linarith
      simp only [mul_neg, Finset.sum_neg_distrib] at hx'
      nlinarith
    · intro hadj
      exact ⟨hadj.1, _, hshare (x, x') x ⟨Or.inl rfl, Or.inr hadj⟩,
        hshare (x, x') x' ⟨Or.inr rfl, Or.inr hadj⟩⟩
  refine ⟨hentry, hgraph, ?_⟩
  haveI : Nonempty (((V × Fin m) × (V × Fin m)) × ((V × Fin m) × (V × Fin m))) := inferInstance
  obtain ⟨⟨P, hP⟩, hmax⟩ := capacity_isGreatest W
  apply le_antisymm
  · -- copies do not help
    rw [← hP]
    refine (min_le_right _ _).trans ?_
    rw [hgraph]
    refine typeCapacity_le_of_pow _ P hΘ1 fun k hk δ => ?_
    refine le_trans ?_ (indepNumber_le_shannon_pow G hk)
    obtain ⟨C, hC, _, hCc⟩ := exists_ballIndep (blowUp G m) P δ k
    rw [← hCc]
    have hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i, (x i).1 ≠ (y i).1 ∧ ¬ G.Adj (x i).1 (y i).1 := by
      intro x hx y hy hne
      by_contra hcon
      push Not at hcon
      refine hC x hx y hy ⟨hne, fun i => ?_⟩
      by_cases hxy : x i = y i
      · exact Or.inl hxy
      · by_cases h1 : (x i).1 = (y i).1
        · exact Or.inr ⟨hxy, Or.inl h1⟩
        · exact Or.inr ⟨hxy, Or.inr (hcon i h1)⟩
    obtain ⟨g1, g2⟩ := image_indep (G := G) (fun (x : C) i => ((x : Fin k → V × Fin m) i).1)
      fun x y hne => hsep x x.2 y y.2 fun h => hne (Subtype.ext h)
    have := Known.card_le_indepNumber g1
    rw [g2] at this
    exact_mod_cast (by simpa using this : C.card ≤ indepNumber (strongPower G k))
  · -- spread every codeword evenly over the copies
    refine le_of_forall_lt_imp_le_of_dense fun ρ hρ => ?_
    obtain ⟨n, hn, Q, C, hC, hCne, hty, hrate⟩ := exists_typed_code G hρ
    have hmn : 0 < m * n := Nat.mul_pos hmpos hn
    let P' : ProbDist (V × Fin m) :=
      { pmf := fun p => Q.pmf p.1 / m
        nonneg := fun p => div_nonneg (Q.nonneg _) hm'.le
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Q.sum_one]
          exact Finset.sum_congr rfl fun v _ => by field_simp }
    have hP'le : ∀ p, P'.pmf p ≤ 1 / m := fun p => by
      change Q.pmf p.1 / m ≤ 1 / m
      gcongr
      rw [← Q.sum_one]; exact Finset.single_le_sum (fun v _ => Q.nonneg v) (Finset.mem_univ _)
    let w : (Fin m → C) → Fin (m * n) → V × Fin m := fun b =>
      concat fun j i => ((b j : Fin n → V) i, j)
    have hsep : ∀ b b', b ≠ b' → ∃ i, w b i ≠ w b' i ∧ ¬ (blowUp G m).Adj (w b i) (w b' i) := by
      intro b b' hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hj' : (b j : Fin n → V) ≠ b' j := fun h => hj (Subtype.ext h)
      have hnadj := hC _ (b j).2 _ (b' j).2
      have : ¬ ∀ i, (b j : Fin n → V) i = (b' j : Fin n → V) i ∨
          G.Adj ((b j : Fin n → V) i) ((b' j : Fin n → V) i) := fun h => hnadj ⟨hj', h⟩
      push Not at this
      obtain ⟨i, hi1, hi2⟩ := this
      refine ⟨finProdFinEquiv (j, i), fun h => hi1 ?_, fun h => ?_⟩
      · have := congrArg Prod.fst h
        simpa [w, concat] using this
      · have := h.2
        simp only [w, concat, Equiv.symm_apply_apply] at this
        exact this.elim hi1 hi2
    obtain ⟨Cw, hCw, g1, g2⟩ := exists_image_indep w hsep
    have hcardw : Cw.card = C.card ^ m := by rw [g2]; simp
    have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
    have hA : ρ ≤ typeCapacity (hullGraph W) P' := by
      rw [hgraph]
      have h := le_typeCapacity_of_code (blowUp G m) (P := P') hmn g1
        (by rw [← Finset.card_pos, hcardw]; positivity) (by
          intro x hx
          obtain ⟨b, rfl⟩ := hCw x hx
          refine type_eq_of_count _ fun p => ?_
          rw [typeCount_concat]
          have hblock : ∀ j, (typeCount (fun i => ((b j : Fin n → V) i, j)) p : ℝ) =
              if j = p.2 then (n : ℝ) * Q.pmf p.1 else 0 := by
            intro j
            split_ifs with hjp
            · rw [← count_eq_of_type hn (hty _ (b j).2) p.1,
                typeCount_filter _ _ fun _ => inferInstance,
                typeCount_filter _ _ fun _ => inferInstance]
              congr 2
              ext i
              simp [Prod.ext_iff, hjp]
            · rw [typeCount_filter _ _ fun _ => inferInstance, Finset.filter_eq_empty_iff.mpr]
              · simp
              · intro i _ h
                exact hjp (congrArg Prod.snd h)
          rw [Finset.sum_congr rfl fun j _ => hblock j]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
          change _ = ((m * n : ℕ) : ℝ) * (Q.pmf p.1 / m)
          push_cast; field_simp)
      refine hrate.trans (le_trans (le_of_eq ?_) h)
      rw [hcardw]
      push_cast
      rw [log2_pow]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    have hJ : log2 (shannonCapacity G) ≤ rowConvexInfo W P' := by
      refine le_csInf ⟨_, W (Classical.arbitrary _), fun x => row_mem_rowHull W _ x, rfl⟩ ?_
      rintro _ ⟨U, hU, rfl⟩
      let b : V × Fin m → (V × Fin m) × (V × Fin m) → ℝ := fun x y =>
        1 / 2 * (1 + (m : ℝ) / 2 * inPair x y)
      have hb0 : ∀ x y, 0 < b x y := fun x y => by
        have := (inPair_mem x y).1
        simp only [b]; positivity
      have h := score_le_infoNat P' (V := U.trans) (b := b) U.nonneg U.sum_one
        (fun x y => (hb0 x y).le) (fun x y _ _ => (hb0 x y).ne') (fun y => by
          have h1 : ∑ x, P'.pmf x * inPair x y ≤ 2 / m := by
            calc ∑ x, P'.pmf x * inPair x y ≤ ∑ x, ((if x = y.1 then 1 / (m : ℝ) else 0) +
                  (if x = y.2 then 1 / (m : ℝ) else 0)) := by
                  refine Finset.sum_le_sum fun x _ => ?_
                  have hp := hP'le x
                  have hp0 := P'.nonneg x
                  have hpos : 0 ≤ 1 / (m : ℝ) := by positivity
                  unfold inPair
                  by_cases c1 : y.1 = x <;> by_cases c2 : y.2 = x
                  · rw [if_pos (Or.inl c1), if_pos c1.symm, if_pos c2.symm]; linarith
                  · rw [if_pos (Or.inl c1), if_pos c1.symm, if_neg (Ne.symm c2)]; linarith
                  · rw [if_pos (Or.inr c2), if_neg (Ne.symm c1), if_pos c2.symm]; linarith
                  · rw [if_neg (by tauto), if_neg (Ne.symm c1), if_neg (Ne.symm c2)]; linarith
              _ = 2 / m := by
                  rw [Finset.sum_add_distrib]; simp; ring
          have h2 : ∑ x, P'.pmf x * b x y =
              1 / 2 * (∑ x, P'.pmf x) + (m : ℝ) / 4 * ∑ x, P'.pmf x * inPair x y := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => by simp only [b]; ring
          rw [h2, P'.sum_one]
          have h3 : (m : ℝ) / 4 * ∑ x, P'.pmf x * inPair x y ≤ m / 4 * (2 / m) := by gcongr
          have h4 : (m : ℝ) / 4 * (2 / m) = 1 / 2 := by field_simp; norm_num
          linarith)
      -- every row reveals the input with a fixed probability
      have hin : ∀ x, a / 4 ≤ ∑ y, U.trans x y * inPair x y := by
        intro x
        refine rowHull_ge (hU x) (inPair x) fun s => ?_
        have h1 := (abs_le.mp (hstat s x (inPair x) fun y => by
          rw [abs_of_nonneg (inPair_mem x y).1]; exact (inPair_mem x y).2)).1
        have hL := reveal_legal G m s.1 x
        have h2 : inPair x (reveal G m s.1 x) = 1 := if_pos hL.1
        rw [h2] at h1
        have h3 : 0 ≤ (1 - a / 4) * (1 - a / 2) / D * ∑ y, inPair x y := by
          have i1 : 0 ≤ 1 - a / 4 := by linarith
          have i2 : 0 ≤ 1 - a / 2 := by linarith
          have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => (inPair_mem x y).1
          positivity
        have h4 : 0 ≤ a / 4 * inPair x s.2 := mul_nonneg ht.1 (inPair_mem x _).1
        nlinarith
      have hL0 : 0 ≤ Real.log (1 + (m : ℝ) / 2) :=
        Real.log_nonneg (by linarith [half_pos hm'])
      have hlogb : ∀ x y, Real.log (b x y) =
          -Real.log 2 + inPair x y * Real.log (1 + (m : ℝ) / 2) := by
        intro x y
        have := (inPair_mem x y).1
        simp only [b]
        rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]
        unfold inPair
        split_ifs <;> simp
      have hscore : -Real.log 2 + a / 4 * Real.log (1 + (m : ℝ) / 2) ≤
          ∑ x, ∑ y, P'.pmf x * U.trans x y * Real.log (b x y) := by
        have hx : ∀ x, -Real.log 2 + a / 4 * Real.log (1 + (m : ℝ) / 2) ≤
            ∑ y, U.trans x y * Real.log (b x y) := by
          intro x
          have h1 : ∑ y, U.trans x y * Real.log (b x y) = -Real.log 2 * ∑ y, U.trans x y +
              (∑ y, U.trans x y * inPair x y) * Real.log (1 + (m : ℝ) / 2) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun y _ => by rw [hlogb]; ring
          rw [h1, U.sum_one, mul_one]
          have := mul_le_mul_of_nonneg_right (hin x) hL0
          linarith
        calc _ = ∑ x, P'.pmf x * (-Real.log 2 + a / 4 * Real.log (1 + (m : ℝ) / 2)) := by
              rw [← Finset.sum_mul, P'.sum_one, one_mul]
          _ ≤ ∑ x, P'.pmf x * ∑ y, U.trans x y * Real.log (b x y) :=
              Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (P'.nonneg x)
          _ = _ := by simp only [Finset.mul_sum, mul_assoc]
      have hmlog : Real.log 2 + Real.log (shannonCapacity G) ≤
          a / 4 * Real.log (1 + (m : ℝ) / 2) := by
        have h1 : (Real.log 2 + Real.log (shannonCapacity G)) / (a / 4) ≤
            Real.log (1 + (m : ℝ) / 2) := by
          rw [Real.le_log_iff_exp_le (by positivity)]; linarith
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      rw [← mutualInfo_joint_mul_log] at h
      unfold log2
      rw [div_le_iff₀ hl]
      linarith
    exact (le_min (hρ.le.trans hJ) hA).trans (hmax ⟨P', rfl⟩)

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
