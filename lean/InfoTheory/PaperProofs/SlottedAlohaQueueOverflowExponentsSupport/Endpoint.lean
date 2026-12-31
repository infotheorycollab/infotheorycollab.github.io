module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic

/-! A stable, non-degenerate Regime B example on the boundary y=1.
The formerly open quadrant in Theorem 1 missed this optimizer.
Both packets are always decoded when transmitted. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Endpoint

def A := bernoulliArrival (23/108) (by norm_num) (by norm_num)
def B := bernoulliArrival (1/5) (by norm_num) (by norm_num)
def ch := symMprChannel 1 1 (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
def p : ℝ := 1/2

def f (x : ℝ) := (85+23*x)*(x+1)/(216*x)
def g (y : ℝ) := (4+y)*(y+1)/(10*y)

theorem factor {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phi12 A B ch p p x y = f x * g y ∧
    phi1 A B ch p x y = f x * ((4+y)/5) ∧
    phi2 A B ch p x y = ((85+23*x)/108) * g y := by
  simp only [phi12, phi1, phi2, phi12Gen, phi1Gen, phi2Gen, A, B, bernoulliArrival_mgf,
    p, ch, TwoUserMprChannel.mu1, TwoUserMprChannel.mu2, TwoUserMprChannel.mu12,
    TwoUserMprChannel.nu1, TwoUserMprChannel.nu2, symMprChannel, f, g]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

theorem g_min {y : ℝ} (hy : 0 < y) : 9/10 ≤ g y := by
  unfold g
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (y-2)]

theorem f_above {x : ℝ} (hx : 85/23 < x) : 1 < f x := by
  unfold f
  rw [lt_div_iff₀ (by linarith)]
  linarith [mul_pos (show 0 < x-1 by linarith) (show 0 < 23*x-85 by linarith)]

theorem g_above {y : ℝ} (hy : 4 < y) : 1 < g y := by
  unfold g
  rw [lt_div_iff₀ (by linarith)]
  linarith [mul_pos (show 0 < y-1 by linarith) (show 0 < y-4 by linarith)]

theorem max_interior :
    ((5,2) : ℝ × ℝ) ∈ GammaBar A B ch p p ∧
    ∀ z ∈ GammaBar A B ch p p, z.1 ≤ 5 := by
  constructor
  · refine ⟨by norm_num, WithTop.coe_lt_top _, by norm_num, WithTop.coe_lt_top _, ?_⟩
    change phi12 A B ch p p 5 2 ≤ 1
    rw [(factor (by norm_num : (0:ℝ) < 5) (by norm_num : (0:ℝ) < 2)).1]
    norm_num [f,g]
  rintro ⟨x,y⟩ ⟨hx,_,hy,_,h⟩
  change phi12 A B ch p p x y ≤ 1 at h
  rw [(factor hx hy).1] at h
  change x ≤ 5
  by_contra! hgt
  have hf : 10/9 < f x := by
    unfold f
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_pos (show 0 < x-5 by linarith) (show 0 < 23*x-17 by linarith)]
  have hm := mul_lt_mul_of_pos_right hf (show 0 < g y by linarith [g_min hy])
  linarith [g_min hy]

theorem max_face1 :
    ((85/23,1) : ℝ × ℝ) ∈ GammaBar A B ch p p ∩ GammaBar1 A B ch p ∧
    ∀ z ∈ GammaBar A B ch p p ∩ GammaBar1 A B ch p, z.1 ≤ 85/23 := by
  constructor
  · have h := factor (by norm_num : (0:ℝ) < 85/23) (by norm_num : (0:ℝ) < 1)
    constructor <;> refine ⟨by norm_num, WithTop.coe_lt_top _, by norm_num, WithTop.coe_lt_top _, ?_⟩
    · change phi12 A B ch p p (85/23) 1 ≤ 1
      rw [h.1]
      norm_num [f,g]
    · change phi1 A B ch p (85/23) 1 ≤ 1
      rw [h.2.1]
      norm_num [f]
  rintro ⟨x,y⟩ ⟨⟨hx,_,hy,_,h⟩,_,_,_,_,k⟩
  change phi12 A B ch p p x y ≤ 1 at h
  change phi1 A B ch p x y ≤ 1 at k
  rw [(factor hx hy).1] at h
  rw [(factor hx hy).2.1] at k
  change x ≤ 85/23
  by_contra! hgt
  have hf := f_above hgt
  by_cases t : 1 ≤ y
  · exact k.not_gt (one_lt_mul_of_lt_of_le hf (by linarith))
  have hg : 1 < g y := by
    unfold g
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_pos (show 0 < 1-y by linarith) (show 0 < 4-y by linarith)]
  exact h.not_gt (one_lt_mul_of_lt_of_le hf hg.le)

theorem max_face2 :
    ((1,4) : ℝ × ℝ) ∈ GammaBar A B ch p p ∩ GammaBar2 A B ch p ∧
    ∀ z ∈ GammaBar A B ch p p ∩ GammaBar2 A B ch p, z.2 ≤ 4 := by
  constructor
  · have h := factor (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 4)
    constructor <;> refine ⟨by norm_num, WithTop.coe_lt_top _, by norm_num, WithTop.coe_lt_top _, ?_⟩
    · change phi12 A B ch p p 1 4 ≤ 1
      rw [h.1]
      norm_num [f,g]
    · change phi2 A B ch p 1 4 ≤ 1
      rw [h.2.2]
      norm_num [g]
  rintro ⟨x,y⟩ ⟨⟨hx,_,hy,_,h⟩,_,_,_,_,k⟩
  change phi12 A B ch p p x y ≤ 1 at h
  change phi2 A B ch p x y ≤ 1 at k
  rw [(factor hx hy).1, mul_comm] at h
  rw [(factor hx hy).2.2, mul_comm] at k
  change y ≤ 4
  by_contra! hgt
  have hg := g_above hgt
  by_cases t : 1 ≤ x
  · exact k.not_gt (one_lt_mul_of_lt_of_le hg (by linarith))
  have hf : 1 < f x := by
    unfold f
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 85-23*x by linarith)]
  exact h.not_gt (one_lt_mul_of_lt_of_le hg hf.le)

theorem no_open_crossing :
    ¬ ∃ x y : ℝ, 1 < x ∧ 1 < y ∧ phi1 A B ch p x y = 1 ∧ phi12 A B ch p p x y = 1 := by
  rintro ⟨x,y,hx,hy,h1,h12⟩
  obtain ⟨u,v,_⟩ := factor (zero_lt_one.trans hx) (zero_lt_one.trans hy)
  rw [u] at h12
  rw [v] at h1
  have hf : 0 < f x := by unfold f; positivity
  have hg : g y < (4+y)/5 := by
    unfold g
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_pos (show 0 < y-1 by linarith) (show 0 < 4+y by linarith)]
  exact (mul_lt_mul_of_pos_left hg hf).ne (h12.trans h1.symm)

/-- Former Regime B claim for the two concrete arrival laws. The three
optimizers are specified using the same feasible sets as the paper. -/
def OpenCrossingClaim : Prop :=
  ∀ M U V : ℝ × ℝ,
    M ∈ GammaBar A B ch p p → (∀ z ∈ GammaBar A B ch p p, z.1 ≤ M.1) →
    U ∈ GammaBar A B ch p p ∩ GammaBar1 A B ch p →
    (∀ z ∈ GammaBar A B ch p p ∩ GammaBar1 A B ch p, z.1 ≤ U.1) →
    V ∈ GammaBar A B ch p p ∩ GammaBar2 A B ch p →
    (∀ z ∈ GammaBar A B ch p p ∩ GammaBar2 A B ch p, z.2 ≤ V.2) →
    1 < M.2 → U.2 < M.2 → U.2 ≤ V.2 →
    ∃ x y : ℝ, 1 < x ∧ 1 < y ∧ phi1 A B ch p x y = 1 ∧ phi12 A B ch p p x y = 1

/-- Stable, steep, nondegenerate parameters satisfying the Regime B inequalities
but admitting no open-quadrant solution. This refutes the location assertion
alone. The exponent at the boundary is not contradicted. -/
theorem regimeB_endpoint :
    A.IsSteep ∧ B.IsSteep ∧ p ∈ Set.Ioc (0:ℝ) 1 ∧
    0 < ch.nu1 p ∧ 0 < ch.nu2 p ∧ 0 < ch.mu1 p p ∧ 0 < ch.mu2 p p ∧
    IsStable2 A.mean B.mean (ch.nu1 p) (ch.nu2 p) (ch.mu1 p p) (ch.mu2 p p) ∧
    ¬ OpenCrossingClaim := by
  refine ⟨bernoulliArrival_steep _ _ _, bernoulliArrival_steep _ _ _, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  rotate_left 6
  intro h
  exact no_open_crossing (h (5,2) (85/23,1) (1,4) max_interior.1 max_interior.2
    max_face1.1 max_face1.2 max_face2.1 max_face2.2 (by norm_num) (by norm_num) (by norm_num))

  all_goals
    norm_num [A, B, bernoulliArrival, ch, p, symMprChannel, TwoUserMprChannel.mu1,
      TwoUserMprChannel.mu2, TwoUserMprChannel.nu1, TwoUserMprChannel.nu2, IsStable2]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Endpoint
