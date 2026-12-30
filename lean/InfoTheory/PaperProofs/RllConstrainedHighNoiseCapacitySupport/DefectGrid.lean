import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RareTrial

/-! Finite-dimensional distributions through all atoms of the vector
of increments over successive intervals. Endpoints may coincide. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

def pathCount (z : Paths) (k : ℕ) := defects (fun j (w : Paths) => w j) z k

lemma path_increment (z : Paths) {u v : ℕ} (hu : u ≤ v) :
    pathCount z v - pathCount z u = edgeCount u (v-u) z := by
  have hl (k : ℕ) : pathCount z (u+k) = pathCount z u + edgeCount u k z := by
    unfold pathCount edgeCount defects
    rw [sum_range_add]
    simp [add_assoc]
  have he := hl (v-u)
  rw [Nat.add_sub_of_le hu] at he
  rw [he,Nat.add_sub_cancel_left]

def gridIndex (s : ℝ) (g : ℕ → ℝ) (i : ℕ) := ⌊s*g i⌋₊

def gridAtom (s : ℝ) (g : ℕ → ℝ) (j : ℕ → ℕ) (n : ℕ) :=
  {z : Paths | ∀ i < n, pathCount z (gridIndex s g (i+1))-pathCount z (gridIndex s g i) = j i}

variable {g : ℕ → ℝ} (hg : Monotone g) (h0 : g 0 = 0) (j : ℕ → ℕ)

include hg h0 in
lemma grid_le (s : ℝ) (n : ℕ) : gridIndex s g n ≤ gridIndex s g (n+1) := by
  rcases le_total 0 s with h|h
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (hg (Nat.le_succ n)) h)
  have hn : 0 ≤ g n := h0 ▸ hg (Nat.zero_le n)
  rw [gridIndex,Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hn)]
  exact Nat.zero_le _

include hg h0 in
lemma grid_succ (s : ℝ) (n : ℕ) :
    gridAtom s g j (n+1) = countHit (gridAtom s g j n) (gridIndex s g n)
      (gridIndex s g (n+1)-gridIndex s g n) (fun k => k = j n) := by
  ext z
  simp only [gridAtom,Set.mem_setOf_eq,countHit,Set.mem_setOf_eq,Nat.forall_lt_succ_right,
    path_increment z (grid_le hg h0 s n)]

include hg h0 in
lemma grid_meas (s : ℝ) (n : ℕ) :
    MeasurableSet[historySigma (gridIndex s g n)] (gridAtom s g j n) := by
  induction n with
  | zero => simp [gridAtom]
  | succ n ih =>
    rw [grid_succ hg h0]
    have hh := countHit_meas ih (gridIndex s g (n+1)-gridIndex s g n) (fun k => k = j n)
    rwa [← Nat.cast_add,Nat.add_sub_of_le (grid_le hg h0 s n)] at hh

variable {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure Paths}
    {hs : ∀ i, ShiftStationary (μ i)} {s q e : ι → ℝ} {a : ℝ}

lemma grid_scale (ht : Tendsto s l atTop) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun i => (⌊s i*x⌋₊:ℝ)/s i) l (𝓝 x) := by
  have h := (tendsto_const_nhds (x := x)).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop ht)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ hi,sub_mul,div_mul_cancel₀ _ hi.ne']
    linarith only [Nat.lt_floor_add_one (s i*x)]
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_le_iff₀ hi,mul_comm x]
  exact Nat.floor_le (by positivity)

include hg h0 in
theorem RarePairs.grid (h : RarePairs l μ hs s q e a) (n : ℕ) :
    Tendsto (fun i => (μ i : Measure Paths).real (gridAtom (s i) g j n)) l
      (𝓝 (∏ k ∈ range n, poissonAtom (a*(g (k+1)-g k)) (j k))) := by
  have hg' (n : ℕ) : 0 ≤ g n := h0 ▸ hg (Nat.zero_le n)
  induction n with
  | zero => simp [gridAtom]; exact tendsto_const_nhds
  | succ n ih =>
    rw [prod_range_succ]
    have hh : Tendsto (fun i => ((gridIndex (s i) g (n+1)-gridIndex (s i) g n:ℕ):ℝ)/s i)
        l (𝓝 (g (n+1)-g n)) := by
      refine ((grid_scale h.scale (hg' (n+1))).sub (grid_scale h.scale (hg' n))).congr ?_
      intro i
      rw [Nat.cast_sub (grid_le hg h0 _ _),sub_div]
      rfl
    refine (h.increment hh (j n) (fun i => grid_meas hg h0 j (s i) n) ih).congr ?_
    intro i
    rw [grid_succ hg h0]
    rfl

end
run_cmd do
  for result in #[``path_increment, ``grid_le, ``grid_succ, ``grid_meas,
      ``grid_scale, ``RarePairs.grid] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
