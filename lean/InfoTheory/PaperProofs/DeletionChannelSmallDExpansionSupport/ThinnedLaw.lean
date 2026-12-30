import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Inversion

/-! The finite-dimensional laws of the geometric-gap output are stationary. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

variable {f g μ : Law} {d : ℝ}

theorem skip_add (f g : Law) (k : ℕ) (u : List Bool) :
    skip k (fun v => f v + g v) u = skip k f u + skip k g u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp only [skip, ih]; ring

theorem avg_add (hd : 2 * |d| < 1) (hf : Bdd f) (hg : Bdd g) (u : List Bool) :
    avg d (fun v => f v + g v) u = avg d f u + avg d g u := by
  obtain ⟨C,hc⟩ := hf
  obtain ⟨D,he⟩ := hg
  unfold avg
  rw [← ((avg_abs hd hc u).1).tsum_add (avg_abs hd he u).1]
  simp_rw [skip_add,mul_add]

theorem avg_prepend (f : Law) (a : Bool) (v : List Bool) :
    avg d (fun z => f (a::z)) v = avg d f (a::v) := by
  unfold avg
  simp_rw [skip_prepend (f := f) (g := fun z => f (a::z)) a (fun _ => rfl)]

theorem bdd_compose (hf : Bdd f) (k : List Bool → List Bool) : Bdd (fun u => f (k u)) := by
  obtain ⟨C,hc⟩ := hf
  exact ⟨C, fun _ => hc _⟩

theorem future_stationary (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w) (hd : 2*|d| < 1)
    (w u : List Bool) :
    future μ d w (false::u) + future μ d w (true::u) = future μ d w u := by
  induction w generalizing u with
  | nil => exact (h.2 u).1
  | cons a w ih =>
    let f := fun z => future μ d w (z ++ [a])
    have hb := future_bdd hd (input_bdd h hp) w
    change avg d f (false::u) + avg d f (true::u) = avg d f u
    rw [← avg_prepend, ← avg_prepend f true]
    simp only [f, List.cons_append]
    rw [← avg_add hd
      (bdd_compose hb (fun z => false::(z ++ [a])))
      (bdd_compose hb (fun z => true::(z ++ [a])))]
    simp_rw [ih]

theorem future_right (h : Consistent μ) (hp : ∀ w, 0 ≤ μ w) (hd : 2*|d| < 1)
    (w u : List Bool) :
    future μ d (w ++ [false]) u + future μ d (w ++ [true]) u = future μ d w u := by
  induction w generalizing u with
  | nil =>
    have hb := input_bdd h hp
    change avg d (fun z => μ (z ++ [false])) u + avg d (fun z => μ (z ++ [true])) u = μ u
    rw [← avg_add hd (bdd_compose hb _) (bdd_compose hb _)]
    simp_rw [fun z => (h.2 z).2]
    have hh (k : ℕ) (v) : skip k μ v = μ v := by
      induction k generalizing v with
      | zero => rfl
      | succ k ih => rw [skip, ih, ih, (h.2 v).2]
    have hsmall : |d| < 1 := by linarith
    have hn : 1-d ≠ 0 := by linarith [(abs_lt.mp hsmall).2]
    unfold avg
    simp_rw [hh]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_abs_lt_one hsmall,
      mul_inv_cancel₀ hn, one_mul]
  | cons a w ih =>
    let f (b : Bool) := fun z => future μ d (w ++ [b]) (z ++ [a])
    have hb (b : Bool) : Bdd (f b) :=
      bdd_compose (future_bdd hd (input_bdd h hp) (w ++ [b])) _
    change avg d (f false) u + avg d (f true) u = avg d (fun z => future μ d w (z ++ [a])) u
    rw [← avg_add hd (hb false) (hb true)]
    simp_rw [f,ih]

open Lean in
run_cmd do
  for nm in #[``skip_add, ``avg_add, ``avg_prepend, ``bdd_compose, ``future_stationary,
      ``future_right] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
