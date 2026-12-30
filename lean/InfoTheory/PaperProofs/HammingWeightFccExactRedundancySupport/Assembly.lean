module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Offsets

/-! # Finite three-block assembly of binary chains -/
@[expose] public section
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Signs

variable {n R B K P t q u r : ℕ} {a d s : ℝ} {G : ℕ → ℕ → ℝ}

def Works (t r : ℕ) := ∃ F, Code r F ∧ ∀ i j : ℕ, i < j → j-i ≤ 2*t →
    F i j ≤ (r:ℝ)-4*t-2+2*(j-i:ℕ)

theorem Code.abs (h : Code P G) (i j : ℕ) : |G i j| ≤ P := by
  obtain ⟨p,hp,he⟩ := h
  rw [← he,Corr]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hh (k : Fin P) : |p i k * p j k| = 1 := by
    rcases (hp i k).mul (hp j k) with e|e <;> simp [e]
  simp [hh]

theorem Code.map (h : Code P G) (f : ℕ → ℕ) : Code P (fun i j => G (f i) (f j)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p ∘ f,fun _ _ => hp _ _, fun _ _ => he _ _⟩

theorem distance_step (hs : 0 < s) (ha : 0 < a) (hn : 0 < n) (hB : 0 < B)
    (hR : 0 < R) (hw : a-a/R ≤ n*B/s) (hw' : n*B/s ≤ a)
    {i j h : ℕ} (he : j/B/n=i/B/n+h) :
    a*(min h R)*s ≤ (j-i:ℕ)+2*a*s := by
  have hd : min h R*(n*B) ≤ j-i+n*B := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm B n] at he
    have h1 := Nat.mod_add_div i (n*B)
    have h2 := Nat.mod_add_div j (n*B)
    have h3 := Nat.mod_lt i (Nat.mul_pos hn hB)
    rw [he,Nat.mul_add] at h2
    have ht := Nat.mul_le_mul_left (n*B) (min_le_left h R)
    rw [Nat.mul_comm _ (min h R)] at ht
    omega
  have hdc := Nat.cast_le (α := ℝ) |>.mpr hd
  simp only [Nat.cast_add,Nat.cast_mul] at hdc
  have hp : (0:ℝ) < R := by positivity
  have hq : (a/R)*min h R ≤ a := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_right _ _)) ha.le
  have hu := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hw) (Nat.cast_nonneg (α := ℝ) (min h R))
  linarith only [hu,hdc,(div_le_iff₀ hs).mp hw',mul_le_mul_of_nonneg_right hq hs.le]

theorem approximate (hs : 0 < s) (hP : 0 < P) (hg : Code P G)
    (hfit : |(u*P:ℕ)/s-(4*n/a-4)| ≤ a) (b c : ℕ) :
    (u:ℝ)*G b c ≤ ((4*n/a-4)*(G b c/P)+a)*s := by
  have hp : (0:ℝ) < P := by positivity
  have h1 : |G b c/P| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact hg.abs b c
  have hh := mul_le_mul hfit h1 (abs_nonneg _) ((abs_nonneg _).trans hfit)
  rw [← abs_mul,mul_one] at hh
  have hw := (le_abs_self _).trans hh
  rw [sub_mul,show ((u*P:ℕ):ℝ)/s*(G b c/P) = (u:ℝ)*G b c/s by push_cast;field_simp] at hw
  rw [← div_le_iff₀ hs]
  linarith
theorem assemble (hb : Had B) (hk : Had K) (ht : 2*t+B < K*B)
    (hq : Had q) (hp : ∃ k : ℕ, 0 < k ∧ q = 2^k) (htq : 2*t < q^3)
    (hs : 0 < s) (ha : 0 < a) (hd : d ≤ 4) (he : 2 ≤ a*s)
    (hqs : 3*q ≤ a*s) (hn : 0 < n) (hR : 0 < R) (hP : 0 < P)
    (hw : a-a/R ≤ n*B/s) (hw' : n*B/s ≤ a)
    (hfit : |(u*P:ℕ)/s-(4*n/a-4)| ≤ a)
    (hceil : (u*P:ℕ) ≤ (K:ℝ)-4*s)
    (hg : Code P G)
    (h : ∀ b c : ℕ, b<c → ∀ h, c/n=b/n+h →
      (4*n/a-4)*(G b c/P) ≤ 2*a*(min h R)-d+5*a)
    (hr : 4*(t:ℝ)-(d-12*a)*s ≤ r)
    (hr' : K*(B-1)+u*P ≤ r) (hf : r-(K*(B-1)+u*P) ≤ q^2) : Works t r := by
  obtain ⟨F,hF,hFe⟩ := tensor hb hk ht
  obtain ⟨V,hV,hVe⟩ := filler hq hp hf htq
  have hh := (hF.add ((hg.repeat u).map (fun i => i/B))).add hV
  rw [Nat.add_sub_of_le hr'] at hh
  refine ⟨_,hh,?_⟩
  intro i j hij hj
  rw [hFe i j hij hj]
  have h1 := (hVe i j hij hj).trans hqs
  split
  · rename_i hs'
    rw [hs',hg.same]
    push_cast at hceil
    linarith [mul_le_mul_of_nonneg_right hd hs.le, Nat.cast_nonneg (α := ℝ) (j-i)]
  · rename_i hs'
    have hl := lt_of_le_of_ne (Nat.div_le_div_right hij.le) hs'
    let k := j/B/n-i/B/n
    have h2 : j/B/n=i/B/n+k := by
      unfold k
      have := Nat.div_le_div_right hl.le (c := n)
      omega
    have hd' := distance_step hs ha hn hb.1 hR hw hw' h2
    have hu := approximate hs hP hg hfit (i/B) (j/B)
    linarith only [hr,h1,he,hd',hu,mul_le_mul_of_nonneg_right (h _ _ hl _ h2) hs.le]
