module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Spline
/-! # Trigonometric sum of autocorrelation coefficients -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Wilson

def combined : List ℤ → List ℤ → List ℤ
  | [],v => v
  | u,[] => u
  | a::u,b::v => (a+b) :: combined u v

def corr : List ℤ → List ℤ
  | [] => []
  | a::u => combined ((a::u).map (a*·)) (corr u)

def sig : List ℤ → (ℕ → ℝ) → ℝ
  | [],_ => 0
  | a::u,f => a*f 0 + sig u (fun n => f (n+1))

theorem sig_combined (u v : List ℤ) (f : ℕ → ℝ) :
    sig (combined u v) f = sig u f + sig v f := by
  induction u generalizing v f with
  | nil => simp [combined,sig]
  | cons a u ih =>
    cases v with
    | nil => simp [combined,sig]
    | cons b v =>
      rw [combined,sig,sig,sig,ih]
      push_cast
      ring

theorem sig_map (a : ℤ) (u : List ℤ) (f : ℕ → ℝ) :
    sig (u.map (a*·)) f = a*sig u f := by
  induction u generalizing f with
  | nil => simp [sig]
  | cons b u ih =>
    rw [List.map_cons,sig,ih,sig]
    push_cast
    ring

theorem sig_linear (u : List ℤ) (a b : ℝ) (f g : ℕ → ℝ) :
    sig u (fun n => a*f n+b*g n) = a*sig u f + b*sig u g := by
  induction u generalizing f g with
  | nil => simp [sig]
  | cons b' u ih =>
    rw [sig,sig,sig,ih (fun n => f (n+1)) (fun n => g (n+1))]
    ring

theorem sig_mul (u : List ℤ) (a : ℝ) (f : ℕ → ℝ) :
    sig u (fun n => a*f n) = a*sig u f := by
  simpa using sig_linear u a 0 f f

def mult (n : ℕ) : ℤ := if n = 0 then 1 else 2

def C (θ : ℝ) (n : ℕ) := cos (n*θ)
def S (θ : ℝ) (n : ℕ) := sin (n*θ)
def T (θ : ℝ) (n : ℕ) := (mult n:ℝ)*C θ n

theorem rotC (θ : ℝ) (u : List ℤ) :
    sig u (fun n => C θ (n+1)) = cos θ*sig u (C θ)-sin θ*sig u (S θ) := by
  rw [sub_eq_add_neg,← neg_mul,← sig_linear]
  congr 1
  funext n
  simp only [C,S,Nat.cast_add,Nat.cast_one,add_mul,one_mul,cos_add]
  ring

theorem rotS (θ : ℝ) (u : List ℤ) :
    sig u (fun n => S θ (n+1)) = sin θ*sig u (C θ)+cos θ*sig u (S θ) := by
  rw [← sig_linear]
  congr 1
  funext n
  simp only [C,S,Nat.cast_add,Nat.cast_one,add_mul,one_mul,sin_add]
  ring

theorem energy (θ : ℝ) (u : List ℤ) :
    sig (corr u) (T θ) = (sig u (C θ))^2 + (sig u (S θ))^2 := by
  induction u with
  | nil => simp [corr,sig]
  | cons a u ih =>
    have he (n : ℕ) : T θ (n+1) = 2 * C θ (n+1) := by simp [T,mult]
    rw [corr,sig_combined,sig_map,ih,sig,sig,sig,rotC,rotS]
    simp_rw [he,sig_mul u 2 (fun n => C θ (n+1)),rotC]
    rw [show T θ 0 = 1 by simp [T,C,mult],show C θ 0 = 1 by simp [C],
      show S θ 0 = 0 by simp [S]]
    linear_combination -((sig u (C θ))^2+(sig u (S θ))^2) * sin_sq_add_cos_sq θ

def isum : List ℤ → (ℕ → ℤ) → ℤ
  | [],_ => 0
  | a::u,f => a*f 0 + isum u (fun n => f (n+1))

theorem cast_isum (u : List ℤ) (f : ℕ → ℤ) :
    (isum u f:ℝ) = sig u (fun n => (f n:ℝ)) := by
  induction u generalizing f with
  | nil => simp [isum,sig]
  | cons a u ih =>
    rw [isum,sig,Int.cast_add,Int.cast_mul,ih]

theorem sig_nn (u : List ℤ) (h : ∀ a ∈ u, 0 ≤ a) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    0 ≤ sig u f := by
  induction u generalizing f with
  | nil => simp [sig]
  | cons a u ih =>
    rw [sig]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h a (by simp)) (hf 0))
      (ih (fun b hb => h b (by simp [hb])) _ (fun _ => hf _))

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Wilson
