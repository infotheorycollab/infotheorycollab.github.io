module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Endpoint

/-! Sum the Mordell recurrences along a strip of width M. Vertical steps
advance the summation point, horizontal steps add one dual summand. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Finset
open Complex (I)

def valE (x b : ℝ) (n m : ℕ) :=
  x*((n:ℝ)-1/2)^2/2+b*(n-1/2)+m/2

def fracE (x b : ℝ) (n m : ℕ) := x*(n-1/2)+b-m

def E (x b : ℝ) (n m : ℕ) :=
  -(I*ray) * ph (valE x b n m) * Jm x (fracE x b n m)

def dualPhase (x b : ℝ) :=
  I * ray * (√(8/x) : ℂ) * ph (-(1-b)^2/(2*x))

def dual (x b : ℝ) (m : ℕ) := dualPhase x b * gaussian m (-1/x) ((b-1)/x)

variable {x : ℝ}

theorem E_forward (hx : 0 < x) (b : ℝ) (n m : ℕ) :
    E x b (n+1) m - E x b n m = ph (x*n^2/2+b*n) := by
  have hp : ph (valE x b (n+1) m) =
      ph (valE x b n m) * ph (x/2+fracE x b n m) := by
    rw [← ph_add, show valE x b (n+1) m =
        valE x b n m + (x/2+fracE x b n m) + ((m:ℤ):ℝ) by
          unfold valE fracE;push_cast;ring,ph_add,ph_integer,mul_one]
  have hs : fracE x b (n+1) m = fracE x b n m + x := by unfold fracE;push_cast;ring
  have hh : x*n^2/2+b*n = valE x b n m + (x/8+fracE x b n m/2) := by
    unfold valE fracE;ring
  rw [E,E,hp,hs,hh,ph_add (valE x b n m),← jump hx]
  ring

theorem E_down (hx : 0 < x) (b : ℝ) (n m : ℕ) :
    E x b n m - E x b n (m+1) = dual x b (m+1) - dual x b m := by
  have hp : ph (valE x b n m) = -ph (valE x b n (m+1)) := by
    have hh : ph (1/2) = -1 := by
      unfold ph
      rw [show 2*π*(1/2) = π by ring]
      exact Complex.exp_pi_mul_I
    rw [show valE x b n (m+1) = valE x b n m + 1/2 by unfold valE;push_cast;ring,
      ph_add,hh]
    ring
  have hs : fracE x b n m = fracE x b n (m+1) + 1 := by unfold fracE;push_cast;ring
  have ht : ph (valE x b n (m+1)) * ph (-(fracE x b n (m+1))^2/(2*x)) =
      ph (-(1-b)^2/(2*x)) * ph ((-1/x)*m^2/2+(b-1)/x*m) := by
    rw [← ph_add,← ph_add,show valE x b n (m+1)+ -(fracE x b n (m+1))^2/(2*x) =
        -(1-b)^2/(2*x)+((-1/x)*m^2/2+(b-1)/x*m)+((↑n*(↑m+1) : ℤ) : ℝ) by
          unfold valE fracE;push_cast;field_simp;ring, ph_add,ph_integer,mul_one]
  rw [E,E,hp,hs]
  unfold dual dualPhase gaussian
  rw [sum_range_succ]
  have hh := shift_one hx (fracE x b n (m+1))
  linear_combination I*ray*ph (valE x b n (m+1)) * hh + I*ray*↑(√(8/x)) * ht

theorem rectangle (hx : 0 < x) (b : ℝ) (n m : ℕ) :
    gaussian n x b = dual x b m + E x b n m - E x b 0 0 := by
  induction m with
  | zero =>
    induction n with
    | zero => simp [gaussian,dual]
    | succ n ih =>
      rw [gaussian,sum_range_succ,← E_forward hx b n 0]
      unfold gaussian at ih
      rw [ih]
      ring
  | succ m ih =>
    rw [ih]
    linear_combination E_down hx b n m

theorem norm_E (hx : 0 < x) (b : ℝ) (n m : ℕ) (hs : 0 ≤ fracE x b n m)
    (hs' : fracE x b n m < 1) :
    ‖E x b n m‖ ≤ 1/√x/2 := by
  unfold E
  rw [norm_mul,norm_mul,norm_neg,ph_norm,mul_one]
  exact endpoint_bound hx (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem norm_dual (hx : 0 < x) (b : ℝ) (m : ℕ) :
    ‖dual x b m‖ = 1/√x * ‖gaussian m (-1/x) ((b-1)/x)‖ := by
  rw [dual,dualPhase,norm_mul,norm_mul,norm_mul,ph_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),norm_scale hx]

theorem gaussian_period (n : ℕ) (x b : ℝ) (k : ℤ) :
    gaussian n x (b+k) = gaussian n x b := by
  refine sum_congr rfl fun j _ => ?_
  rw [show x*j^2/2+(b+k)*j = x*j^2/2+b*j + ((k*j : ℤ) : ℝ) by push_cast;ring,
    ph_add,ph_integer,mul_one]

theorem real_pair (hx : 0 < x) (b : ℝ) (n a : ℕ) (hn : x*n ≤ a) :
    ∃ m ≤ a, ∃ c : ℝ, ‖gaussian n x b‖ ≤ 1/√x * ‖gaussian m (-1/x) c‖ + 1/√x := by
  let k : ℤ := ⌊b - x/2⌋
  let t := b + (-k : ℤ)
  have h₀ : 0 ≤ fracE x t 0 0 ∧ fracE x t 0 0 < 1 := by
    have h1 : (k : ℝ) ≤ b-x/2 := Int.floor_le _
    have h2 : b-x/2 < (k:ℝ)+1 := Int.lt_floor_add_one _
    unfold fracE t
    push_cast
    constructor <;> linarith
  let m := ⌊fracE x t n 0⌋₊
  have hv : fracE x t n 0 = fracE x t 0 0 + x*n := by unfold fracE;push_cast;ring
  have hm : (m : ℝ) ≤ fracE x t n 0 := Nat.floor_le
    (by rw [hv]; exact add_nonneg h₀.1 (by positivity))
  have hm' : fracE x t n 0 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hma : m ≤ a := by
    have h : (m:ℝ) < a+1 := by linarith [h₀.2]
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have hf : fracE x t n m = fracE x t n 0 - m := by unfold fracE;push_cast;ring
  refine ⟨m,hma,(t-1)/x,?_⟩
  rw [← gaussian_period n x b (-k),rectangle hx t n m,← norm_dual hx t m]
  apply le_trans (norm_sub_le _ _)
  have ha := norm_E hx t n m (by linarith) (by linarith)
  have hb := norm_E hx t 0 0 h₀.1 h₀.2
  linarith [norm_add_le (dual x t m) (E x t n m)]

theorem pairwise : PairBound := by
  intro q a ha hv M hM b
  have hq : 1 ≤ q := by unfold valid at hv;omega
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx := div_pos ha0 hq0
  have hn : (a:ℝ)/q*M ≤ a := by
    refine le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hM : (M:ℝ) ≤ q) hx.le) ?_
    rw [div_mul_cancel₀ _ hq0.ne']
  obtain ⟨m,hm,c,h⟩ := real_pair hx b M a hn
  refine ⟨m,hm,c,?_⟩
  rw [show (-1:ℝ)/(a/q) = -(q:ℝ)/a by field_simp,Real.sqrt_div ha0.le] at h
  apply le_trans (div_le_div_of_nonneg_right h (sqrt_nonneg _))
  unfold toll
  have hs := sqrt_pos.mpr hq0
  have ht := sqrt_pos.mpr ha0
  exact le_of_eq (by field_simp)

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
