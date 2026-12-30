import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A one-sided Bernoulli perturbation from a fair bit to a biased bit.
False denotes the bit value that can be flipped. Swapping both labels
handles the other perturbation. All means are probability means.
-/

namespace RouteNoise

/-- The argument applies on the interval obtained by dividing by the mean.
Both masses are at least 1/4, so a nonnegative input never exceeds four
times that mean. -/
theorem power_floor {h x : ℝ} (hh : 0 ≤ h) (hx : 0 < x) (hu : x ≤ 4) :
    1 - 2*h ≤ x ^ (-h) := by
  have log4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [Real.rpow_def_of_pos hx]
  have lx := le_trans (Real.log_le_log hx hu) log4
  linarith [Real.add_one_le_exp (Real.log x * (-h)), mul_le_mul_of_nonneg_right lx hh]

/-- Uniform quadratic curvature of x ↦ x^p on [0,4], for p = 2-h. -/
theorem curvature {h p : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hp : p = 2-h) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 4)
      (fun x => x ^ p - (p * (p-1) * (1-2*h) / 2) * x^2) := by
  have hp1 : 1 ≤ p := by linarith
  let c := p * (p-1) * (1-2*h) / 2
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => p * x^(p-1) - c * (2*x))
    (f'' := fun x => p * ((p-1) * x^((p-1)-1)) - c * 2)
    (convex_Icc _ _) ?_ ?_ ?_ ?_
  · exact ((Real.differentiable_rpow_const hp1).continuous.sub
         (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · intro x _
    have hd : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using hasDerivAt_pow 2 x
    exact ((Real.hasDerivAt_rpow_const (Or.inr hp1)).sub
      (hd.const_mul c)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
      simpa using (hasDerivAt_id' x).const_mul (2:ℝ)
    have hd' := Real.hasDerivAt_rpow_const (p := p-1) (Or.inl (ne_of_gt hx.1))
    exact ((hd'.const_mul p).sub (hd.const_mul c)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    dsimp only [c]
    rw [show p - 1 - 1 = -h by linarith]
    have hpp : 0 ≤ p * (p-1) := by
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left (power_floor hh hx.1 hx.2.le) hpp]


/-- Exact decomposition into squared mean and damped variance, valid for signed inputs. -/
theorem bit_variance {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    (((1-2*h)*a+2*h*b)^2+b^2)/2 =
      ((1/2-h)*a+(1/2+h)*b)^2 + (1-2*h)/(1+2*h) *
      ((1/2-h)*a^2+(1/2+h)*b^2-((1/2-h)*a+(1/2+h)*b)^2) := by
  have hden : 0 < 1+2*h := by linarith
  field_simp
  ring

set_option maxHeartbeats 800000 in
/-- Bernoulli's inequality converts the power deficit into a variance bound. -/
theorem normalized {h p a b : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hp : p = 2-h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : (1/2-h)*a+(1/2+h)*b = 1) :
    (((1-2*h)*a + 2*h*b)^2 + b^2)/2 ≤ ((1/2-h)*a^p+(1/2+h)*b^p)^(2/p) := by
  have hp0 : 0 < p := by linarith
  have xa : a ∈ Set.Icc (0:ℝ) 4 := by
    exact ⟨ha, by nlinarith [mul_nonneg (sub_nonneg.mpr hu) ha, mul_nonneg hh hb]⟩
  have xb : b ∈ Set.Icc (0:ℝ) 4 := by
    exact ⟨hb, by nlinarith [mul_nonneg (sub_nonneg.mpr hu) ha, mul_nonneg hh hb]⟩
  have j := (curvature hh hu hp).2 xa xb (show 0 ≤ 1/2-h by linarith)
    (show 0 ≤ 1/2+h by linarith) (by linarith)
  simp only [smul_eq_mul, hn, Real.one_rpow, one_pow] at j
  let s := (1/2-h)*a^p+(1/2+h)*b^p
  have hs : 0 ≤ s := add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ha p))
    (mul_nonneg (by linarith) (Real.rpow_nonneg hb p))
  have bern := one_add_mul_self_le_rpow_one_add (s := s-1) (by linarith) (p := 2/p)
    ((le_div_iff₀ hp0).mpr (by linarith))
  rw [show 1+(s-1) = s by ring] at bern
  have hk : 0 ≤ 1-2*h := by linarith
  have hpos : 0 ≤ h*(1-2*h)^3*(a-b)^2/4 := by positivity
  have diff : ((1/2-h)*a+(1/2+h)*b)^2 + (1-h)*(1-2*h) *
      ((1/2-h)*a^2+(1/2+h)*b^2-((1/2-h)*a+(1/2+h)*b)^2)
      - (((1-2*h)*a+2*h*b)^2+b^2)/2 = h*(1-2*h)^3*(a-b)^2/4 := by ring
  rw [hn, one_pow] at diff
  refine le_trans ?_ bern
  calc
    _ ≤ 1 + (1-h)*(1-2*h)*((1/2-h)*a^2+(1/2+h)*b^2-1) := by
      linarith only [diff, hpos]
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
      dsimp only [s]
      subst p
      linarith only [j]

/-- Two-point contraction, with the zero input included. -/
theorem bit {h p a b : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hp : p = 2-h)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (((1-2*h)*a + 2*h*b)^2 + b^2)/2 ≤ ((1/2-h)*a^p+(1/2+h)*b^p)^(2/p) := by
  have hp0 : 0 < p := by linarith
  have hs : 0 ≤ (1/2-h)*a^p+(1/2+h)*b^p :=
    add_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ha p))
      (mul_nonneg (by linarith) (Real.rpow_nonneg hb p))
  let m := (1/2-h)*a+(1/2+h)*b
  by_cases hm : 0 < m
  · have nn := normalized hh hu hp (div_nonneg ha hm.le) (div_nonneg hb hm.le)
      (by rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]; exact div_self hm.ne')
    rw [Real.div_rpow ha hm.le p, Real.div_rpow hb hm.le p,
        ← mul_div_assoc _ (a^p), ← mul_div_assoc _ (b^p), ← add_div _ _ (m^p),
        Real.div_rpow hs (Real.rpow_nonneg hm.le p) (2/p), ← Real.rpow_mul hm.le,
        show p*(2/p) = 2 by field_simp, Real.rpow_two,
        show (((1-2*h)*(a/m)+2*h*(b/m))^2+(b/m)^2)/2 =
          ((((1-2*h)*a+2*h*b)^2+b^2)/2)/m^2 by field_simp] at nn
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hm)).mp nn
  · have hmn : a/4 + b/4 ≤ m := by
      dsimp only [m]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) ha, mul_nonneg hh hb]
    have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    refine le_trans ?_ (Real.rpow_nonneg hs _)
    norm_num [a0, b0]

/-- An n-bit string, written recursively to allow the first bit to be split off. -/
def Bits : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

/-- Mean under independent bits of bias u toward true. -/
noncomputable def mean (u : ℝ) : (n : ℕ) → (Bits n → ℝ) → ℝ
  | 0, f => f ()
  | n+1, f => (1-u)*mean u n (fun x => f (false,x)) + u*mean u n (fun x => f (true,x))

/-- Expectation over the independent flips of each false bit with probability 2h,
given an input string. -/
noncomputable def noise (h : ℝ) : (n : ℕ) → (Bits n → ℝ) → Bits n → ℝ
  | 0, f, _ => f ()
  | n+1, f, x =>
    if Prod.fst x then noise h n (fun z => f (true, z)) (Prod.snd x)
    else (1-2*h)*noise h n (fun z => f (false, z)) (Prod.snd x)
      + 2*h*noise h n (fun z => f (true, z)) (Prod.snd x)

theorem mean_mono {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n : ℕ}
    {f g : Bits n → ℝ} (h : ∀ x, f x ≤ g x) : mean u n f ≤ mean u n g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [mean, mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun x => h (false, x))) (sub_nonneg.mpr hu1))
      (mul_le_mul_of_nonneg_left (ih (fun x => h (true, x))) hu0)

theorem mean_const (u a : ℝ) (n : ℕ) : mean u n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mean, ih]; ring

theorem mean_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n : ℕ}
    {f : Bits n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean u n f := by
  exact (mean_const u 0 n).symm.le.trans (mean_mono hu0 hu1 h)

theorem mean_mix (u a b : ℝ) (n : ℕ) (f g : Bits n → ℝ) :
    mean u n (fun x => (a*f x+b*g x)^2) =
      a^2 * mean u n (fun x => (f x)^2) + 2*a*b * mean u n (fun x => f x*g x)
        + b^2 * mean u n (fun x => (g x)^2) := by
  induction n with
  | zero => simp only [mean]; ring
  | succ n ih => simp only [mean, ih]; ring

/-- Bounding the mixed term using a nonnegative quadratic avoids divisions at zero. -/
theorem mean_mix_le {u a b F G : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : 0 ≤ F) (hG : 0 ≤ G)
    {n : ℕ} {f g : Bits n → ℝ}
    (hf : mean u n (fun x => (f x)^2) ≤ F^2) (hg : mean u n (fun x => (g x)^2) ≤ G^2) :
    mean u n (fun x => (a*f x+b*g x)^2) ≤ (a*F+b*G)^2 := by
  let e := mean u n (fun x => f x*g x)
  have q : ∀ t : ℝ, 0 ≤ F^2 * (t*t) + 2*e*t + G^2 := by
    intro t
    have hq : 0 ≤ mean u n (fun x => (t*f x+1*g x)^2) :=
      mean_nonneg hu0 hu1 (fun _ => sq_nonneg _)
    rw [mean_mix] at hq
    dsimp only [e]
    linarith only [hq, mul_le_mul_of_nonneg_left hf (sq_nonneg t), hg]
  have de := discrim_le_zero q
  rw [discrim] at de
  have cross : e ≤ F*G := by
    by_contra! h
    linarith only [de, sq_lt_sq' (show -(e) < F*G by linarith [mul_nonneg hF hG]) h]
  rw [mean_mix]
  dsimp only [e] at cross
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg a),
    mul_le_mul_of_nonneg_left hg (sq_nonneg b),
    mul_le_mul_of_nonneg_left cross (mul_nonneg ha hb)]

theorem root_squared {s : ℝ} (hs : 0 ≤ s) (p : ℝ) : (s ^ p⁻¹)^2 = s ^ (2/p) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hs, div_eq_mul_inv, mul_comm]

/-- The squared L² norm on the fair cube of the conditional mean is bounded by
the squared Lᵖ norm on the biased cube. Each induction step bounds the L² norm
of a nonnegative mixture and then uses the two-point contraction on these norms. -/
theorem tensor {h p : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hp : p = 2-h)
    (n : ℕ) (f : Bits n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    mean (1/2) n (fun x => (noise h n f x)^2) ≤
      (mean (1/2+h) n (fun x => (f x)^p))^(2/p) := by
  have hp0 : 0 < p := by linarith
  induction n with
  | zero =>
    simp only [noise, mean]
    rw [← Real.rpow_mul (hf ()), show p*(2/p) = 2 by field_simp, Real.rpow_two]
  | succ n ih =>
    let g (i : Bool) (x : Bits n) := f (i, x)
    let s (i : Bool) := mean (1/2+h) n (fun x => (g i x)^p)
    have hs (i : Bool) : 0 ≤ s i :=
      mean_nonneg (by linarith) (by linarith) (fun x => Real.rpow_nonneg (hf (i,x)) p)
    let r (i : Bool) := (s i)^p⁻¹
    have hr (i : Bool) : 0 ≤ r i := Real.rpow_nonneg (hs i) _
    have ih' (i : Bool) : mean (1/2) n (fun x => (noise h n (g i) x)^2) ≤ (r i)^2 := by
      dsimp only [r]
      rw [root_squared (hs i)]
      exact ih (g i) (fun x => hf (i, x))
    have hm := mean_mix_le (a := 1-2*h) (b := 2*h) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (hr false) (hr true) (ih' false) (ih' true)
    have step := bit hh hu hp (hr false) (hr true)
    rw [show (r false)^p = s false from Real.rpow_inv_rpow (hs false) hp0.ne',
        show (r true)^p = s true from Real.rpow_inv_rpow (hs true) hp0.ne'] at step
    rw [mean, mean, show 1-(1/2+h) = 1/2-h by ring]
    refine le_trans ?_ step
    simp only [noise, Bool.false_eq_true, ↓reduceIte]
    dsimp only [g] at hm
    have hi := ih' true
    dsimp only [g] at hi
    linarith only [hm, hi]

/-- The marginal distribution produced by the independent flips is the biased cube. -/
theorem marginal (h : ℝ) (n : ℕ) (f : Bits n → ℝ) :
    mean (1/2) n (noise h n f) = mean (1/2+h) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have mix (a b : ℝ) (g k : Bits n → ℝ) :
        mean (1/2) n (fun x => a*g x+b*k x) =
        a*mean (1/2) n g+b*mean (1/2) n k := by
      clear ih f
      induction n with
      | zero => rfl
      | succ n ih' => simp only [mean, ih']; ring
    rw [mean, mean]
    simp only [noise, Bool.false_eq_true, ↓reduceIte, mix, ih]
    ring

/-- Indicator of a Boolean event. -/
noncomputable def ind (b : Bool) : ℝ := if b then 1 else 0

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> simp [ind]

theorem event {h : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (n : ℕ) (e : Bits n → Bool) :
    mean (1/2) n (fun x => (noise h n (fun y => ind (e y)) x)^2) ≤
    (mean (1/2+h) n (fun y => ind (e y)))^(2/(2-h)) := by
  have hi (b : Bool) : (ind b)^(2-h) = ind b := by
    cases b <;> simp [ind, Real.zero_rpow (show 2-h ≠ 0 by linarith)]
  simpa only [hi] using tensor hh hu rfl n (fun y => ind (e y)) (fun _ => ind_nonneg _)

theorem mean_mul (u a : ℝ) (n : ℕ) (f : Bits n → ℝ) :
    mean u n (fun x => a*f x) = a*mean u n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

theorem mean_sum {I : Type*} (u : ℝ) (n : ℕ) (s : Finset I) (g : I → Bits n → ℝ) :
    mean u n (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, mean u n (g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mean, ih, Finset.sum_add_distrib, Finset.mul_sum]

/-- Indicator that at least one of a family of conditional probabilities
exceeds a threshold. -/
noncomputable def exceeds {I : Type*} {n : ℕ} (s : Finset I)
    (z : I → Bits n → ℝ) (τ : ℝ) (x : Bits n) : ℝ := by
  classical
  exact if ∃ i ∈ s, τ < z i x then 1 else 0

theorem union_second_moment {I : Type*} {n : ℕ} (s : Finset I)
    (z : I → Bits n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    τ^2 * mean (1/2) n (exceeds s z τ) ≤
      ∑ i ∈ s, mean (1/2) n (fun x => (z i x)^2) := by
  rw [← mean_mul, ← mean_sum (g := fun i x => (z i x)^2)]
  apply mean_mono (by norm_num) (by norm_num)
  intro x
  unfold exceeds
  split
  · next hx =>
    obtain ⟨i, hi, hit⟩ := hx
    rw [mul_one]
    exact (pow_le_pow_left₀ hτ.le hit.le 2).trans
      (Finset.single_le_sum (f := fun j => (z j x)^2) (fun _ _ => sq_nonneg _) hi)
  · rw [mul_zero]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Simultaneous control on a finite family of query events. The budget T
bounds the number of queries on every input. Each biased event mass is at
most B. This statement applies directly on a suffix with a fixed prefix. -/
theorem light {I : Type*} {n : ℕ} (s : Finset I) (e : I → Bits n → Bool)
    {h τ B T : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hbudget : ∀ y, (∑ i ∈ s, ind (e i y)) ≤ T)
    (hmass : ∀ i ∈ s, mean (1/2+h) n (fun y => ind (e i y)) ≤ B) :
    mean (1/2) n (exceeds s (fun i => noise h n (fun y => ind (e i y))) τ) ≤
      (T * B^(h/(2-h))) / τ^2 := by
  let b (i : I) := mean (1/2+h) n (fun y => ind (e i y))
  have hb (i : I) : 0 ≤ b i :=
    mean_nonneg (by linarith) (by linarith) (fun _ => ind_nonneg _)
  have htotal : ∑ i ∈ s, b i ≤ T := by
    rw [← mean_sum (g := fun i y => ind (e i y))]
    exact (mean_mono (by linarith) (by linarith) hbudget).trans (mean_const _ _ _).le
  have hden : 0 < 2-h := by linarith
  have hex : 0 ≤ h/(2-h) := div_nonneg hh hden.le
  apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
  rw [mul_comm]
  refine (union_second_moment _ _ hτ).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (b i)^(2/(2-h)) := Finset.sum_le_sum (fun i _ => event hh hu n (e i))
    _ ≤ ∑ i ∈ s, b i * B^(h/(2-h)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [show 2/(2-h) = 1 + h/(2-h) by field_simp; ring,
        Real.rpow_add_of_nonneg (hb i) zero_le_one hex, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hb i) (hmass i hi) hex) (hb i)
    _ ≤ T * B^(h/(2-h)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right htotal (Real.rpow_nonneg hB _)

/-- Relabel the cube to handle flips from true to false. -/
def flip : (n : ℕ) → Bits n → Bits n
  | 0, _ => ()
  | n+1, x => (!Prod.fst x, flip n (Prod.snd x))

theorem mean_flip (u : ℝ) (n : ℕ) (f : Bits n → ℝ) :
    mean u n (fun y => f (flip n y)) = mean (1-u) n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mean, mean]
    simp only [flip, Bool.not_true, Bool.not_false]
    rw [ih (fun y => f (true,y)), ih (fun y => f (false,y))]
    ring

/-- The same conditional expectation with independent true-to-false flips. -/
noncomputable def down (h : ℝ) (n : ℕ) (f : Bits n → ℝ) (x : Bits n) : ℝ :=
  noise h n (fun y => f (flip n y)) (flip n x)

theorem tensor_down {h p : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hp : p = 2-h)
    (n : ℕ) (f : Bits n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    mean (1/2) n (fun x => (down h n f x)^2) ≤
      (mean (1/2-h) n (fun x => (f x)^p))^(2/p) := by
  unfold down
  rw [mean_flip (1/2) n (fun x => (noise h n (fun y => f (flip n y)) x)^2),
      show (1:ℝ)-1/2 = 1/2 by norm_num]
  have bound := tensor hh hu hp n (fun x => f (flip n x)) (fun x => hf _)
  rw [mean_flip (1/2+h) n (fun x => (f x)^p), show 1-(1/2+h) = 1/2-h by ring] at bound
  exact bound

theorem light_down {I : Type*} {n : ℕ} (s : Finset I) (e : I → Bits n → Bool)
    {h τ B T : ℝ} (hh : 0 ≤ h) (hu : h ≤ 1/4) (hτ : 0 < τ) (hB : 0 ≤ B)
    (hbudget : ∀ y, (∑ i ∈ s, ind (e i y)) ≤ T)
    (hmass : ∀ i ∈ s, mean (1/2-h) n (fun y => ind (e i y)) ≤ B) :
    mean (1/2) n (exceeds s (fun i => down h n (fun y => ind (e i y))) τ) ≤
      (T * B^(h/(2-h))) / τ^2 := by
  let e' (i : I) (y : Bits n) := e i (flip n y)
  have hb (i : I) (hi : i ∈ s) : mean (1/2+h) n (fun y => ind (e' i y)) ≤ B := by
    dsimp only [e']
    rw [mean_flip (1/2+h) n (fun x => ind (e i x)), show 1-(1/2+h) = 1/2-h by ring]
    exact hmass i hi
  let z (i : I) := noise h n (fun y => ind (e' i y))
  change mean (1/2) n (fun x => exceeds s z τ (flip n x)) ≤ _
  rw [mean_flip (1/2) n (exceeds s z τ), show (1:ℝ)-1/2 = 1/2 by norm_num]
  exact light s e' hh hu hτ hB (fun y => hbudget (flip n y)) hb

#print axioms bit_variance
#print axioms bit
#print axioms marginal
#print axioms tensor
#print axioms tensor_down
#print axioms event
#print axioms light
#print axioms light_down

end RouteNoise
