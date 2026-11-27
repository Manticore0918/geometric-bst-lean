module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Essay

/-- 代数恒等式验证 (`ring` 策略) -/
theorem sq_add_sq_identity (a b : ℝ) :
    (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
  ring

/-- 实数均值不等式变形验证 (`nlinarith` 策略) -/
theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- 素数判定验证 (`norm_num` 策略) -/
theorem prime_2027 : Nat.Prime 2027 := by
  norm_num

end Essay


