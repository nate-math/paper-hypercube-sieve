import Std

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

theorem oddSum_square (n : Nat) : oddSum n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddSum, ih, Nat.succ_mul n (n+1), Nat.mul_succ n n]
    omega
