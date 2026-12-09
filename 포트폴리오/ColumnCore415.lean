/-
  ColumnCore415.lean — ColumnCore.lean의 명제를 Lean 4.15 코어(Init)만으로 옮긴 판
  확인 방법:  lean ColumnCore415.lean   (Lean 4.15.0과 4.37.0-rc1에서 오류 없이 통과)
  LeanJ 편집기(안드로이드, Lean 4.15)에서도 그대로 열어 검사할 수 있다.

  4.15 코어에는 유리수 Rat과 grind 전술이 없다. 그래서
    · 유리수는 분자 num : Int, 분모 den : Nat인 구조체 Q로 직접 정의하고,
    · 이항 계수 1, 2, 1은 grind 대신 전개(simp)와 omega로 증명한다.
  시간 점화식의 일반 정리 가운데 영점(고정점, 한 걸음 도달, 유한 걸음 불가)과 부호는 분자로 증명한다.
  크기 순서(걸음마다 작아짐, 패턴의 순서)는 이 판에서 구체적인 ρ로 확인하고,
  모든 ρ에 대한 일반 정리는 ColumnCore.lean(Lean 4.37 코어의 Rat)에 있다.
  P ≠ NP 자체는 미해결 문제이므로 정리로 증명하지 않는다.
-/

namespace ColumnCore415

/-! ## 1. 전역 상수: 이항 계수 1, 2, 1 (염색체 T1, 파스칼 삼각형) -/

theorem binom_121 (a b : Int) : (a + b) ^ 2 = 1 * a ^ 2 + 2 * (a * b) + 1 * b ^ 2 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
  rw [Int.mul_comm b a]
  omega

def pascal : Nat → List Nat
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (0 :: pascal n) (pascal n ++ [0])

theorem pascal_row2 : pascal 2 = [1, 2, 1] := by decide
theorem pascal_row4 : pascal 4 = [1, 4, 6, 4, 1] := by decide

/-! ## 2. 한 방향 흐름: x ∨ True 축약에는 역이 없다 -/

theorem or_true_collapses (x : Bool) : (x || true) = true := by cases x <;> rfl

theorem or_true_no_inverse : ¬ ∃ g : Bool → Bool, ∀ x, g (x || true) = x := by
  intro ⟨g, hg⟩
  have h1 := hg true
  have h2 := hg false
  simp at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ## 3. 점화식 A: a_n = n·a_(n−1) + 1  (1, 2, 5, 16, 65, 326, … = ⌊n!·e⌋, n ≥ 1) -/

def recA : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * recA n + 1

theorem recA_values : (List.range 8).map recA = [1, 2, 5, 16, 65, 326, 1957, 13700] := by decide

/-! ## 4. 국소화 항등식: 몫을 더하면 전체와 정확히 같다 -/

theorem shares_split (l₁ l₂ : List Int) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

/-! ## 5. 정확한 유리수 Q와 시간 점화식 D_(n+1) = ρ·D_n -/

/-- 유리수 num/den. 약분하지 않아도 비교·판정은 교차곱으로 정확하다 -/
structure Q where
  num : Int
  den : Nat
deriving Repr, DecidableEq

def Q.mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def Q.add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def Q.sub (a b : Q) : Q := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def Q.neg (a : Q) : Q := ⟨-a.num, a.den⟩
def Q.divNat (a : Q) (k : Nat) : Q := ⟨a.num, a.den * k⟩
/-- a < b ⇔ a.num·b.den < b.num·a.den (분모가 양수일 때) -/
def Q.lt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)
def Q.le (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
/-- 값이 같은가 (분모가 달라도 교차곱으로 비교) -/
def Q.eqv (a b : Q) : Bool := decide (a.num * b.den = b.num * a.den)

def orbit (ρ D₀ : Q) : Nat → Q
  | 0 => D₀
  | n + 1 => ρ.mul (orbit ρ D₀ n)

/-- 영점 0은 매개변수 ρ와 무관한 고정점이다 (분자가 0으로 남는다) -/
theorem zero_fixed (ρ : Q) (d : Nat) (n : Nat) : (orbit ρ ⟨0, d⟩ n).num = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit, Q.mul, ih]

/-- 수축률이 0이면 한 걸음 만에 정확히 영점에 닿는다 -/
theorem reach_if_rho_zero (d : Nat) (D₀ : Q) : (orbit ⟨0, d⟩ D₀ 1).num = 0 := by
  simp [orbit, Q.mul]

/-- 수축률이 0이 아니면 어떤 유한 걸음에서도 영점에 닿지 못한다 -/
theorem never_reach {ρ D₀ : Q} (hρ : ρ.num ≠ 0) (hD : D₀.num ≠ 0) (n : Nat) :
    (orbit ρ D₀ n).num ≠ 0 := by
  induction n with
  | zero => exact hD
  | succ n ih => exact Int.mul_ne_zero hρ ih

/-- 수축률과 시작값의 분자가 양수면 궤도의 분자는 계속 양수다 -/
theorem orbit_pos {ρ D₀ : Q} (h0 : 0 < ρ.num) (hD : 0 < D₀.num) (n : Nat) :
    0 < (orbit ρ D₀ n).num := by
  induction n with
  | zero => exact hD
  | succ n ih => exact Int.mul_pos h0 ih

/-- '도달했다'는 부등식으로만 말한다: ρ = 1/2, D₀ = 1, ε = 1/1000 → 10걸음 뒤 -/
def reached (ρ D₀ ε : Q) (n : Nat) : Bool := (orbit ρ D₀ n).lt ε

theorem reached_at_10 : reached ⟨1, 2⟩ ⟨1, 1⟩ ⟨1, 1000⟩ 10 = true := by decide
theorem not_reached_at_9 : reached ⟨1, 2⟩ ⟨1, 1⟩ ⟨1, 1000⟩ 9 = false := by decide

/-- 수축하면 걸음마다 작아진다 (ρ = 1/2, 9/10, D₀ = 1, 처음 20걸음) -/
theorem strictly_shrinks_cases :
    (List.range 20).all (fun n => (orbit ⟨1, 2⟩ ⟨1, 1⟩ (n + 1)).lt (orbit ⟨1, 2⟩ ⟨1, 1⟩ n)) = true ∧
    (List.range 20).all (fun n => (orbit ⟨9, 10⟩ ⟨1, 1⟩ (n + 1)).lt (orbit ⟨9, 10⟩ ⟨1, 1⟩ n)) = true := by
  decide

/-! ## 6. 부등식이 패턴의 순서를 정한다
  ρ가 작은 패턴이 매 걸음 더 작다, 곧 먼저 사라진다 (ρ₁ = 1/2 < ρ₂ = 9/10, 처음 20걸음). -/

theorem pattern_order_cases :
    (List.range 20).all (fun n =>
      (orbit ⟨1, 2⟩ ⟨1, 1⟩ (n + 1)).lt (orbit ⟨9, 10⟩ ⟨1, 1⟩ (n + 1))) = true := by
  decide

/-- 같은 기준 ε에 먼저 닿는 쪽이 먼저 사라지는 패턴이다 (ρ = 1/2 은 10걸음, ρ = 9/10 은 66걸음) -/
theorem order_by_steps :
    reached ⟨1, 2⟩ ⟨1, 1⟩ ⟨1, 1000⟩ 10 = true ∧ reached ⟨9, 10⟩ ⟨1, 1⟩ ⟨1, 1000⟩ 65 = false ∧
    reached ⟨9, 10⟩ ⟨1, 1⟩ ⟨1, 1000⟩ 66 = true := by decide

/-! ## 7. 염색체: d′ = −d/2 (X 연관, 부호는 매 세대 뒤집힌다) -/

theorem chromo_T5_sign :
    (orbit ⟨-1, 2⟩ ⟨1, 1⟩ 1).eqv ⟨-1, 2⟩ = true ∧ (orbit ⟨-1, 2⟩ ⟨1, 1⟩ 2).eqv ⟨1, 4⟩ = true := by
  decide

/-! ## 8. 확인은 유한 걸음: 구간 판정은 계산으로 끝난다 -/

def inInterval (x L U : Q) : Bool := L.le x && x.le U

theorem check_one_third : inInterval ⟨1, 3⟩ ⟨333, 1000⟩ ⟨334, 1000⟩ = true := by decide

/-! ## 9. 세 사다리: e는 몫, π는 수렴분수, i는 4걸음 주기 -/

/-- 연분수 수렴분수의 분자·분모: p_n = a_n·p_(n−1) + p_(n−2) -/
def convergentsAux : List Nat → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | [], _, _, _, _ => []
  | a :: as, p0, p1, q0, q1 =>
    (a * p1 + p0, a * q1 + q0) :: convergentsAux as p1 (a * p1 + p0) q1 (a * q1 + q0)

def convergents (cf : List Nat) : List (Nat × Nat) := convergentsAux cf 0 1 1 0

theorem pi_convergents :
    convergents [3, 7, 15, 1, 292] = [(3, 1), (22, 7), (333, 106), (355, 113), (103993, 33102)] := by
  decide

/-- 이웃한 수렴분수는 교차곱 차가 ±1: 사이 간격이 1/(q_n·q_(n+1)) -/
theorem convergent_gaps :
    (22 * 1 : Int) - 3 * 7 = 1 ∧ (333 * 7 : Int) - 22 * 106 = -1 ∧
    (355 * 106 : Int) - 333 * 113 = 1 ∧ (103993 * 113 : Int) - 355 * 33102 = -1 := by decide

/-- 가우스 정수 a + bi 를 (a, b)로: i를 곱하면 (−b, a) -/
def mulI (z : Int × Int) : Int × Int := (-z.2, z.1)

def ipow : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => mulI (ipow n)

theorem ipow_first4 : [ipow 1, ipow 2, ipow 3, ipow 4] = [(0, 1), (-1, 0), (0, -1), (1, 0)] := by decide

/-- i의 거듭제곱은 4걸음마다 닫힌다 (모든 n) -/
theorem mulI_four (z : Int × Int) : mulI (mulI (mulI (mulI z))) = z := by
  simp [mulI]

theorem ipow_period4 (n : Nat) : ipow (n + 4) = ipow n := mulI_four (ipow n)

/-- e^(iy)의 테일러 부분합 (실수부, 허수부)과 마지막 항 -/
def taylorStep (y : Q) : Nat → (Q × Q) × (Q × Q)
  | 0 => ((⟨1, 1⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 1⟩))
  | k + 1 =>
    let ((sr, si), (tr, ti)) := taylorStep y k
    let tr' := ((ti.mul y).neg).divNat (k + 1)
    let ti' := (tr.mul y).divNat (k + 1)
    ((sr.add tr', si.add ti'), (tr', ti'))

def modSq (y : Q) (p : Nat) : Q := let (r, i) := (taylorStep y p).1; (r.mul r).add (i.mul i)

/-- mod 4 규칙: p ≡ 3, 0 (mod 4)면 |R(iy)| < 1 (안정), 1, 2면 > 1 (증폭) — p = 1..12, y = 1/10 -/
theorem mod4_rule :
    (List.range 12).all (fun j => let p := j + 1;
      (modSq ⟨1, 10⟩ p).lt ⟨1, 1⟩ == (p % 4 == 3 || p % 4 == 0)) = true := by decide

/-- 전진 오일러 |1+iy|² = 1 + y², RK4 |R(iy)|² = 1 − y⁶/72 + y⁸/576 (y = 1/3, 2/5에서 정확히) -/
theorem euler_rk4_modulus :
    (modSq ⟨1, 3⟩ 1).eqv ⟨10, 9⟩ = true ∧ (modSq ⟨2, 5⟩ 1).eqv ⟨29, 25⟩ = true ∧
    (modSq ⟨1, 3⟩ 4).eqv ⟨3779065, 3779136⟩ = true ∧      -- 1 − (1/3)⁶/72 + (1/3)⁸/576
    (modSq ⟨2, 5⟩ 4).eqv ⟨3515429, 3515625⟩ = true := by   -- 1 − (2/5)⁶/72 + (2/5)⁸/576
  decide

end ColumnCore415
