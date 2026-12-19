/-
  Polya4DOblate/WeylCounting.lean
  Standalone zero-Mathlib algebra of the four-dimensional Weyl/Polya counting
  bound N <= C k^4 (with C = 1/64 for unit-4-ball volume normalization):
  fourth-power monotonicity, rectangle closure, dominating-spheroid adaptive
  backward k-marching, Faber-Krahn floor, and finite chain cover.
-/
import Polya4DOblate.OrderedField

namespace Polya4DOblate

section Weyl4D

variable {R : Type} [OrderedField R]

/-- The four-dimensional Weyl power k^4, with k = sqrt(lambda). -/
def fourth (k : R) : R := (k * k) * (k * k)

theorem fourth_nonneg (k : R) : (0 : R) ≤ fourth k :=
  OrderedField.mul_nonneg (sq_nonneg k) (sq_nonneg k)

theorem sq_mono {a b : R} (ha : (0 : R) ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have hb : (0 : R) ≤ b := OrderedField.le_trans ha h
  exact OrderedField.le_trans (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_right h hb)

/-- Monotonicity of k -> k^4 on k >= 0. -/
theorem fourth_mono {a b : R} (ha : (0 : R) ≤ a) (h : a ≤ b) : fourth a ≤ fourth b :=
  sq_mono (sq_nonneg a) (sq_mono ha h)

/-- The four-dimensional Polya ceiling C k^4 is monotone in k for C >= 0. -/
theorem weyl4_mono {C a b : R} (hC : (0 : R) ≤ C) (ha : (0 : R) ≤ a) (h : a ≤ b) :
    C * fourth a ≤ C * fourth b :=
  mul_le_mul_of_nonneg_left (fourth_mono ha h) hC

/--
  Rectangle closing lemma in dimension 4: if N <= Nub <= C K0^4 and 0 <= K0 <= k,
  then N <= C k^4.
-/
theorem rect_closes_4d {N Nub C K0 k : R} (hN : N ≤ Nub) (hub : Nub ≤ C * fourth K0)
    (hC : (0 : R) ≤ C) (hK0 : (0 : R) ≤ K0) (hk : K0 ≤ k) : N ≤ C * fourth k :=
  OrderedField.le_trans hN (OrderedField.le_trans hub (weyl4_mono hC hK0 hk))

/--
  Dominating-spheroid adaptive backward k-march step:
  On a strip [ga, gb], let E* be the enclosing spheroid with semi-axes
  A >= ga^(-1/4) and C_axis >= gb^(3/4). Domain monotonicity gives
  N(E_g, k) <= N(E*, k) <= N(E*, k_cur) <= B. If the step certifies
  B <= C * k_next^4 with 0 <= k_next <= k <= k_cur, then N(E_g, k) <= C * k^4
  for every k in [k_next, k_cur].
-/
theorem dominating_spheroid_step {N_g N_star B C k_next k : R}
    (h_dom : N_g ≤ N_star) (h_cert : N_star ≤ B) (h_step : B ≤ C * fourth k_next)
    (hC : (0 : R) ≤ C) (hk_next : (0 : R) ≤ k_next) (hk_lo : k_next ≤ k) :
    N_g ≤ C * fourth k :=
  rect_closes_4d (OrderedField.le_trans h_dom h_cert) h_step hC hk_next hk_lo

/--
  Finite backward k-march chain: if a sequence of breakpoints kGrid(0) >= ... >= kGrid(m)
  satisfies kGrid(m) <= k <= kGrid(0), then k lies in some step interval
  [kGrid(j+1), kGrid(j)] with j < m.
-/
theorem backward_march_chain (kGrid : Nat → R) (k : R) :
    ∀ m : Nat, kGrid m ≤ k → k ≤ kGrid 0 →
      (m = 0 ∧ k = kGrid 0) ∨ ∃ j, j < m ∧ kGrid (j + 1) ≤ k ∧ k ≤ kGrid j := by
  intro m
  induction m with
  | zero =>
    intro hlo hhi
    exact Or.inl ⟨rfl, OrderedField.le_antisymm hhi hlo⟩
  | succ m ih =>
    intro hlo hhi
    rcases OrderedField.le_total (kGrid m) k with hge | hle
    · rcases ih hge hhi with ⟨hm, heq⟩ | ⟨j, hj, hjlo, hjhi⟩
      · subst hm
        exact Or.inr ⟨0, Nat.zero_lt_succ 0, hlo, hhi⟩
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hjlo, hjhi⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, hlo, hle⟩

/-- Faber-Krahn floor: below the ground eigenvalue, N = 0 <= C k^4. -/
theorem faber_krahn_zero_4d {N C k : R} (hN : N = 0) (hC : (0 : R) ≤ C) :
    N ≤ C * fourth k := by
  rw [hN]; exact OrderedField.mul_nonneg hC (fourth_nonneg k)

/--
  Finite chain cover: a point g with b 0 <= g <= b (n+1) lies in some
  consecutive interval [b i, b (i+1)] with i <= n.
-/
theorem chain_cover (b : Nat → R) (g : R) :
    ∀ n : Nat, b 0 ≤ g → g ≤ b (n + 1) → ∃ i, i ≤ n ∧ b i ≤ g ∧ g ≤ b (i + 1) := by
  intro n
  induction n with
  | zero => intro h0 h1; exact ⟨0, Nat.le_refl 0, h0, h1⟩
  | succ n ih =>
    intro h0 h1
    rcases OrderedField.le_total g (b (n + 1)) with hle | hge
    · rcases ih h0 hle with ⟨i, hi, hlo, hhi⟩
      exact ⟨i, Nat.le_succ_of_le hi, hlo, hhi⟩
    · exact ⟨n + 1, Nat.le_refl _, hge, h1⟩

end Weyl4D

end Polya4DOblate
