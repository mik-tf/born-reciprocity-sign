import BornLean.Centralizer

/-!
# `κ < 0`: the reciprocity algebra is `gl(n,ℝ)`

Write `κ = -(μ*μ)` with `μ` central, `τ`-fixed and invertible.  The map
`Φ(M) = M.a + μ * M.c` (restriction to `V ⊗ e₊`) is a Lie algebra isomorphism from the
centralizer `{rec κ P R : P ∈ so(g), R ∈ Sym_g}` onto the full matrix algebra `B = gl(n)`.
Needed explicit data (Lean forces these): `g` symmetric and invertible, `2` invertible (`half`),
`μ` invertible (`μi`), all scalars central and symmetric.
-/

open Lean.Grind

namespace Born

universe u
variable {B : Type u} [Ring B] [Anti B]

local notation "τ" => Anti.tau

/-- Restriction to `V ⊗ e₊`. -/
def Phi (μ : B) (M : Blk B) : B := M.a + μ * M.c

theorem Phi_rec (μ k P R : B) : Phi μ (rec k P R) = P + μ * R := rfl

/-- `Φ` is multiplicative on the reciprocity algebra when `κ = -μ²`. -/
theorem Phi_mul {μ : B} (hμ : Scalar μ) (P R P' R' : B) :
    Phi μ (rec (-(μ * μ)) P R * rec (-(μ * μ)) P' R')
      = Phi μ (rec (-(μ * μ)) P R) * Phi μ (rec (-(μ * μ)) P' R') := by
  have hk : Scalar (-(μ * μ)) := ⟨fun b => by
      simp only [Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc, Scalar.pull hμ, Scalar.pull' hμ],
    by rw [tau_neg, Anti.tau_mul, hμ.fixed]⟩
  rw [rec_mul hk]
  simp only [Phi_rec]
  simp only [Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc, Scalar.pull hμ, Scalar.pull' hμ,
    Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib]
  grind

/-- `Φ` is a Lie algebra homomorphism: `Φ[M,N] = [ΦM, ΦN]`. -/
theorem Phi_br {μ : B} (hμ : Scalar μ) (P R P' R' : B) :
    Phi μ (Blk.br (rec (-(μ * μ)) P R) (rec (-(μ * μ)) P' R'))
      = Phi μ (rec (-(μ * μ)) P R) * Phi μ (rec (-(μ * μ)) P' R')
        - Phi μ (rec (-(μ * μ)) P' R') * Phi μ (rec (-(μ * μ)) P R) := by
  have hk : Scalar (-(μ * μ)) := ⟨fun b => by
      simp only [Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc, Scalar.pull hμ, Scalar.pull' hμ],
    by rw [tau_neg, Anti.tau_mul, hμ.fixed]⟩
  have e : Phi μ (Blk.br (rec (-(μ * μ)) P R) (rec (-(μ * μ)) P' R'))
      = Phi μ (rec (-(μ * μ)) P R * rec (-(μ * μ)) P' R')
        - Phi μ (rec (-(μ * μ)) P' R' * rec (-(μ * μ)) P R) := by
    simp only [Phi, Blk.br_a, Blk.br_c]
    simp only [Ring.mul_neg, Semiring.mul_assoc, Scalar.pull hμ, Scalar.pull' hμ,
      Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib]
    grind
  rw [e, Phi_mul hμ, Phi_mul hμ]

/-- Injectivity of `Φ` on the centralizer. -/
theorem Phi_inj {g gi half μ μi : B} (hg : τ g = g) (hgi : τ gi = gi)
    (h1 : gi * g = 1) (h2 : g * gi = 1) (hh : Scalar half) (hhh : half * (1 + 1) = 1)
    (hμ : Scalar μ) (hμi : Scalar μi) (hm : μi * μ = 1)
    {P R : B} (hP : So g P) (hR : Sym g R) (h0 : P + μ * R = 0) : P = 0 ∧ R = 0 := by
  have hPR : P = -(μ * R) := by grind
  have hS : τ P * g = g * P := by
    rw [hPR, tau_neg, Anti.tau_mul, hμ.fixed]
    unfold Sym at hR
    simp only [Ring.neg_mul, Ring.mul_neg, Semiring.mul_assoc]
    rw [Scalar.pull hμ, hR, Scalar.pull hμ]
  unfold So at hP
  have hgP : g * P = 0 := by
    have e : g * P + g * P = 0 := by
      calc g * P + g * P = τ P * g + g * P := by rw [hS]
        _ = 0 := hP
    have e2 : half * (g * P + g * P) = g * P := by
      calc half * (g * P + g * P) = (half * (1 + 1)) * (g * P) := by grind
        _ = g * P := by rw [hhh]; grind
    rw [← e2, e]; grind
  have hP0 : P = 0 := by
    calc P = (gi * g) * P := by rw [h1]; grind
      _ = gi * (g * P) := by grind
      _ = 0 := by rw [hgP]; grind
  have hR0 : R = 0 := by
    rw [hP0] at hPR
    calc R = (μi * μ) * R := by rw [hm]; grind
      _ = μi * (μ * R) := by grind
      _ = 0 := by
        have : μ * R = 0 := by grind
        rw [this]; grind
  exact ⟨hP0, hR0⟩

/-- Surjectivity: every `X ∈ gl(n)` is `Φ` of a centralizer element.  `ν = μ⁻¹/2`. -/
theorem Phi_surj {g gi half μ ν : B} (hg : τ g = g) (hgi : τ gi = gi)
    (h1 : gi * g = 1) (h2 : g * gi = 1) (hh : Scalar half) (hhh : half * (1 + 1) = 1)
    (hμ : Scalar μ) (hν : Scalar ν) (hνμ : ν * μ = half) (X : B) :
    ∃ P R, So g P ∧ Sym g R ∧ P + μ * R = X := by
  refine ⟨half * (X - gi * τ X * g), ν * (X + gi * τ X * g), ?_, ?_, ?_⟩
  · unfold So
    rw [Anti.tau_mul, hh.fixed, tau_sub, Anti.tau_mul, Anti.tau_mul, Anti.tau_tau, hg, hgi]
    have e : (τ X - g * (X * gi)) * half * g + g * (half * (X - gi * τ X * g))
        = half * (τ X * g - g * X * (gi * g)) + half * (g * X - (g * gi) * τ X * g) := by
      simp only [Semiring.mul_assoc, Ring.sub_eq_add_neg, Semiring.left_distrib,
        Semiring.right_distrib, Ring.mul_neg, Ring.neg_mul, Scalar.pull hh, Scalar.pull' hh]
    rw [e, h1, h2]; grind
  · unfold Sym
    rw [Anti.tau_mul, hν.fixed, Anti.tau_add, Anti.tau_mul, Anti.tau_mul, Anti.tau_tau, hg, hgi]
    have e : (τ X + g * (X * gi)) * ν * g = ν * (τ X * g + g * X * (gi * g)) := by
      simp only [Semiring.mul_assoc, Semiring.left_distrib, Semiring.right_distrib,
        Scalar.pull hν, Scalar.pull' hν]
    have e' : g * (ν * (X + gi * τ X * g)) = ν * (g * X + (g * gi) * τ X * g) := by
      simp only [Semiring.mul_assoc, Semiring.left_distrib, Scalar.pull hν, Scalar.pull' hν]
    rw [e, e', h1, h2]; grind
  · have e : μ * (ν * (X + gi * τ X * g)) = half * (X + gi * τ X * g) := by
      rw [← Semiring.mul_assoc, hμ.central ν, hνμ]
    have e2 : half * (X - gi * τ X * g) + half * (X + gi * τ X * g) = (half * (1 + 1)) * X := by
      simp only [Semiring.mul_assoc, Ring.sub_eq_add_neg, Semiring.left_distrib,
        Semiring.right_distrib, Ring.mul_neg, Semiring.one_mul]
      grind
    rw [e, e2, hhh]; grind

end Born
