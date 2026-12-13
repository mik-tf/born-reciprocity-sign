import BornLean.Parabolic

/-!
# Trace form of the defining representation

For an additive `t : B → B` (stands for the matrix trace) the trace form on `r_κ` is
`tb(M) = t(M.a) + t(M.d)`.  We show `tb(rec P R * rec P' R') = 2 (t(PP') - κ t(RR'))`
and that at `κ = 0` the `Sym` part lies in the radical: the form is degenerate there.
-/

open Lean.Grind

namespace Born

universe u
variable {B : Type u} [Ring B] [Anti B]

/-- Block trace through an additive map `t`. -/
def tb (t : B → B) (M : Blk B) : B := t M.a + t M.d

theorem tb_rec_mul (t : B → B) {k : B} (hk : Scalar k)
    (hsub : ∀ x y, t (x - y) = t x - t y) (hsc : ∀ x, t (k * x) = k * t x)
    (P R P' R' : B) :
    tb t (rec k P R * rec k P' R') = (t (P * P') - k * t (R * R')) + (t (P * P') - k * t (R * R')) := by
  rw [rec_mul hk]
  simp only [tb, rec]
  rw [hsub, hsc]

/-- At `κ = 0` an element `rec 0 0 R` is in the radical of the trace form. -/
theorem tb_radical_par (t : B → B)
    (hsub : ∀ x y, t (x - y) = t x - t y) (R P' R' : B) :
    tb t (rec (0 : B) 0 R * rec (0 : B) P' R') = 0 := by
  rw [rec_mul scalar_zero]
  simp only [tb, rec]
  have h0 : t (0 : B) = 0 := by
    have := hsub 0 0
    have e : (0 : B) - 0 = 0 := by grind
    rw [e] at this
    exact this.trans (by grind)
  have e : (0 : B) * P' - 0 * (R * R') = 0 := by grind
  rw [e, h0]; grind

end Born
