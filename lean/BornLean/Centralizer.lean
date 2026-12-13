import BornLean.Basic

/-!
# Centralizer of Born's unit inside `sp(ω)`, and the bracket calculus

* `comm_iff`        : `M J_κ = J_κ M ↔ M = [[P,-κR],[R,P]]`.
* `insp_rec_iff`    : `[[P,-κR],[R,P]] ∈ sp(ω) ↔ P ∈ so(g) ∧ R ∈ Sym_g`.
* `centralizer_iff` : the centralizer of `1⊗m_κ` in `sp(ω)` is exactly `{rec κ P R}`, `P ∈ so(g)`, `R ∈ Sym_g`.
* `rec_mul`, `rec_br`: product and Lie bracket formulas (polynomial in `κ`).
* closure of `So`/`Sym` under the bracket formulas.
-/

open Lean.Grind

/-- `grind` after normalizing multiplication by `0`, `1` and negation. -/
macro "ngrind" : tactic =>
  `(tactic| first
    | (simp only [Ring.mul_neg, Ring.neg_mul, Semiring.mul_zero, Semiring.zero_mul,
      Semiring.mul_one, Semiring.one_mul, Semiring.add_zero, AddCommMonoid.zero_add] at * <;> grind)
    | grind)

macro "cgrind " h:term : tactic =>
  `(tactic| first
    | (simp only [Ring.mul_neg, Ring.neg_mul, Semiring.mul_zero, Semiring.zero_mul,
      Semiring.mul_one, Semiring.one_mul, Semiring.add_zero, AddCommMonoid.zero_add,
        Semiring.mul_assoc, Born.Scalar.pull $h, Born.Scalar.pull' $h] at * <;> grind)
    | grind)

universe u

namespace Born

variable {B : Type u} [Ring B] [Anti B]

local notation "τ" => Anti.tau

/-- `sp(ω)` membership unfolded blockwise. -/
theorem insp_iff (g : B) (M : Blk B) :
    InSp g M ↔ (-(τ M.c * g) + g * M.c = 0 ∧ τ M.a * g + g * M.d = 0 ∧
                -(τ M.d * g) - g * M.a = 0 ∧ τ M.b * g - g * M.b = 0) := by
  unfold InSp
  rw [Blk.ext_iff]
  simp only [Om, Blk.mul_a, Blk.mul_b, Blk.mul_c, Blk.mul_d, Blk.add_a, Blk.add_b, Blk.add_c, Blk.add_d, Blk.neg_a, Blk.neg_b, Blk.neg_c, Blk.neg_d, Blk.zero_a, Blk.zero_b, Blk.zero_c, Blk.zero_d, Blk.transp_a, Blk.transp_b, Blk.transp_c, Blk.transp_d]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ngrind
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ngrind

/-- Commuting with `J_κ`. -/
theorem comm_iff {k : B} (hk : Scalar k) (M : Blk B) :
    Comm k M ↔ M = rec k M.a M.c := by
  unfold Comm Jk rec
  rw [Blk.ext_iff, Blk.ext_iff]
  simp only [Jk, rec, Blk.mul_a, Blk.mul_b, Blk.mul_c, Blk.mul_d, Blk.add_a, Blk.add_b, Blk.add_c, Blk.add_d, Blk.neg_a, Blk.neg_b, Blk.neg_c, Blk.neg_d, Blk.zero_a, Blk.zero_b, Blk.zero_c, Blk.zero_d, Blk.transp_a, Blk.transp_b, Blk.transp_c, Blk.transp_d]
  have c1 := hk.central M.a
  have c2 := hk.central M.c
  have c3 := hk.central M.d
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    repeat' apply And.intro
    all_goals cgrind hk
  · rintro ⟨h1, h2, h3⟩
    repeat' apply And.intro
    all_goals cgrind hk

/-- `rec κ P R ∈ sp(ω)` iff `P ∈ so(g)` and `R ∈ Sym_g`. -/
theorem insp_rec_iff {k : B} (hk : Scalar k) (g P R : B) :
    InSp g (rec k P R) ↔ So g P ∧ Sym g R := by
  rw [insp_iff]
  unfold rec So Sym
  simp only []
  have t : τ (-(k * R)) = -(τ R * k) := by rw [tau_neg, Anti.tau_mul, hk.fixed]
  rw [t]
  have c1 := hk.central R
  have c2 := hk.central (τ R)
  have c3 := hk.central (τ R * g)
  have c4 := hk.central (g * R)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · cgrind hk
    · cgrind hk
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · cgrind hk
    · cgrind hk
    · cgrind hk
    · have e : τ R * k * g = k * (τ R * g) := by cgrind hk
      have e2 : g * (k * R) = k * (g * R) := by cgrind hk
      cgrind hk

/-- Exact centralizer characterization: `Z_{sp(ω)}(1⊗m_κ)`. -/
theorem centralizer_iff {k : B} (hk : Scalar k) (g : B) (M : Blk B) :
    (InSp g M ∧ Comm k M) ↔ ∃ P R, M = rec k P R ∧ So g P ∧ Sym g R := by
  constructor
  · rintro ⟨h1, h2⟩
    have e := (comm_iff hk M).1 h2
    refine ⟨M.a, M.c, e, ?_⟩
    rw [e] at h1
    exact (insp_rec_iff hk g M.a M.c).1 h1
  · rintro ⟨P, R, rfl, hP, hR⟩
    refine ⟨(insp_rec_iff hk g P R).2 ⟨hP, hR⟩, ?_⟩
    rw [comm_iff hk]
    rfl

/-- Product formula. -/
theorem rec_mul {k : B} (hk : Scalar k) (P R P' R' : B) :
    rec k P R * rec k P' R' = rec k (P * P' - k * (R * R')) (P * R' + R * P') := by
  unfold rec
  rw [Blk.ext_iff]
  simp only [Jk, rec, Blk.mul_a, Blk.mul_b, Blk.mul_c, Blk.mul_d, Blk.add_a, Blk.add_b, Blk.add_c, Blk.add_d, Blk.neg_a, Blk.neg_b, Blk.neg_c, Blk.neg_d, Blk.zero_a, Blk.zero_b, Blk.zero_c, Blk.zero_d, Blk.transp_a, Blk.transp_b, Blk.transp_c, Blk.transp_d]
  have c1 := hk.central R
  have c2 := hk.central R'
  have c3 := hk.central (R * R')
  repeat' apply And.intro
  all_goals cgrind hk

/-- Lie bracket formula `[rec(P,R), rec(P',R')] = rec([P,P'] - κ[R,R'], [P,R'] + [R,P'])`. -/
theorem rec_br {k : B} (hk : Scalar k) (P R P' R' : B) :
    Blk.br (rec k P R) (rec k P' R') =
      rec k ((P * P' - P' * P) - k * (R * R' - R' * R))
            ((P * R' - R' * P) + (R * P' - P' * R)) := by
  refine Blk.ext ?_ ?_ ?_ ?_ <;>
  · simp only [Blk.br_a, Blk.br_b, Blk.br_c, Blk.br_d]
    rw [rec_mul hk, rec_mul hk]
    simp only [rec]
    grind

/-! ### Closure of `so(g)` and `Sym_g` -/

theorem so_comm {g P P' : B} (h : So g P) (h' : So g P') : So g (P * P' - P' * P) := by
  unfold So at *
  have a : τ P * g = -(g * P) := by ngrind
  have a' : τ P' * g = -(g * P') := by ngrind
  have e1 : τ (P * P') * g = g * (P' * P) := by
    rw [Anti.tau_mul]
    calc τ P' * τ P * g = τ P' * (τ P * g) := by ngrind
      _ = τ P' * (-(g * P)) := by rw [a]
      _ = -((τ P' * g) * P) := by ngrind
      _ = g * (P' * P) := by rw [a']; ngrind
  have e2 : τ (P' * P) * g = g * (P * P') := by
    rw [Anti.tau_mul]
    calc τ P * τ P' * g = τ P * (τ P' * g) := by ngrind
      _ = τ P * (-(g * P')) := by rw [a']
      _ = -((τ P * g) * P') := by ngrind
      _ = g * (P * P') := by rw [a]; ngrind
  rw [tau_sub]
  have : (τ (P * P') - τ (P' * P)) * g + g * (P * P' - P' * P)
      = τ (P * P') * g - τ (P' * P) * g + (g * (P * P') - g * (P' * P)) := by grind
  rw [this, e1, e2]; grind

theorem sym_comm_so {g R R' : B} (h : Sym g R) (h' : Sym g R') : So g (R * R' - R' * R) := by
  unfold Sym at h h'
  unfold So
  have e1 : τ (R * R') * g = g * (R' * R) := by
    rw [Anti.tau_mul]
    calc τ R' * τ R * g = τ R' * (τ R * g) := by ngrind
      _ = τ R' * (g * R) := by rw [h]
      _ = (τ R' * g) * R := by ngrind
      _ = g * (R' * R) := by rw [h']; ngrind
  have e2 : τ (R' * R) * g = g * (R * R') := by
    rw [Anti.tau_mul]
    calc τ R * τ R' * g = τ R * (τ R' * g) := by ngrind
      _ = τ R * (g * R') := by rw [h']
      _ = (τ R * g) * R' := by ngrind
      _ = g * (R * R') := by rw [h]; ngrind
  rw [tau_sub]
  have : (τ (R * R') - τ (R' * R)) * g + g * (R * R' - R' * R)
      = τ (R * R') * g - τ (R' * R) * g + (g * (R * R') - g * (R' * R)) := by grind
  rw [this, e1, e2]; grind

theorem so_sym_comm {g P R : B} (hP : So g P) (hR : Sym g R) : Sym g (P * R - R * P) := by
  unfold So at hP
  unfold Sym at hR ⊢
  have a : τ P * g = -(g * P) := by ngrind
  have e1 : τ (P * R) * g = -(g * (R * P)) := by
    rw [Anti.tau_mul]
    calc τ R * τ P * g = τ R * (τ P * g) := by ngrind
      _ = τ R * (-(g * P)) := by rw [a]
      _ = -((τ R * g) * P) := by ngrind
      _ = -(g * (R * P)) := by rw [hR]; ngrind
  have e2 : τ (R * P) * g = -(g * (P * R)) := by
    rw [Anti.tau_mul]
    calc τ P * τ R * g = τ P * (τ R * g) := by ngrind
      _ = τ P * (g * R) := by rw [hR]
      _ = (τ P * g) * R := by ngrind
      _ = -(g * (P * R)) := by rw [a]; ngrind
  rw [tau_sub]
  have : (τ (P * R) - τ (R * P)) * g = τ (P * R) * g - τ (R * P) * g := by grind
  rw [this, e1, e2]; grind

theorem so_smul {k : B} (hk : Scalar k) {g X : B} (h : So g X) : So g (k * X) := by
  unfold So at *
  rw [Anti.tau_mul, hk.fixed]
  have c1 := hk.central (τ X)
  have c2 := hk.central g
  have t1 : τ X * k * g = k * (τ X * g) := by cgrind hk
  have c3 := hk.central X
  have t2 : g * (k * X) = k * (g * X) := by cgrind hk
  rw [t1, t2]
  have : k * (τ X * g) + k * (g * X) = k * (τ X * g + g * X) := by grind
  rw [this, h]; grind

theorem so_sub {g X Y : B} (h : So g X) (h' : So g Y) : So g (X - Y) := by
  unfold So at *
  rw [tau_sub]
  have : (τ X - τ Y) * g + g * (X - Y) = (τ X * g + g * X) - (τ Y * g + g * Y) := by grind
  rw [this, h, h']; grind

theorem so_add {g X Y : B} (h : So g X) (h' : So g Y) : So g (X + Y) := by
  unfold So at *
  rw [Anti.tau_add]
  have : (τ X + τ Y) * g + g * (X + Y) = (τ X * g + g * X) + (τ Y * g + g * Y) := by grind
  rw [this, h, h']; grind

theorem sym_add {g X Y : B} (h : Sym g X) (h' : Sym g Y) : Sym g (X + Y) := by
  unfold Sym at *
  rw [Anti.tau_add]
  have : (τ X + τ Y) * g = τ X * g + τ Y * g := by grind
  rw [this, h, h']; grind

/-- The bracket of two reciprocity elements again has `So`/`Sym` components. -/
theorem rec_br_mem {k : B} (hk : Scalar k) {g P R P' R' : B}
    (hP : So g P) (hR : Sym g R) (hP' : So g P') (hR' : Sym g R') :
    So g ((P * P' - P' * P) - k * (R * R' - R' * R)) ∧
    Sym g ((P * R' - R' * P) + (R * P' - P' * R)) := by
  refine ⟨so_sub (so_comm hP hP') (so_smul hk (sym_comm_so hR hR')), ?_⟩
  have h1 := so_sym_comm hP hR'
  have h2 := so_sym_comm hP' hR
  have : (R * P' - P' * R) = -(P' * R - R * P') := by cgrind hk
  rw [this]
  -- Sym of the negation
  have hneg : Sym g (-(P' * R - R * P')) := by
    unfold Sym at *
    rw [tau_neg]; cgrind hk
  exact sym_add h1 hneg

end Born
