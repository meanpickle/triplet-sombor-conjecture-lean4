/-
  TripletSombor/NNReal.lean
  Self-contained, axiom-free construction of the nonnegative real numbers ℝ≥0
  via open upper Dedekind cuts of positive rationals, equipped with addition,
  multiplication, linear order, natural/rational embeddings, and exact square
  roots (`sqrt x * sqrt x = x`).
-/

namespace TripletSombor

/-- Positive rational numbers represented as pairs `num / den` with `0 < num` and `0 < den`. -/
structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den

namespace PosRat

def le (a b : PosRat) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosRat) : Prop := a.num * b.den < b.num * a.den

instance : LE PosRat := ⟨le⟩
instance : LT PosRat := ⟨lt⟩

theorem le_def (a b : PosRat) : (a ≤ b) ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl
theorem lt_def (a b : PosRat) : (a < b) ↔ a.num * b.den < b.num * a.den := Iff.rfl

theorem le_refl (a : PosRat) : a ≤ a := Nat.le_refl _
theorem le_of_lt {a b : PosRat} (h : a < b) : a ≤ b := Nat.le_of_lt h

theorem not_le {a b : PosRat} : ¬ (a ≤ b) ↔ b < a := by
  rw [le_def, lt_def]; omega

theorem not_lt {a b : PosRat} : ¬ (a < b) ↔ b ≤ a := by
  rw [le_def, lt_def]; omega

theorem le_total (a b : PosRat) : a ≤ b ∨ b ≤ a := by
  rw [le_def, le_def]; omega

theorem lt_irrefl (a : PosRat) : ¬ (a < a) := by
  rw [lt_def]; omega

theorem le_trans {a b c : PosRat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [le_def] at h1 h2 ⊢
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have h3 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by grind
  exact Nat.le_of_mul_le_mul_right h3 b.den_pos

theorem lt_of_lt_of_le {a b c : PosRat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_def] at h1 ⊢; rw [le_def] at h2
  have m1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.den_pos
  have m2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by grind
  exact Nat.lt_of_mul_lt_mul_right h3

theorem lt_of_le_of_lt {a b c : PosRat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [le_def] at h1; rw [lt_def] at h2 ⊢
  have m1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have m2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.den_pos
  have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by grind
  exact Nat.lt_of_mul_lt_mul_right h3

theorem lt_trans {a b c : PosRat} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

def add (a b : PosRat) : PosRat where
  num := a.num * b.den + b.num * a.den
  den := a.den * b.den
  num_pos := by have := Nat.mul_pos a.num_pos b.den_pos; omega
  den_pos := Nat.mul_pos a.den_pos b.den_pos

def mul (a b : PosRat) : PosRat where
  num := a.num * b.num
  den := a.den * b.den
  num_pos := Nat.mul_pos a.num_pos b.num_pos
  den_pos := Nat.mul_pos a.den_pos b.den_pos

instance : Add PosRat := ⟨add⟩
instance : Mul PosRat := ⟨mul⟩

@[simp] theorem add_num (a b : PosRat) : (a + b).num = a.num * b.den + b.num * a.den := rfl
@[simp] theorem add_den (a b : PosRat) : (a + b).den = a.den * b.den := rfl
@[simp] theorem mul_num (a b : PosRat) : (a * b).num = a.num * b.num := rfl
@[simp] theorem mul_den (a b : PosRat) : (a * b).den = a.den * b.den := rfl

def ofPosNat (n : Nat) (hn : 0 < n) : PosRat := ⟨n, 1, hn, by omega⟩

@[simp] theorem ofPosNat_num (n : Nat) (hn : 0 < n) : (ofPosNat n hn).num = n := rfl
@[simp] theorem ofPosNat_den (n : Nat) (hn : 0 < n) : (ofPosNat n hn).den = 1 := rfl

def scaleNat (k : Nat) (hk : 0 < k) (a : PosRat) : PosRat where
  num := k * a.num
  den := a.den
  num_pos := Nat.mul_pos hk a.num_pos
  den_pos := a.den_pos

@[simp] theorem scaleNat_num (k : Nat) (hk : 0 < k) (a : PosRat) :
    (scaleNat k hk a).num = k * a.num := rfl
@[simp] theorem scaleNat_den (k : Nat) (hk : 0 < k) (a : PosRat) :
    (scaleNat k hk a).den = a.den := rfl

def half (a : PosRat) : PosRat where
  num := a.num
  den := 2 * a.den
  num_pos := a.num_pos
  den_pos := by have := a.den_pos; omega

@[simp] theorem half_num (a : PosRat) : (half a).num = a.num := rfl
@[simp] theorem half_den (a : PosRat) : (half a).den = 2 * a.den := rfl

theorem half_lt (a : PosRat) : half a < a := by
  rw [lt_def]; simp
  have : 0 < a.num * a.den := Nat.mul_pos a.num_pos a.den_pos
  grind

theorem half_add_half_le (a : PosRat) : half a + half a ≤ a := by
  rw [le_def]; simp; grind

theorem le_half_add_half (a : PosRat) : a ≤ half a + half a := by
  rw [le_def]; simp; grind

theorem lt_add_right (a b : PosRat) : a < a + b := by
  rw [lt_def]; simp
  have : 0 < b.num * a.den * a.den :=
    Nat.mul_pos (Nat.mul_pos b.num_pos a.den_pos) a.den_pos
  grind

theorem add_comm_le (a b : PosRat) : a + b ≤ b + a := by
  rw [le_def]; simp; grind

theorem add_assoc_le (a b c : PosRat) : (a + b) + c ≤ a + (b + c) := by
  rw [le_def]; simp; grind

theorem add_assoc_ge (a b c : PosRat) : a + (b + c) ≤ (a + b) + c := by
  rw [le_def]; simp; grind

theorem add_lt_add {a b c d : PosRat} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  rw [lt_def] at h1 h2 ⊢; simp
  have m1 : a.num * b.den * (c.den * d.den) < b.num * a.den * (c.den * d.den) :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos c.den_pos d.den_pos)
  have m2 : c.num * d.den * (a.den * b.den) < d.num * c.den * (a.den * b.den) :=
    Nat.mul_lt_mul_of_pos_right h2 (Nat.mul_pos a.den_pos b.den_pos)
  grind

theorem add_lt_add_left {b c : PosRat} (a : PosRat) (h : b < c) : a + b < a + c := by
  rw [lt_def] at h ⊢; simp
  have m := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos a.den_pos a.den_pos)
  grind

theorem add_lt_add_right {a b : PosRat} (h : a < b) (c : PosRat) : a + c < b + c := by
  rw [lt_def] at h ⊢; simp
  have m := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos c.den_pos c.den_pos)
  grind

theorem add_le_add {a b c d : PosRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [le_def] at h1 h2 ⊢; simp
  have m1 : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Nat.mul_le_mul_right (c.den * d.den) h1
  have m2 : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Nat.mul_le_mul_right (a.den * b.den) h2
  grind

theorem mul_comm_le (a b : PosRat) : a * b ≤ b * a := by
  rw [le_def]; simp; grind

theorem mul_assoc_le (a b c : PosRat) : (a * b) * c ≤ a * (b * c) := by
  rw [le_def]; simp; grind

theorem mul_assoc_ge (a b c : PosRat) : a * (b * c) ≤ (a * b) * c := by
  rw [le_def]; simp; grind

theorem mul_lt_mul {a b c d : PosRat} (h1 : a < b) (h2 : c < d) : a * c < b * d := by
  rw [lt_def] at h1 h2 ⊢; simp
  have m1 : (a.num * b.den) * (c.num * d.den) < (b.num * a.den) * (c.num * d.den) :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos c.num_pos d.den_pos)
  have m2 : (b.num * a.den) * (c.num * d.den) < (b.num * a.den) * (d.num * c.den) :=
    Nat.mul_lt_mul_of_pos_left h2 (Nat.mul_pos b.num_pos a.den_pos)
  have h3 := Nat.lt_trans m1 m2
  grind

theorem mul_le_mul {a b c d : PosRat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  rw [le_def] at h1 h2 ⊢; simp
  have m1 : (a.num * b.den) * (c.num * d.den) ≤ (b.num * a.den) * (c.num * d.den) :=
    Nat.mul_le_mul_right _ h1
  have m2 : (b.num * a.den) * (c.num * d.den) ≤ (b.num * a.den) * (d.num * c.den) :=
    Nat.mul_le_mul_left _ h2
  have h3 := Nat.le_trans m1 m2
  grind

theorem left_distrib_le (a b c : PosRat) : a * (b + c) ≤ a * b + a * c := by
  rw [le_def]; simp; grind

theorem left_distrib_ge (a b c : PosRat) : a * b + a * c ≤ a * (b + c) := by
  rw [le_def]; simp; grind

def sub (b a : PosRat) (h : a < b) : PosRat where
  num := b.num * a.den - a.num * b.den
  den := b.den * a.den
  num_pos := by rw [lt_def] at h; omega
  den_pos := Nat.mul_pos b.den_pos a.den_pos

@[simp] theorem sub_num (b a : PosRat) (h : a < b) :
    (sub b a h).num = b.num * a.den - a.num * b.den := rfl
@[simp] theorem sub_den (b a : PosRat) (h : a < b) :
    (sub b a h).den = b.den * a.den := rfl

theorem add_sub_le (b a : PosRat) (h : a < b) : a + sub b a h ≤ b := by
  rw [lt_def] at h; rw [le_def]; simp
  have hsub := Nat.sub_mul (b.num * a.den) (a.num * b.den) a.den
  have hle : a.num * b.den * a.den ≤ b.num * a.den * a.den :=
    Nat.mul_le_mul_right a.den (Nat.le_of_lt h)
  grind

def div (b a : PosRat) : PosRat where
  num := b.num * a.den
  den := b.den * a.num
  num_pos := Nat.mul_pos b.num_pos a.den_pos
  den_pos := Nat.mul_pos b.den_pos a.num_pos

@[simp] theorem div_num (b a : PosRat) : (div b a).num = b.num * a.den := rfl
@[simp] theorem div_den (b a : PosRat) : (div b a).den = b.den * a.num := rfl

theorem mul_div_le (b a : PosRat) : a * div b a ≤ b := by
  rw [le_def]; simp; grind

theorem midpoint_left {a b : PosRat} (h : a < b) : a < half (a + b) := by
  rw [lt_def] at h ⊢; simp
  have m := Nat.mul_lt_mul_of_pos_right h a.den_pos
  grind

theorem midpoint_right {a b : PosRat} (h : a < b) : half (a + b) < b := by
  rw [lt_def] at h ⊢; simp
  have m := Nat.mul_lt_mul_of_pos_right h b.den_pos
  grind

/-- Density of rational squares: between any `s < r` lies `q * q`. -/
theorem exists_sq_between {s r : PosRat} (h : s < r) :
    ∃ q : PosRat, s ≤ q * q ∧ q * q ≤ r := by
  rw [lt_def] at h
  let A := s.num * r.den
  let B := r.num * s.den
  let M := s.den * r.den
  have hA : 0 < A := Nat.mul_pos s.num_pos r.den_pos
  have hM : 0 < M := Nat.mul_pos s.den_pos r.den_pos
  have hAB : A + 1 ≤ B := h
  let D := 2 * A * M + 2
  have hD : 0 < D := by omega
  let N := A * M * (D * D)
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos hA hM) (Nat.mul_pos hD hD)
  let bnd := A * M * D
  have hbndPos : 0 < bnd := Nat.mul_pos (Nat.mul_pos hA hM) hD
  have hbndSq : N ≤ bnd * bnd := by
    have hAM : 1 ≤ A * M := Nat.mul_pos hA hM
    have heq : bnd * bnd = (A * M) * N := by dsimp [bnd, N]; grind
    rw [heq]
    have h1 := Nat.mul_le_mul_right N hAM
    omega
  have hk_ex : ∃ k : Nat, 0 < k ∧ N ≤ k * k ∧ (k - 1) * (k - 1) < N := by
    suffices ∀ m : Nat, 0 < m → N ≤ m * m →
        ∃ k : Nat, 0 < k ∧ N ≤ k * k ∧ (k - 1) * (k - 1) < N from
      this bnd hbndPos hbndSq
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hm
      cases m with
      | zero => exact ⟨1, by omega, hm, by simpa using hNpos⟩
      | succ m' =>
        by_cases hprev : N ≤ (m' + 1) * (m' + 1)
        · exact ih (by omega) hprev
        · refine ⟨m' + 2, by omega, hm, ?_⟩
          have hsub : m' + 2 - 1 = m' + 1 := by omega
          rw [hsub]; omega
  rcases hk_ex with ⟨k, hkpos, hk_lo, hk_prev⟩
  let q : PosRat := ⟨k, M * D, hkpos, Nat.mul_pos hM hD⟩
  refine ⟨q, ?_, ?_⟩
  · rw [le_def]; dsimp [q]
    have h2 : (s.num * ((M * D) * (M * D))) * r.den ≤ ((k * k) * s.den) * r.den := by
      have hm := Nat.mul_le_mul_left (s.den * r.den) hk_lo
      dsimp [N, A, M] at hm ⊢
      grind
    exact Nat.le_of_mul_le_mul_right h2 r.den_pos
  · rw [le_def]; dsimp [q]
    have hkm1_lt : k - 1 < bnd := Classical.byContradiction fun hge => by
      have hge' : bnd ≤ k - 1 := by omega
      have hsq : bnd * bnd ≤ (k - 1) * (k - 1) := Nat.mul_le_mul hge' hge'
      omega
    have hksq : k * k ≤ N + 2 * bnd := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have h1 : k * k = (k - 1) * (k - 1) + 2 * (k - 1) + 1 := by grind
      omega
    have h2bnd : 2 * bnd < M * (D * D) := by
      have h2A : 2 * A < D := by
        have hAM : A ≤ A * M := by
          have := Nat.mul_le_mul_left A (by omega : 1 ≤ M)
          simpa using this
        have h2AM : 2 * A ≤ 2 * (A * M) := Nat.mul_le_mul_left 2 hAM
        have hassoc : 2 * A * M = 2 * (A * M) := Nat.mul_assoc 2 A M
        dsimp [D]; omega
      have hm := Nat.mul_lt_mul_of_pos_right h2A (Nat.mul_pos hM hD)
      dsimp [bnd]; grind
    have hk_ub : k * k ≤ B * M * (D * D) := by
      have hBM : A * M + M ≤ B * M := by
        have := Nat.mul_le_mul_right M hAB; grind
      have hBMD : N + M * (D * D) ≤ B * M * (D * D) := by
        dsimp [N]
        have := Nat.mul_le_mul_right (D * D) hBM; grind
      omega
    have h3 : ((k * k) * r.den) * s.den ≤ (r.num * ((M * D) * (M * D))) * s.den := by
      have hm := Nat.mul_le_mul_right (r.den * s.den) hk_ub
      dsimp [B, M] at hm ⊢
      grind
    exact Nat.le_of_mul_le_mul_right h3 s.den_pos

/-- Given `s < q * q`, find `q' < q` with `s ≤ q' * q'`. -/
theorem exists_lt_sq_ge {s q : PosRat} (h : s < q * q) :
    ∃ q' : PosRat, q' < q ∧ s ≤ q' * q' := by
  have hmid1 : s < half (s + q * q) := midpoint_left h
  have hmid2 : half (s + q * q) < q * q := midpoint_right h
  rcases exists_sq_between hmid1 with ⟨q', hlo, hhi⟩
  have hsq : q' * q' < q * q := lt_of_le_of_lt hhi hmid2
  have hq' : q' < q := Classical.byContradiction fun hge => by
    rw [not_lt] at hge
    exact lt_irrefl _ (lt_of_lt_of_le hsq (mul_le_mul hge hge))
  exact ⟨q', hq', hlo⟩

end PosRat

/-- Nonnegative real numbers ℝ≥0 modeled as open upper Dedekind cuts of `PosRat`.
    `U r` represents `x < r`. -/
structure NNReal where
  U : PosRat → Prop
  nonempty : ∃ r, U r
  upward : ∀ {r₁ r₂}, U r₁ → r₁ ≤ r₂ → U r₂
  isOpen : ∀ {r}, U r → ∃ r', r' < r ∧ U r'

namespace NNReal

@[ext]
theorem ext {x y : NNReal} (h : ∀ r, x.U r ↔ y.U r) : x = y := by
  cases x; cases y; simp only [mk.injEq]
  funext r; exact propext (h r)

def le (x y : NNReal) : Prop := ∀ r, y.U r → x.U r
def lt (x y : NNReal) : Prop := x.le y ∧ ¬ y.le x

instance : LE NNReal := ⟨le⟩
instance : LT NNReal := ⟨lt⟩

theorem le_def (x y : NNReal) : (x ≤ y) ↔ ∀ r, y.U r → x.U r := Iff.rfl
theorem lt_def (x y : NNReal) : (x < y) ↔ (x ≤ y ∧ ¬ y ≤ x) := Iff.rfl

theorem le_refl (x : NNReal) : x ≤ x := fun _ h => h
theorem le_trans {x y z : NNReal} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  fun r hr => h1 r (h2 r hr)

theorem le_antisymm {x y : NNReal} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  ext fun r => ⟨h2 r, h1 r⟩

theorem le_total (x y : NNReal) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · refine Or.inr fun r hr => ?_
    have hex : ∃ r₀, y.U r₀ ∧ ¬ x.U r₀ := Classical.byContradiction fun hall =>
      h fun r₀ hy₀ => Classical.byContradiction fun hx₀ => hall ⟨r₀, hy₀, hx₀⟩
    rcases hex with ⟨r₀, hy₀, hx₀⟩
    rcases PosRat.le_total r r₀ with hle | hge
    · exfalso; exact hx₀ (x.upward hr hle)
    · exact y.upward hy₀ hge

theorem lt_iff_exists {x y : NNReal} : (x < y) ↔ ∃ r, x.U r ∧ ¬ y.U r := by
  constructor
  · rintro ⟨_, hny⟩
    exact Classical.byContradiction fun hall =>
      hny fun r hxr => Classical.byContradiction fun hyr => hall ⟨r, hxr, hyr⟩
  · rintro ⟨r₀, hx₀, hy₀⟩
    refine ⟨?_, fun hyx => hy₀ (hyx r₀ hx₀)⟩
    intro r hyr
    rcases PosRat.le_total r r₀ with hle | hge
    · exfalso; exact hy₀ (y.upward hyr hle)
    · exact x.upward hx₀ hge

theorem not_le {x y : NNReal} : ¬ (x ≤ y) ↔ y < x := by
  rw [lt_iff_exists]
  constructor
  · intro h
    exact Classical.byContradiction fun hall =>
      h fun r hyr => Classical.byContradiction fun hxr => hall ⟨r, hyr, hxr⟩
  · rintro ⟨r, hyr, hxr⟩ hxy
    exact hxr (hxy r hyr)

theorem not_lt {x y : NNReal} : ¬ (x < y) ↔ y ≤ x := by
  constructor
  · intro h
    rcases le_total x y with hxy | hyx
    · exact Classical.byContradiction fun hyx' => h ⟨hxy, hyx'⟩
    · exact hyx
  · rintro hyx ⟨_, hnyx⟩; exact hnyx hyx

theorem le_of_lt {x y : NNReal} (h : x < y) : x ≤ y := h.1
theorem lt_irrefl (x : NNReal) : ¬ (x < x) := fun ⟨_, h⟩ => h (le_refl x)

theorem lt_of_lt_of_le {x y z : NNReal} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨le_trans h1.1 h2, fun hzx => h1.2 (le_trans h2 hzx)⟩

theorem lt_of_le_of_lt {x y z : NNReal} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨le_trans h1 h2.1, fun hzx => h2.2 (le_trans hzx h1)⟩

theorem lt_trans {x y z : NNReal} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

/-- Zero in ℝ≥0 (`U r = True`). -/
def zero : NNReal where
  U := fun _ => True
  nonempty := ⟨⟨1, 1, by omega, by omega⟩, trivial⟩
  upward := fun _ _ => trivial
  isOpen := fun {_} _ => ⟨PosRat.half _, PosRat.half_lt _, trivial⟩

theorem zero_le (x : NNReal) : zero ≤ x := fun _ _ => trivial

/-- Embedding of `PosRat` into `NNReal`. -/
def ofPosRat (q : PosRat) : NNReal where
  U := fun r => q < r
  nonempty := ⟨q + q, PosRat.lt_add_right q q⟩
  upward := fun h1 h2 => PosRat.lt_of_lt_of_le h1 h2
  isOpen := fun {r} hqr =>
    ⟨PosRat.half (q + r), PosRat.midpoint_right hqr, PosRat.midpoint_left hqr⟩

@[simp] theorem ofPosRat_U (q r : PosRat) : (ofPosRat q).U r ↔ q < r := Iff.rfl

/-- Embedding of `Nat` into `NNReal`. -/
def ofNat (n : Nat) : NNReal :=
  match n with
  | 0 => zero
  | k + 1 => ofPosRat (PosRat.ofPosNat (k + 1) (by omega))

instance (n : Nat) : OfNat NNReal n := ⟨ofNat n⟩

theorem ofNat_pos_eq (n : Nat) (hn : 0 < n) :
    ofNat n = ofPosRat (PosRat.ofPosNat n hn) := by
  cases n with
  | zero => omega
  | succ k => rfl

theorem zero_lt_ofPosRat (q : PosRat) : zero < ofPosRat q := by
  rw [lt_iff_exists]
  exact ⟨q, trivial, PosRat.lt_irrefl q⟩

/-- Addition of nonnegative reals. -/
def add (x y : NNReal) : NNReal where
  U := fun r => ∃ r₁ r₂, x.U r₁ ∧ y.U r₂ ∧ r₁ + r₂ ≤ r
  nonempty := by
    rcases x.nonempty with ⟨r₁, h1⟩
    rcases y.nonempty with ⟨r₂, h2⟩
    exact ⟨r₁ + r₂, r₁, r₂, h1, h2, PosRat.le_refl _⟩
  upward := by
    rintro r r' ⟨r₁, r₂, h1, h2, hle⟩ hrr'
    exact ⟨r₁, r₂, h1, h2, PosRat.le_trans hle hrr'⟩
  isOpen := by
    rintro r ⟨r₁, r₂, h1, h2, hle⟩
    rcases x.isOpen h1 with ⟨r₁', hl1, hu1⟩
    rcases y.isOpen h2 with ⟨r₂', hl2, hu2⟩
    exact ⟨r₁' + r₂', PosRat.lt_of_lt_of_le (PosRat.add_lt_add hl1 hl2) hle,
           r₁', r₂', hu1, hu2, PosRat.le_refl _⟩

instance : Add NNReal := ⟨add⟩

theorem add_comm (x y : NNReal) : x + y = y + x := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂, h1, h2, hle⟩
    exact ⟨r₂, r₁, h2, h1, PosRat.le_trans (PosRat.add_comm_le r₂ r₁) hle⟩
  · rintro ⟨r₂, r₁, h2, h1, hle⟩
    exact ⟨r₁, r₂, h1, h2, PosRat.le_trans (PosRat.add_comm_le r₁ r₂) hle⟩

theorem add_assoc (x y z : NNReal) : (x + y) + z = x + (y + z) := by
  apply ext; intro r; constructor
  · rintro ⟨r₁₂, r₃, ⟨r₁, r₂, h1, h2, h12⟩, h3, hle⟩
    refine ⟨r₁, r₂ + r₃, h1, ⟨r₂, r₃, h2, h3, PosRat.le_refl _⟩, ?_⟩
    exact PosRat.le_trans (PosRat.add_assoc_ge r₁ r₂ r₃)
      (PosRat.le_trans (PosRat.add_le_add h12 (PosRat.le_refl r₃)) hle)
  · rintro ⟨r₁, r₂₃, h1, ⟨r₂, r₃, h2, h3, h23⟩, hle⟩
    refine ⟨r₁ + r₂, r₃, ⟨r₁, r₂, h1, h2, PosRat.le_refl _⟩, h3, ?_⟩
    exact PosRat.le_trans (PosRat.add_assoc_le r₁ r₂ r₃)
      (PosRat.le_trans (PosRat.add_le_add (PosRat.le_refl r₁) h23) hle)

theorem zero_add (x : NNReal) : zero + x = x := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂, _, h2, hle⟩
    have : r₂ < r₁ + r₂ :=
      PosRat.lt_of_lt_of_le (PosRat.lt_add_right r₂ r₁) (PosRat.add_comm_le r₂ r₁)
    exact x.upward h2 (PosRat.le_trans (PosRat.le_of_lt this) hle)
  · intro hr
    rcases x.isOpen hr with ⟨r', hlt, hu'⟩
    refine ⟨PosRat.sub r r' hlt, r', trivial, hu', ?_⟩
    exact PosRat.le_trans (PosRat.add_comm_le _ r') (PosRat.add_sub_le r r' hlt)

theorem add_zero (x : NNReal) : x + zero = x := by
  rw [add_comm, zero_add]

theorem add_le_add {a b c d : NNReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rintro r ⟨r₁, r₂, hb, hd, hle⟩
  exact ⟨r₁, r₂, h1 r₁ hb, h2 r₂ hd, hle⟩

theorem ofPosRat_add (p q : PosRat) : ofPosRat p + ofPosRat q = ofPosRat (p + q) := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂, h1, h2, hle⟩
    exact PosRat.lt_of_lt_of_le (PosRat.add_lt_add h1 h2) hle
  · intro hlt
    let d := PosRat.sub r (p + q) hlt
    let eps := PosRat.half d
    refine ⟨p + eps, q + eps, PosRat.lt_add_right p eps, PosRat.lt_add_right q eps, ?_⟩
    have h1 : (p + eps) + (q + eps) ≤ (p + q) + (eps + eps) := by
      rw [PosRat.le_def]; simp; grind
    have h2 : (p + q) + (eps + eps) ≤ (p + q) + d :=
      PosRat.add_le_add (PosRat.le_refl _) (PosRat.half_add_half_le d)
    exact PosRat.le_trans h1 (PosRat.le_trans h2 (PosRat.add_sub_le r (p + q) hlt))

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  cases m with
  | zero => simp [ofNat, zero_add]
  | succ m' =>
    cases n with
    | zero => simp [ofNat, add_zero]
    | succ n' =>
      rw [ofNat_pos_eq ((m' + 1) + (n' + 1)) (by omega)]
      dsimp [ofNat]
      rw [ofPosRat_add]
      apply ext; intro r
      simp [PosRat.lt_def]

/-- Gap separation: if `x₁ < x₂`, there is `δ : PosRat` with `x₁ + ofPosRat δ ≤ x₂`. -/
theorem exists_add_ofPosRat_le {x₁ x₂ : NNReal} (h : x₁ < x₂) :
    ∃ δ : PosRat, x₁ + ofPosRat δ ≤ x₂ := by
  rw [lt_iff_exists] at h
  rcases h with ⟨r₀, hx₁, hx₂⟩
  rcases x₁.isOpen hx₁ with ⟨r₁, hlt, hu₁⟩
  let d := PosRat.sub r₀ r₁ hlt
  let δ := PosRat.half d
  refine ⟨δ, fun a ha => ?_⟩
  have hr₀a : r₀ < a := Classical.byContradiction fun hle => by
    rw [PosRat.not_lt] at hle
    exact hx₂ (x₂.upward ha hle)
  let δ3 := δ + PosRat.half δ
  have hδ_lt : δ < δ3 := PosRat.lt_add_right δ (PosRat.half δ)
  have hδ3_lt_d : δ3 < d :=
    PosRat.lt_of_lt_of_le (PosRat.add_lt_add_left δ (PosRat.half_lt δ))
      (PosRat.half_add_half_le d)
  have hr₁δ3 : r₁ + δ3 < a := by
    have h1 : r₁ + δ3 < r₁ + d := PosRat.add_lt_add_left r₁ hδ3_lt_d
    have h2 : r₁ + d ≤ r₀ := PosRat.add_sub_le r₀ r₁ hlt
    exact PosRat.lt_trans (PosRat.lt_of_lt_of_le h1 h2) hr₀a
  have hδ3a : δ3 < a := by
    have : δ3 < r₁ + δ3 :=
      PosRat.lt_of_lt_of_le (PosRat.lt_add_right δ3 r₁) (PosRat.add_comm_le δ3 r₁)
    exact PosRat.lt_trans this hr₁δ3
  let q₁ := PosRat.sub a δ3 hδ3a
  have hq₁ : r₁ < q₁ := by
    rw [PosRat.lt_def] at hr₁δ3 ⊢
    simp [q₁] at hr₁δ3 ⊢
    have hsub := Nat.sub_mul (a.num * δ3.den) (δ3.num * a.den) r₁.den
    grind
  refine ⟨q₁, δ3, x₁.upward hu₁ (PosRat.le_of_lt hq₁), hδ_lt, ?_⟩
  exact PosRat.le_trans (PosRat.add_comm_le q₁ δ3) (PosRat.add_sub_le a δ3 hδ3a)

/-- Strict positivity `x < x + ofPosRat δ` via Archimedean minimal multiple. -/
theorem lt_add_ofPosRat (x : NNReal) (δ : PosRat) : x < x + ofPosRat δ := by
  rw [lt_iff_exists]
  let ε := PosRat.half δ
  have hεδ : ε < δ := PosRat.half_lt δ
  by_cases h1 : x.U ε
  · refine ⟨ε, h1, ?_⟩
    rintro ⟨r₁, r₂, _, hr₂, hle⟩
    have hlt : ε < r₁ + r₂ :=
      PosRat.lt_trans hεδ (PosRat.lt_trans hr₂
        (PosRat.lt_of_lt_of_le (PosRat.lt_add_right r₂ r₁) (PosRat.add_comm_le r₂ r₁)))
    exact PosRat.lt_irrefl _ (PosRat.lt_of_lt_of_le hlt hle)
  · rcases x.nonempty with ⟨s, hs⟩
    let K := s.num * ε.den + 1
    have hKpos : 0 < K := by omega
    have hsK : s ≤ PosRat.scaleNat K hKpos ε := by
      rw [PosRat.le_def]; simp
      have : 1 ≤ ε.num * s.den := Nat.mul_pos ε.num_pos s.den_pos
      have hm := Nat.mul_le_mul_left K this
      dsimp [K] at hm ⊢; grind
    have hUK : x.U (PosRat.scaleNat K hKpos ε) := x.upward hs hsK
    have hmin : ∃ (k : Nat) (hk : 0 < k),
        x.U (PosRat.scaleNat k hk ε) ∧
        ∀ (j : Nat) (hj : 0 < j), j < k → ¬ x.U (PosRat.scaleNat j hj ε) := by
      suffices ∀ m : Nat, (hm : 0 < m) → x.U (PosRat.scaleNat m hm ε) →
          ∃ (k : Nat) (hk : 0 < k),
            x.U (PosRat.scaleNat k hk ε) ∧
            ∀ (j : Nat) (hj : 0 < j), j < k → ¬ x.U (PosRat.scaleNat j hj ε) from
        this K hKpos hUK
      intro m
      induction m with
      | zero => intro h0; omega
      | succ m ih =>
        intro hm hum
        cases m with
        | zero => exact ⟨1, hm, hum, fun j hj hlt => by omega⟩
        | succ m' =>
          by_cases hprev : x.U (PosRat.scaleNat (m' + 1) (by omega) ε)
          · exact ih (by omega) hprev
          · by_cases hex : ∃ (j : Nat) (hj : 0 < j), j < m' + 1 ∧ x.U (PosRat.scaleNat j hj ε)
            · rcases hex with ⟨j, hj, hjlt, huj⟩
              have hup : PosRat.scaleNat j hj ε ≤ PosRat.scaleNat (m' + 1) (by omega) ε := by
                rw [PosRat.le_def]; simp
                have hjm : j ≤ m' + 1 := by omega
                have := Nat.mul_le_mul_right (ε.num * ε.den) hjm
                grind
              exfalso; exact hprev (x.upward huj hup)
            · refine ⟨m' + 2, hm, hum, fun j hj hjlt => ?_⟩
              by_cases hjm : j = m' + 1
              · subst hjm; exact hprev
              · intro huj; exact hex ⟨j, hj, by omega, huj⟩
    rcases hmin with ⟨k, hk, huk, hnot⟩
    have hk2 : 2 ≤ k := Classical.byContradiction fun hlt2 => by
      have hk1 : k = 1 := by omega
      subst hk1
      have heq : PosRat.scaleNat 1 hk ε ≤ ε := by rw [PosRat.le_def]; simp
      exact h1 (x.upward huk heq)
    refine ⟨PosRat.scaleNat k hk ε, huk, ?_⟩
    rintro ⟨r₁, r₂, hr₁, hr₂, hle⟩
    have hnot_prev : ¬ x.U (PosRat.scaleNat (k - 1) (by omega) ε) :=
      hnot (k - 1) (by omega) (by omega)
    have hr₁_gt : PosRat.scaleNat (k - 1) (by omega) ε < r₁ :=
      Classical.byContradiction fun hle1 => by
        rw [PosRat.not_lt] at hle1
        exact hnot_prev (x.upward hr₁ hle1)
    have hδ_ge : ε + ε ≤ r₂ :=
      PosRat.le_trans (PosRat.half_add_half_le δ) (PosRat.le_of_lt hr₂)
    have hsum_gt : PosRat.scaleNat k hk ε < r₁ + r₂ := by
      have h1 : PosRat.scaleNat k hk ε ≤
          PosRat.scaleNat (k - 1) (by omega) ε + (ε + ε) := by
        rw [PosRat.le_def]; simp
        let m := k - 1
        have hkm : k = m + 1 := by omega
        let P := ε.num * (ε.den * (ε.den * ε.den))
        have e1 : k * ε.num * (ε.den * (ε.den * ε.den)) = (m + 1) * P := by
          rw [hkm]; dsimp [P]; grind
        have e2 : ((k - 1) * ε.num * (ε.den * ε.den) + (ε.num * ε.den + ε.num * ε.den) * ε.den) * ε.den =
            (m + 2) * P := by
          change (m * ε.num * (ε.den * ε.den) + (ε.num * ε.den + ε.num * ε.den) * ε.den) * ε.den = (m + 2) * P
          dsimp [P]; grind
        rw [e1, e2]
        exact Nat.mul_le_mul_right P (by omega)
      have h2 : PosRat.scaleNat (k - 1) (by omega) ε + (ε + ε) < r₁ + r₂ :=
        PosRat.lt_of_lt_of_le (PosRat.add_lt_add_right hr₁_gt (ε + ε))
          (PosRat.add_le_add (PosRat.le_refl r₁) hδ_ge)
      exact PosRat.lt_of_le_of_lt h1 h2
    exact PosRat.lt_irrefl _ (PosRat.lt_of_lt_of_le hsum_gt hle)

theorem add_lt_add_right {x₁ x₂ : NNReal} (h : x₁ < x₂) (y : NNReal) : x₁ + y < x₂ + y := by
  rcases exists_add_ofPosRat_le h with ⟨δ, hle⟩
  have h1 : (x₁ + y) < (x₁ + y) + ofPosRat δ := lt_add_ofPosRat (x₁ + y) δ
  have heq : (x₁ + y) + ofPosRat δ = (x₁ + ofPosRat δ) + y := by
    rw [add_assoc, add_comm y (ofPosRat δ), ← add_assoc]
  rw [heq] at h1
  exact lt_of_lt_of_le h1 (add_le_add hle (le_refl y))

theorem add_lt_add_left {y₁ y₂ : NNReal} (x : NNReal) (h : y₁ < y₂) : x + y₁ < x + y₂ := by
  rw [add_comm x y₁, add_comm x y₂]; exact add_lt_add_right h x

theorem add_lt_add {a b c d : NNReal} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left b h2)

theorem add_lt_add_of_lt_of_le {a b c d : NNReal} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (add_le_add (le_refl b) h2)

theorem add_lt_add_of_le_of_lt {a b c d : NNReal} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add h1 (le_refl c)) (add_lt_add_left b h2)

/-- Multiplication of nonnegative reals. -/
def mul (x y : NNReal) : NNReal where
  U := fun r => ∃ r₁ r₂, x.U r₁ ∧ y.U r₂ ∧ r₁ * r₂ ≤ r
  nonempty := by
    rcases x.nonempty with ⟨r₁, h1⟩
    rcases y.nonempty with ⟨r₂, h2⟩
    exact ⟨r₁ * r₂, r₁, r₂, h1, h2, PosRat.le_refl _⟩
  upward := by
    rintro r r' ⟨r₁, r₂, h1, h2, hle⟩ hrr'
    exact ⟨r₁, r₂, h1, h2, PosRat.le_trans hle hrr'⟩
  isOpen := by
    rintro r ⟨r₁, r₂, h1, h2, hle⟩
    rcases x.isOpen h1 with ⟨r₁', hl1, hu1⟩
    rcases y.isOpen h2 with ⟨r₂', hl2, hu2⟩
    exact ⟨r₁' * r₂', PosRat.lt_of_lt_of_le (PosRat.mul_lt_mul hl1 hl2) hle,
           r₁', r₂', hu1, hu2, PosRat.le_refl _⟩

instance : Mul NNReal := ⟨mul⟩

theorem mul_comm (x y : NNReal) : x * y = y * x := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂, h1, h2, hle⟩
    exact ⟨r₂, r₁, h2, h1, PosRat.le_trans (PosRat.mul_comm_le r₂ r₁) hle⟩
  · rintro ⟨r₂, r₁, h2, h1, hle⟩
    exact ⟨r₁, r₂, h1, h2, PosRat.le_trans (PosRat.mul_comm_le r₁ r₂) hle⟩

theorem mul_assoc (x y z : NNReal) : (x * y) * z = x * (y * z) := by
  apply ext; intro r; constructor
  · rintro ⟨r₁₂, r₃, ⟨r₁, r₂, h1, h2, h12⟩, h3, hle⟩
    refine ⟨r₁, r₂ * r₃, h1, ⟨r₂, r₃, h2, h3, PosRat.le_refl _⟩, ?_⟩
    exact PosRat.le_trans (PosRat.mul_assoc_ge r₁ r₂ r₃)
      (PosRat.le_trans (PosRat.mul_le_mul h12 (PosRat.le_refl r₃)) hle)
  · rintro ⟨r₁, r₂₃, h1, ⟨r₂, r₃, h2, h3, h23⟩, hle⟩
    refine ⟨r₁ * r₂, r₃, ⟨r₁, r₂, h1, h2, PosRat.le_refl _⟩, h3, ?_⟩
    exact PosRat.le_trans (PosRat.mul_assoc_le r₁ r₂ r₃)
      (PosRat.le_trans (PosRat.mul_le_mul (PosRat.le_refl r₁) h23) hle)

theorem zero_mul (x : NNReal) : zero * x = zero := by
  apply ext; intro r; constructor
  · intro _; trivial
  · intro _
    rcases x.nonempty with ⟨r₂, h2⟩
    exact ⟨PosRat.div r r₂, r₂, trivial, h2,
           PosRat.le_trans (PosRat.mul_comm_le _ r₂) (PosRat.mul_div_le r r₂)⟩

theorem mul_zero (x : NNReal) : x * zero = zero := by
  rw [mul_comm, zero_mul]

theorem mul_le_mul {a b c d : NNReal} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  rintro r ⟨r₁, r₂, hb, hd, hle⟩
  exact ⟨r₁, r₂, h1 r₁ hb, h2 r₂ hd, hle⟩

theorem left_distrib (x y z : NNReal) : x * (y + z) = x * y + x * z := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂₃, h1, ⟨r₂, r₃, h2, h3, h23⟩, hle⟩
    refine ⟨r₁ * r₂, r₁ * r₃,
            ⟨r₁, r₂, h1, h2, PosRat.le_refl _⟩,
            ⟨r₁, r₃, h1, h3, PosRat.le_refl _⟩, ?_⟩
    exact PosRat.le_trans (PosRat.left_distrib_ge r₁ r₂ r₃)
      (PosRat.le_trans (PosRat.mul_le_mul (PosRat.le_refl r₁) h23) hle)
  · rintro ⟨a, b, ⟨r₁, r₂, hx₁, hy, ha⟩, ⟨r₁', r₃, hx₁', hz, hb⟩, hle⟩
    rcases PosRat.le_total r₁ r₁' with h1 | h1'
    · refine ⟨r₁, r₂ + r₃, hx₁, ⟨r₂, r₃, hy, hz, PosRat.le_refl _⟩, ?_⟩
      have hb' : r₁ * r₃ ≤ b :=
        PosRat.le_trans (PosRat.mul_le_mul h1 (PosRat.le_refl r₃)) hb
      exact PosRat.le_trans (PosRat.left_distrib_le r₁ r₂ r₃)
        (PosRat.le_trans (PosRat.add_le_add ha hb') hle)
    · refine ⟨r₁', r₂ + r₃, hx₁', ⟨r₂, r₃, hy, hz, PosRat.le_refl _⟩, ?_⟩
      have ha' : r₁' * r₂ ≤ a :=
        PosRat.le_trans (PosRat.mul_le_mul h1' (PosRat.le_refl r₂)) ha
      exact PosRat.le_trans (PosRat.left_distrib_le r₁' r₂ r₃)
        (PosRat.le_trans (PosRat.add_le_add ha' hb) hle)

theorem right_distrib (x y z : NNReal) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem ofPosRat_mul (p q : PosRat) : ofPosRat p * ofPosRat q = ofPosRat (p * q) := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂, h1, h2, hle⟩
    exact PosRat.lt_of_lt_of_le (PosRat.mul_lt_mul h1 h2) hle
  · intro hlt
    simp only [ofPosRat_U] at hlt
    let one := PosRat.ofPosNat 1 (by omega)
    have h1 : one < PosRat.div r (p * q) := by
      rw [PosRat.lt_def] at hlt ⊢; simp [one] at hlt ⊢; grind
    have hmid1 : one < PosRat.half (one + PosRat.div r (p * q)) := PosRat.midpoint_left h1
    have hmid2 : PosRat.half (one + PosRat.div r (p * q)) < PosRat.div r (p * q) :=
      PosRat.midpoint_right h1
    rcases PosRat.exists_sq_between hmid2 with ⟨t, hmt, htr⟩
    have ht1 : one < t := Classical.byContradiction fun hle => by
      have htsq : one < t * t := PosRat.lt_of_lt_of_le hmid1 hmt
      rw [PosRat.not_lt] at hle
      have hsq : t * t ≤ one * one := PosRat.mul_le_mul hle hle
      have hone : one * one ≤ one := by rw [PosRat.le_def]; simp [one]
      exact PosRat.lt_irrefl _ (PosRat.lt_of_lt_of_le htsq (PosRat.le_trans hsq hone))
    refine ⟨p * t, q * t, ?_, ?_, ?_⟩
    · simp only [ofPosRat_U]
      rw [PosRat.lt_def] at ht1 ⊢; simp [one] at ht1 ⊢
      have m := Nat.mul_lt_mul_of_pos_left ht1 (Nat.mul_pos p.num_pos p.den_pos)
      grind
    · simp only [ofPosRat_U]
      rw [PosRat.lt_def] at ht1 ⊢; simp [one] at ht1 ⊢
      have m := Nat.mul_lt_mul_of_pos_left ht1 (Nat.mul_pos q.num_pos q.den_pos)
      grind
    · rw [PosRat.le_def] at htr ⊢; simp at htr ⊢
      have e1 : ((p.num * t.num) * (q.num * t.num)) * r.den =
          (t.num * t.num) * (r.den * (p.num * q.num)) := by grind
      have e2 : r.num * ((p.den * t.den) * (q.den * t.den)) =
          (r.num * (p.den * q.den)) * (t.den * t.den) := by grind
      rw [e1, e2]; exact htr

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  cases m with
  | zero => simp [ofNat, zero_mul]
  | succ m' =>
    cases n with
    | zero => simp [ofNat, mul_zero]
    | succ n' =>
      rw [ofNat_pos_eq ((m' + 1) * (n' + 1)) (Nat.mul_pos (by omega) (by omega))]
      dsimp [ofNat]
      rw [ofPosRat_mul]
      apply ext; intro r
      simp [PosRat.lt_def]

theorem one_mul (x : NNReal) : ofNat 1 * x = x := by
  apply ext; intro r; constructor
  · rintro ⟨r₁, r₂, hr₁, hr₂, hle⟩
    dsimp [ofNat] at hr₁
    rw [ofPosRat_U, PosRat.lt_def] at hr₁; simp at hr₁
    have hlt : r₂ < r₁ * r₂ := by
      rw [PosRat.lt_def]; simp
      have m := Nat.mul_lt_mul_of_pos_right hr₁ (Nat.mul_pos r₂.num_pos r₂.den_pos)
      grind
    exact x.upward hr₂ (PosRat.le_trans (PosRat.le_of_lt hlt) hle)
  · intro hr
    rcases x.isOpen hr with ⟨r', hlt, hu'⟩
    let r₁ := PosRat.div r r'
    refine ⟨r₁, r', ?_, hu', PosRat.le_trans (PosRat.mul_comm_le r₁ r') (PosRat.mul_div_le r r')⟩
    dsimp [ofNat]; rw [ofPosRat_U, PosRat.lt_def]; simp [r₁]
    rw [PosRat.lt_def] at hlt; grind

theorem mul_one (x : NNReal) : x * ofNat 1 = x := by
  rw [mul_comm, one_mul]

theorem exists_ofPosRat_le {y : NNReal} (hy : zero < y) : ∃ η : PosRat, ofPosRat η ≤ y := by
  rw [lt_iff_exists] at hy
  rcases hy with ⟨η, _, hnot⟩
  refine ⟨η, fun r hr => Classical.byContradiction fun hle => ?_⟩
  rw [ofPosRat_U, PosRat.not_lt] at hle
  exact hnot (y.upward hr hle)

theorem mul_lt_mul_of_pos_right {x₁ x₂ y : NNReal} (h : x₁ < x₂) (hy : zero < y) :
    x₁ * y < x₂ * y := by
  rcases exists_add_ofPosRat_le h with ⟨δ, hδ⟩
  rcases exists_ofPosRat_le hy with ⟨η, hη⟩
  have h1 : x₁ * y < x₁ * y + ofPosRat (δ * η) := lt_add_ofPosRat (x₁ * y) (δ * η)
  rw [← ofPosRat_mul δ η] at h1
  have h2 : x₁ * y + ofPosRat δ * ofPosRat η ≤ x₁ * y + ofPosRat δ * y :=
    add_le_add (le_refl _) (mul_le_mul (le_refl _) hη)
  rw [← right_distrib] at h2
  have h3 : (x₁ + ofPosRat δ) * y ≤ x₂ * y := mul_le_mul hδ (le_refl y)
  exact lt_of_lt_of_le h1 (le_trans h2 h3)

theorem mul_lt_mul_of_pos_left {y₁ y₂ x : NNReal} (h : y₁ < y₂) (hx : zero < x) :
    x * y₁ < x * y₂ := by
  rw [mul_comm x y₁, mul_comm x y₂]; exact mul_lt_mul_of_pos_right h hx

theorem mul_pos {x y : NNReal} (hx : zero < x) (hy : zero < y) : zero < x * y := by
  have := mul_lt_mul_of_pos_right hx hy
  rwa [zero_mul] at this

theorem ofNat_le_iff {m n : Nat} : (ofNat m ≤ ofNat n) ↔ m ≤ n := by
  constructor
  · intro h
    exact Classical.byContradiction fun hgt => by
      cases m with
      | zero => omega
      | succ m' =>
        let q := PosRat.ofPosNat (m' + 1) (by omega)
        have hnq : (ofNat n).U q := by
          cases n with
          | zero => trivial
          | succ n' => dsimp [ofNat]; rw [ofPosRat_U, PosRat.lt_def]; simp [q]; omega
        have hmq : ¬ (ofNat (m' + 1)).U q := PosRat.lt_irrefl q
        exact hmq (h q hnq)
  · intro h r hr
    cases m with
    | zero => trivial
    | succ m' =>
      cases n with
      | zero => omega
      | succ n' =>
        dsimp [ofNat] at hr ⊢
        rw [ofPosRat_U, PosRat.lt_def] at hr ⊢; simp at hr ⊢
        have hm := Nat.mul_le_mul_right r.den h
        omega

theorem ofNat_lt_iff {m n : Nat} : (ofNat m < ofNat n) ↔ m < n := by
  rw [lt_def, ofNat_le_iff, ofNat_le_iff]; omega

theorem ofNat_inj {m n : Nat} (h : ofNat m = ofNat n) : m = n := by
  have h1 : m ≤ n := ofNat_le_iff.mp (h ▸ le_refl _)
  have h2 : n ≤ m := ofNat_le_iff.mp (h ▸ le_refl _)
  omega

theorem sq_lt_sq_iff {x y : NNReal} : (x * x < y * y) ↔ x < y := by
  constructor
  · intro h
    exact Classical.byContradiction fun hge => by
      rw [not_lt] at hge
      exact lt_irrefl _ (lt_of_lt_of_le h (mul_le_mul hge hge))
  · intro h
    have hy : zero < y := lt_of_le_of_lt (zero_le x) h
    by_cases hxz : x = zero
    · rw [hxz, zero_mul]; exact mul_pos hy hy
    · have hx : zero < x := ⟨zero_le x, fun h0 => hxz (le_antisymm h0 (zero_le x))⟩
      exact lt_trans (mul_lt_mul_of_pos_right h hx) (mul_lt_mul_of_pos_left h hy)

theorem sq_le_sq_iff {x y : NNReal} : (x * x ≤ y * y) ↔ x ≤ y := by
  rw [← not_lt (x := y * y), sq_lt_sq_iff, not_lt]

/-- Exact Dedekind square root on ℝ≥0: `(sqrt x).U q ↔ x.U (q * q)`. -/
def sqrt (x : NNReal) : NNReal where
  U := fun q => x.U (q * q)
  nonempty := by
    rcases x.nonempty with ⟨r, hr⟩
    let q := r + PosRat.ofPosNat 1 (by omega)
    refine ⟨q, x.upward hr ?_⟩
    rw [PosRat.le_def]; simp [q]
    have : 0 < r.den := r.den_pos
    grind
  upward := fun h1 h2 => x.upward h1 (PosRat.mul_le_mul h2 h2)
  isOpen := by
    intro q hqq
    rcases x.isOpen hqq with ⟨s, hsq, hus⟩
    rcases PosRat.exists_lt_sq_ge hsq with ⟨q', hq'q, hsq'⟩
    exact ⟨q', hq'q, x.upward hus hsq'⟩

/-- Defining identity of the exact square root on ℝ≥0: `sqrt x * sqrt x = x`. -/
theorem sqrt_sq (x : NNReal) : sqrt x * sqrt x = x := by
  apply ext; intro r; constructor
  · rintro ⟨q₁, q₂, h1, h2, hle⟩
    dsimp [sqrt] at h1 h2
    rcases PosRat.le_total q₁ q₂ with h12 | h21
    · exact x.upward h1 (PosRat.le_trans (PosRat.mul_le_mul (PosRat.le_refl q₁) h12) hle)
    · exact x.upward h2 (PosRat.le_trans (PosRat.mul_le_mul h21 (PosRat.le_refl q₂)) hle)
  · intro hr
    rcases x.isOpen hr with ⟨s, hsr, hus⟩
    rcases PosRat.exists_sq_between hsr with ⟨q, hsq, hqr⟩
    have hqx : (sqrt x).U q := x.upward hus hsq
    exact ⟨q, q, hqx, hqx, hqr⟩

theorem sqrt_le_sqrt_iff {x y : NNReal} : (sqrt x ≤ sqrt y) ↔ x ≤ y := by
  rw [← sq_le_sq_iff, sqrt_sq, sqrt_sq]

theorem sqrt_lt_sqrt_iff {x y : NNReal} : (sqrt x < sqrt y) ↔ x < y := by
  rw [← sq_lt_sq_iff, sqrt_sq, sqrt_sq]

theorem sqrt_zero : sqrt zero = zero := by
  apply le_antisymm _ (zero_le _)
  rw [← sq_le_sq_iff, sqrt_sq, zero_mul]; exact le_refl zero

theorem sqrt_pos_iff {x : NNReal} : (zero < sqrt x) ↔ (zero < x) := by
  rw [← sqrt_zero, sqrt_lt_sqrt_iff, sqrt_zero]

end NNReal
end TripletSombor
