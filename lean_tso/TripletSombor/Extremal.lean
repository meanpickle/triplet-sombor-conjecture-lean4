/-
  TripletSombor/Extremal.lean
  Streamlined formal resolution of Conjecture 2 of Ding, Zuo, and Jahanbani
  (MATCH Commun. Math. Comput. Chem. 98 (2027) 457–476):
    • Theorem 1 (`tso_le_completeBipartite_maxDeg`, `tso_eq_completeBipartite_maxDeg_iff`)
    • Theorem 2 (`tso_completeBipartite_le_balanced`)
    • Theorem 3 (`ding_zuo_jahanbani_conjecture_2`)
-/
import TripletSombor.Graph

namespace TripletSombor
open SimpleGraph

/-! ### 1. Reusable `NNReal` Radical and Cancellation Combinators -/

theorem mul_pos_cancel_left {c x y : NNReal} (hc : NNReal.zero < c) :
    (c * x ≤ c * y ↔ x ≤ y) ∧ (c * x < c * y ↔ x < y) ∧ (c * x = c * y ↔ x = y) := by
  have hlt : ∀ u v : NNReal, c * u < c * v ↔ u < v := fun u v =>
    ⟨fun h => Classical.byContradiction fun hge => by
        rw [NNReal.not_lt] at hge
        exact NNReal.lt_irrefl _ (NNReal.lt_of_lt_of_le h (NNReal.mul_le_mul (NNReal.le_refl c) hge)),
     fun h => NNReal.mul_lt_mul_of_pos_left h hc⟩
  have hle : ∀ u v : NNReal, c * u ≤ c * v ↔ u ≤ v := fun u v => by
    rw [← NNReal.not_lt (x := c * v), hlt v u, NNReal.not_lt]
  exact ⟨hle x y, hlt x y,
    ⟨fun heq => NNReal.le_antisymm
        ((hle x y).mp (heq ▸ NNReal.le_refl _)) ((hle y x).mp (heq ▸ NNReal.le_refl _)),
     fun heq => heq ▸ rfl⟩⟩

theorem ofNat_pos_of_pos {k : Nat} (hk : 0 < k) : NNReal.zero < NNReal.ofNat k :=
  NNReal.ofNat_lt_iff.mpr hk

theorem sq_inj {x y : NNReal} (h : x * x = y * y) : x = y :=
  NNReal.le_antisymm (NNReal.sq_le_sq_iff.mp (h ▸ NNReal.le_refl _))
    (NNReal.sq_le_sq_iff.mp (h.symm ▸ NNReal.le_refl _))

theorem mul_sq_comm (a b : NNReal) : (a * b) * (a * b) = (a * a) * (b * b) := by
  rw [NNReal.mul_assoc, ← NNReal.mul_assoc b, NNReal.mul_comm b a,
      NNReal.mul_assoc a b, ← NNReal.mul_assoc]

theorem ofNat_mul_sqrt_sq (c r : Nat) :
    (NNReal.ofNat c * NNReal.sqrt (NNReal.ofNat r)) *
    (NNReal.ofNat c * NNReal.sqrt (NNReal.ofNat r)) = NNReal.ofNat (c * c * r) := by
  rw [mul_sq_comm, NNReal.sqrt_sq, ← NNReal.ofNat_mul, ← NNReal.ofNat_mul]

theorem sqrt_mul_sqrt_sq (r1 r2 : Nat) :
    (NNReal.sqrt (NNReal.ofNat r1) * NNReal.sqrt (NNReal.ofNat r2)) *
    (NNReal.sqrt (NNReal.ofNat r1) * NNReal.sqrt (NNReal.ofNat r2)) =
    NNReal.ofNat (r1 * r2) := by
  rw [mul_sq_comm, NNReal.sqrt_sq, NNReal.sqrt_sq, ← NNReal.ofNat_mul]

theorem two_mul_sqrt_nat (m : Nat) :
    NNReal.ofNat 2 * NNReal.sqrt (NNReal.ofNat m) = NNReal.sqrt (NNReal.ofNat (4 * m)) := by
  apply sq_inj
  rw [ofNat_mul_sqrt_sq, NNReal.sqrt_sq]

/-! ### 2. Vertex Envelope `G_n(d) = d(d-1)√(d² + 2(n-d)²)` and Strict Monotonicity -/

def vertexEnv (n d : Nat) : NNReal :=
  NNReal.ofNat (d * (d - 1)) * NNReal.sqrt (NNReal.ofNat (d * d + 2 * (n - d) * (n - d)))

theorem vertexEnv_zero (n : Nat) : vertexEnv n 0 = NNReal.zero := by
  dsimp [vertexEnv]; simp [NNReal.ofNat, NNReal.zero_mul]

theorem vertexEnv_one (n : Nat) : vertexEnv n 1 = NNReal.zero := by
  dsimp [vertexEnv]; simp [NNReal.ofNat, NNReal.zero_mul]

theorem vertexEnv_pos {n d : Nat} (hd2 : 2 ≤ d) : NNReal.zero < vertexEnv n d :=
  NNReal.mul_pos (ofNat_pos_of_pos (Nat.mul_pos (by omega) (by omega : 1 ≤ d - 1)))
    (NNReal.sqrt_pos_iff.mpr (ofNat_pos_of_pos (by have := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d); omega)))

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with hz | hz
  · exact Int.mul_nonneg hz hz
  · have hm := Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z)
    have heq : (-z) * (-z) = z * z := by grind
    rwa [heq] at hm

/-- Quartic core `Q_n(d) = d²(d² + 2(n-d)²)` is strictly increasing on `0 ≤ d ≤ n`. -/
theorem Q_strictMono {n d1 d2 : Nat} (h12 : d1 < d2) (h2n : d2 ≤ n) :
    (d1 * d1) * (d1 * d1 + 2 * (n - d1) * (n - d1)) <
    (d2 * d2) * (d2 * d2 + 2 * (n - d2) * (n - d2)) := by
  let x : Int := Int.ofNat d1
  let y : Int := Int.ofNat d2
  let r1 : Int := Int.ofNat (n - d1)
  let r2 : Int := Int.ofNat (n - d2)
  let N : Int := y + r2
  let q1 : Nat := (d1 * d1) * (d1 * d1 + 2 * (n - d1) * (n - d1))
  let q2 : Nat := (d2 * d2) * (d2 * d2 + 2 * (n - d2) * (n - d2))
  suffices h_int : (q1 : Int) < (q2 : Int) by omega
  have hr1 : r1 = N - x := by dsimp [r1, r2, N, x, y]; omega
  have hq1 : (q1 : Int) = x * x * (x * x + 2 * (N - x) * (N - x)) := by
    have : (q1 : Int) = x * x * (x * x + 2 * r1 * r1) := by simp [q1, x, r1]
    rw [this, hr1]
  have hq2 : (q2 : Int) = y * y * (y * y + 2 * (N - y) * (N - y)) := by
    have : (q2 : Int) = y * y * (y * y + 2 * r2 * r2) := by simp [q2, y, r2]
    have hr2 : r2 = N - y := by dsimp [r2, N, y]; omega
    rw [this, hr2]
  let Z : Int := (x + y) * N - (x * x + x * y + y * y)
  let B : Int := 4 * (Z * Z) + 2 * ((x * x) * (x * x)) + 4 * ((x * x) * (x * y)) +
                 4 * ((x * y) * (y * y)) + 2 * ((y * y) * (y * y))
  have hid : 2 * (x + y) * ((q2 : Int) - (q1 : Int)) = (y - x) * B := by
    dsimp [B, Z]; rw [hq1, hq2]; grind
  have hx0 : 0 ≤ x := by dsimp [x]; omega
  have hy1 : 1 ≤ y := by dsimp [y]; omega
  have hxy0 : 0 ≤ x * y := Int.mul_nonneg hx0 (by omega)
  have hy2 : 1 ≤ y * y := by simpa using Int.mul_le_mul hy1 hy1 (by omega) (by omega)
  have hy4 : 1 ≤ (y * y) * (y * y) := by simpa using Int.mul_le_mul hy2 hy2 (by omega) (by omega)
  have hZ2 := int_sq_nonneg Z
  have hx4 := int_sq_nonneg (x * x)
  have hx3y := Int.mul_nonneg (int_sq_nonneg x) hxy0
  have hxy3 := Int.mul_nonneg hxy0 (int_sq_nonneg y)
  have hrhs_pos : 0 < 2 * (x + y) * ((q2 : Int) - (q1 : Int)) := by
    rw [hid]; exact Int.mul_pos (by dsimp [x, y]; omega) (by dsimp [B]; omega)
  by_cases hlt_q : (q1 : Int) < (q2 : Int)
  · exact hlt_q
  · exfalso
    have hm := Int.mul_nonneg (by omega : 0 ≤ 2 * (x + y))
      (by omega : 0 ≤ -((q2 : Int) - (q1 : Int)))
    have heq : 2 * (x + y) * (-((q2 : Int) - (q1 : Int))) =
        -(2 * (x + y) * ((q2 : Int) - (q1 : Int))) := by grind
    rw [heq] at hm; omega

theorem vertexEnv_strictMono {n d1 d2 : Nat} (h1 : 1 ≤ d1) (h12 : d1 < d2) (h2n : d2 ≤ n) :
    vertexEnv n d1 < vertexEnv n d2 := by
  by_cases hd1 : d1 = 1
  · subst hd1; rw [vertexEnv_one]; exact vertexEnv_pos (by omega)
  · let r := fun d => NNReal.ofNat d * NNReal.sqrt (NNReal.ofNat (d * d + 2 * (n - d) * (n - d)))
    have hr_lt : r d1 < r d2 := by
      rw [← NNReal.sq_lt_sq_iff]; dsimp [r]
      rw [ofNat_mul_sqrt_sq, ofNat_mul_sqrt_sq]
      exact NNReal.ofNat_lt_iff.mpr (Q_strictMono h12 h2n)
    have hr1_pos : NNReal.zero < r d1 :=
      NNReal.mul_pos (ofNat_pos_of_pos (by omega))
        (NNReal.sqrt_pos_iff.mpr (ofNat_pos_of_pos (by have := Nat.mul_pos (by omega : 0 < d1) (by omega : 0 < d1); omega)))
    have h_env : ∀ d : Nat, vertexEnv n d = NNReal.ofNat (d - 1) * r d := fun d => by
      dsimp [vertexEnv, r]; rw [← NNReal.mul_assoc, ← NNReal.ofNat_mul, Nat.mul_comm (d - 1) d]
    rw [h_env d1, h_env d2]
    exact NNReal.lt_trans
      (NNReal.mul_lt_mul_of_pos_left hr_lt (ofNat_pos_of_pos (by omega)))
      (NNReal.mul_lt_mul_of_pos_right (NNReal.ofNat_lt_iff.mpr (by omega))
        (NNReal.lt_trans hr1_pos hr_lt))

theorem vertexEnv_mono {n d1 d2 : Nat} (h12 : d1 ≤ d2) (h2n : d2 ≤ n) :
    vertexEnv n d1 ≤ vertexEnv n d2 := by
  by_cases h0 : d1 = 0
  · subst h0; rw [vertexEnv_zero]; exact NNReal.zero_le _
  · by_cases heq : d1 = d2
    · subst heq; exact NNReal.le_refl _
    · exact NNReal.le_of_lt (vertexEnv_strictMono (by omega) (by omega) h2n)

theorem vertexEnv_inj_ge_one {n d1 d2 : Nat} (h1 : 1 ≤ d1) (h2 : 1 ≤ d2)
    (h1n : d1 ≤ n) (h2n : d2 ≤ n) (heq : vertexEnv n d1 = vertexEnv n d2) : d1 = d2 := by
  by_cases hlt : d1 < d2
  · exfalso; have := vertexEnv_strictMono h1 hlt h2n; rw [heq] at this; exact NNReal.lt_irrefl _ this
  · by_cases hgt : d2 < d1
    · exfalso; have := vertexEnv_strictMono h2 hgt h1n; rw [heq] at this; exact NNReal.lt_irrefl _ this
    · omega

/-! ### 3. Theorem 1: Degree-Refined Mantel–Sombor Inequality and Uniqueness -/

theorem edge_deg_sum_le {n : Nat} (G : SimpleGraph n) (htf : G.TriangleFree)
    {u v : Fin n} (huv : G.adj u v = true) : G.deg u + G.deg v ≤ n := by
  dsimp [SimpleGraph.deg, SimpleGraph.nbrs]
  have h := filter_disjoint_length (finList n) (G.adj u) (G.adj v)
    (fun w _ huw hvw => htf u v w huv hvw huw)
  rwa [finList_length] at h

theorem two_mul_tso_le_vertexEnv_sum {n : Nat} (G : SimpleGraph n) (htf : G.TriangleFree) :
    NNReal.ofNat 2 * G.TSO ≤ listSum (finList n) (fun v => vertexEnv n (G.deg v)) := by
  rw [tso_eq_wedge_sum G htf, listSum_mul_left]
  apply listSum_le_listSum; intro v _
  have hw : listSum (orderedPairs (G.nbrs v)) (fun (u, w) => G.tripleWeight v u w) ≤
      listSum (orderedPairs (G.nbrs v)) (fun _ =>
        NNReal.sqrt (NNReal.ofNat (G.deg v * G.deg v + 2 * (n - G.deg v) * (n - G.deg v)))) := by
    apply listSum_le_listSum; rintro ⟨u, w⟩ huw
    rcases mem_orderedPairs huw with ⟨hu, hw⟩
    have huv : G.adj v u = true := (List.mem_filter.mp hu).2
    have hvw : G.adj v w = true := (List.mem_filter.mp hw).2
    have hdu : G.deg u ≤ n - G.deg v := by have := edge_deg_sum_le G htf huv; omega
    have hdw : G.deg w ≤ n - G.deg v := by have := edge_deg_sum_le G htf hvw; omega
    dsimp [SimpleGraph.tripleWeight]; rw [NNReal.sqrt_le_sqrt_iff, NNReal.ofNat_le_iff]
    have h1 := Nat.mul_le_mul hdu hdu
    have h2 := Nat.mul_le_mul hdw hdw
    have h3 : 2 * (n - G.deg v) * (n - G.deg v) =
        (n - G.deg v) * (n - G.deg v) + (n - G.deg v) * (n - G.deg v) := by grind
    omega
  have hm := NNReal.mul_le_mul (NNReal.le_refl (NNReal.ofNat 2)) hw
  rwa [listSum_const, ← NNReal.mul_assoc, ← NNReal.ofNat_mul,
       two_mul_orderedPairs_length (G.nbrs v)] at hm

def F2 (n a : Nat) : NNReal :=
  NNReal.ofNat a * vertexEnv n (n - a) + NNReal.ofNat (n - a) * vertexEnv n a

theorem two_mul_tso_completeBipartite (n a : Nat) (ha : a ≤ n) :
    NNReal.ofNat 2 * (completeBipartite n a).TSO = F2 n a := by
  let K := completeBipartite n a
  rw [tso_eq_wedge_sum K (completeBipartite_triangleFree n a), listSum_mul_left]
  have hvertex : ∀ v ∈ finList n,
      NNReal.ofNat 2 * listSum (orderedPairs (K.nbrs v)) (fun (u, w) => K.tripleWeight v u w) =
      vertexEnv n (K.deg v) := by
    intro v _
    have hc : listSum (orderedPairs (K.nbrs v)) (fun (u, w) => K.tripleWeight v u w) =
        listSum (orderedPairs (K.nbrs v)) (fun _ =>
          NNReal.sqrt (NNReal.ofNat (K.deg v * K.deg v + 2 * (n - K.deg v) * (n - K.deg v)))) := by
      apply listSum_congr; rintro ⟨u, w⟩ huw
      rcases mem_orderedPairs huw with ⟨hu, hw⟩
      have huv : K.adj v u = true := (List.mem_filter.mp hu).2
      have hvw : K.adj v w = true := (List.mem_filter.mp hw).2
      have hdv := completeBipartite_deg n a ha v
      have hdu := completeBipartite_deg n a ha u
      have hdw := completeBipartite_deg n a ha w
      dsimp [K, completeBipartite] at huv hvw
      dsimp [SimpleGraph.tripleWeight]; congr 2
      by_cases hvlt : v.val < a
      · have hult : ¬ (u.val < a) := fun h => by simp [hvlt, h] at huv
        have hwlt : ¬ (w.val < a) := fun h => by simp [hvlt, h] at hvw
        simp only [hvlt, hult, hwlt, ↓reduceIte] at hdv hdu hdw
        have hsub : n - (n - a) = a := by omega
        rw [hdv, hdu, hdw, hsub]; grind
      · have hult : u.val < a := Classical.byContradiction fun h => by simp [hvlt, h] at huv
        have hwlt : w.val < a := Classical.byContradiction fun h => by simp [hvlt, h] at hvw
        simp only [hvlt, hult, hwlt, ↓reduceIte] at hdv hdu hdw
        rw [hdv, hdu, hdw]; grind
    rw [hc, listSum_const, ← NNReal.mul_assoc, ← NNReal.ofNat_mul,
        two_mul_orderedPairs_length (K.nbrs v)]; rfl
  rw [listSum_congr hvertex,
      listSum_filter_partition (finList n) (fun v : Fin n => decide (v.val < a))]
  have hS : listSum ((finList n).filter (fun v : Fin n => decide (v.val < a)))
      (fun v => vertexEnv n (K.deg v)) = NNReal.ofNat a * vertexEnv n (n - a) := by
    rw [listSum_congr (g := fun _ => vertexEnv n (n - a)) fun v hv => by
      have hvlt : v.val < a := by simpa using (List.mem_filter.mp hv).2
      have hdv := completeBipartite_deg n a ha v; simp only [hvlt, ↓reduceIte] at hdv; rw [hdv]]
    rw [listSum_const, filter_lt_length n a ha]
  have hR : listSum ((finList n).filter (fun v : Fin n => !decide (v.val < a)))
      (fun v => vertexEnv n (K.deg v)) = NNReal.ofNat (n - a) * vertexEnv n a := by
    rw [listSum_congr (g := fun _ => vertexEnv n a) fun v hv => by
      have hvlt : ¬ (v.val < a) := by simpa using (List.mem_filter.mp hv).2
      have hdv := completeBipartite_deg n a ha v; simp only [hvlt, ↓reduceIte] at hdv; rw [hdv]]
    have hp := filter_part_length (finList n) (fun v : Fin n => decide (v.val < a))
    rw [finList_length, filter_lt_length n a ha] at hp
    have hRlen : ((finList n).filter (fun v : Fin n => !decide (v.val < a))).length = n - a := by omega
    rw [listSum_const, hRlen]
  rw [hS, hR]; rfl

theorem tso_eq_zero_of_maxDeg_le_one {n : Nat} (G : SimpleGraph n) (htf : G.TriangleFree)
    (hΔ : G.maxDeg ≤ 1) : G.TSO = NNReal.zero := by
  have h2le := two_mul_tso_le_vertexEnv_sum G htf
  have hz : listSum (finList n) (fun v => vertexEnv n (G.deg v)) = NNReal.zero :=
    listSum_zero fun v _ => by
      have : G.deg v ≤ 1 := Nat.le_trans (G.deg_le_maxDeg v) hΔ
      rcases (by omega : G.deg v = 0 ∨ G.deg v = 1) with h | h
      · rw [h]; exact vertexEnv_zero n
      · rw [h]; exact vertexEnv_one n
  rw [hz, ← NNReal.mul_zero (NNReal.ofNat 2)] at h2le
  exact NNReal.le_antisymm
    ((mul_pos_cancel_left (ofNat_pos_of_pos (by omega : 0 < 2))).1.mp h2le) (NNReal.zero_le _)

/-- **Theorem 1 (Sharp Degree-Refined Triangle-Free Bound)**:
    `TSO(G) ≤ TSO(K_{Δ(G), n - Δ(G)})` for every triangle-free graph `G` of order `n ≥ 1`. -/
theorem tso_le_completeBipartite_maxDeg {n : Nat} (G : SimpleGraph n) (hn : 0 < n)
    (htf : G.TriangleFree) : G.TSO ≤ (completeBipartite n G.maxDeg).TSO := by
  rcases G.exists_maxDeg_vertex hn with ⟨vStar, hvStar⟩
  have hΔ_le : G.maxDeg ≤ n := Nat.le_of_lt (hvStar ▸ G.deg_lt_order vStar)
  rw [← (mul_pos_cancel_left (ofNat_pos_of_pos (by omega : 0 < 2))).1,
      two_mul_tso_completeBipartite n G.maxDeg hΔ_le]
  apply NNReal.le_trans (two_mul_tso_le_vertexEnv_sum G htf)
  rw [listSum_filter_partition (finList n) (G.adj vStar)]
  have hp := filter_part_length (finList n) (G.adj vStar)
  rw [finList_length] at hp
  have hR_len : ((finList n).filter (fun u => !G.adj vStar u)).length = n - G.maxDeg := by
    change G.deg vStar + _ = n at hp; omega
  have hS_le : listSum ((finList n).filter (G.adj vStar)) (fun u => vertexEnv n (G.deg u)) ≤
      NNReal.ofNat G.maxDeg * vertexEnv n (n - G.maxDeg) := by
    rw [← show ((finList n).filter (G.adj vStar)).length = G.maxDeg from hvStar, ← listSum_const]
    exact listSum_le_listSum fun u hu => vertexEnv_mono
      (by have huv : G.adj vStar u = true := (List.mem_filter.mp hu).2
          have := edge_deg_sum_le G htf huv; omega) (by omega)
  have hR_le : listSum ((finList n).filter (fun u => !G.adj vStar u))
      (fun w => vertexEnv n (G.deg w)) ≤ NNReal.ofNat (n - G.maxDeg) * vertexEnv n G.maxDeg := by
    rw [← hR_len, ← listSum_const]
    exact listSum_le_listSum fun w _ => vertexEnv_mono (G.deg_le_maxDeg w) hΔ_le
  exact NNReal.add_le_add hS_le hR_le

/-- **Theorem 1 (Equality Characterization)**: For `n ≥ 3` and `Δ(G) ≥ 2`,
    `TSO(G) = TSO(K_{Δ, n-Δ}) ↔ G ≅ K_{Δ, n-Δ}`. -/
theorem tso_eq_completeBipartite_maxDeg_iff {n : Nat} (G : SimpleGraph n) (hn : 3 ≤ n)
    (htf : G.TriangleFree) (hΔ2 : 2 ≤ G.maxDeg) :
    G.TSO = (completeBipartite n G.maxDeg).TSO ↔
    GraphIso G (completeBipartite n G.maxDeg) := by
  refine ⟨fun heq => ?_, tso_eq_of_graphIso_triangleFree htf⟩
  rcases G.exists_maxDeg_vertex (by omega) with ⟨vStar, hvStar⟩
  have hΔ_lt : G.maxDeg < n := hvStar ▸ G.deg_lt_order vStar
  have hΔ_le : G.maxDeg ≤ n := Nat.le_of_lt hΔ_lt
  let S := (finList n).filter (G.adj vStar)
  let R := (finList n).filter (fun u => !G.adj vStar u)
  have hR_len : R.length = n - G.maxDeg := by
    have hp := filter_part_length (finList n) (G.adj vStar)
    rw [finList_length] at hp; dsimp [S, R] at *; change G.deg vStar + _ = n at hp; omega
  have hS_pt : ∀ u ∈ S, vertexEnv n (G.deg u) ≤ vertexEnv n (n - G.maxDeg) := fun u hu =>
    vertexEnv_mono (by
      have huv : G.adj vStar u = true := (List.mem_filter.mp hu).2
      have := edge_deg_sum_le G htf huv; omega) (by omega)
  have hR_pt : ∀ w ∈ R, vertexEnv n (G.deg w) ≤ vertexEnv n G.maxDeg := fun w _ =>
    vertexEnv_mono (G.deg_le_maxDeg w) hΔ_le
  have hpart_eq : listSum S (fun u => vertexEnv n (G.deg u)) +
      listSum R (fun w => vertexEnv n (G.deg w)) =
      listSum S (fun _ => vertexEnv n (n - G.maxDeg)) +
      listSum R (fun _ => vertexEnv n G.maxDeg) := by
    apply NNReal.le_antisymm (NNReal.add_le_add (listSum_le_listSum hS_pt) (listSum_le_listSum hR_pt))
    rw [listSum_const, listSum_const, show S.length = G.maxDeg from hvStar, hR_len]
    have h2w := two_mul_tso_le_vertexEnv_sum G htf
    rwa [heq, two_mul_tso_completeBipartite n G.maxDeg hΔ_le,
         listSum_filter_partition (finList n) (G.adj vStar)] at h2w
  rcases add_eq_add_iff_eq_and_eq (listSum_le_listSum hS_pt) (listSum_le_listSum hR_pt) hpart_eq
    with ⟨hS_eq, hR_eq⟩
  have hS_all := (listSum_eq_iff_forall_eq hS_pt).mp hS_eq
  have hR_all := (listSum_eq_iff_forall_eq hR_pt).mp hR_eq
  have hdeg_S : ∀ u : Fin n, G.adj vStar u = true → G.deg u = n - G.maxDeg := fun u hadj => by
    have hmem : vStar ∈ G.nbrs u :=
      List.mem_filter.mpr ⟨mem_finList vStar, by rw [G.symm u vStar]; exact hadj⟩
    have hpos : 1 ≤ G.deg u := by
      dsimp [SimpleGraph.deg]
      cases h : G.nbrs u with
      | nil => rw [h] at hmem; cases hmem
      | cons _ _ => simp
    have hub : G.deg u ≤ n - G.maxDeg := by have := edge_deg_sum_le G htf hadj; omega
    exact vertexEnv_inj_ge_one hpos (by omega) (by omega) (by omega)
      (hS_all u (List.mem_filter.mpr ⟨mem_finList u, hadj⟩))
  have hdeg_R : ∀ w : Fin n, G.adj vStar w = false → G.deg w = G.maxDeg := fun w hnad => by
    have henv := hR_all w (List.mem_filter.mpr ⟨mem_finList w, by simp [hnad]⟩)
    have hpos : 1 ≤ G.deg w := Classical.byContradiction fun h0 => by
      have : G.deg w = 0 := by omega
      rw [this, vertexEnv_zero] at henv
      have hp := vertexEnv_pos (n := n) hΔ2; rw [← henv] at hp; exact NNReal.lt_irrefl _ hp
    exact vertexEnv_inj_ge_one hpos (by omega) (Nat.le_trans (G.deg_le_maxDeg w) hΔ_le) hΔ_le henv
  have hadj_S : ∀ u z : Fin n, G.adj vStar u = true → G.adj u z = !G.adj vStar z :=
    fun u z hadj => filter_eq_of_subset_of_length_eq (finList n) (G.adj u) (fun x => !G.adj vStar x)
      (fun x _ hux => by
        cases hvx : G.adj vStar x with
        | false => rfl
        | true => exact False.elim (htf vStar u x hadj hux hvx))
      (by change G.deg u = R.length; rw [hdeg_S u hadj, hR_len]) z (mem_finList z)
  have hadj_R : ∀ w z : Fin n, G.adj vStar w = false → G.adj w z = G.adj vStar z :=
    fun w z hnad => (filter_eq_of_subset_of_length_eq (finList n) (G.adj vStar) (G.adj w)
      (fun x _ hvx => by rw [G.symm w x, hadj_S x w hvx, hnad]; rfl)
      (by change S.length = G.deg w; rw [show S.length = G.maxDeg from hvStar, hdeg_R w hnad])
      z (mem_finList z)).symm
  refine graphIso_completeBipartite_of_bipartition G (G.adj vStar) hvStar fun x z => ?_
  cases hx : G.adj vStar x with
  | true => rw [hadj_S x z hx]; cases G.adj vStar z <;> rfl
  | false => rw [hadj_R x z hx]; cases G.adj vStar z <;> rfl

/-! ### 4. Theorem 2: Optimization over Complete Bipartite Graphs -/

theorem F2_symm (n a : Nat) (ha : a ≤ n) : F2 n (n - a) = F2 n a := by
  dsimp [F2]; rw [show n - (n - a) = a by omega, NNReal.add_comm]

private theorem sixteen_mul_F2_eq (a D : Nat) (_ha : 1 ≤ a) :
    let b := a + D
    let N := a + b
    NNReal.ofNat 16 * F2 N a =
    NNReal.ofNat (4 * a * b) *
      (NNReal.ofNat (2 * (b - 1)) * NNReal.sqrt (NNReal.ofNat (4 * (b * b + 2 * a * a))) +
       NNReal.ofNat (2 * (a - 1)) * NNReal.sqrt (NNReal.ofNat (4 * (a * a + 2 * b * b)))) := by
  intro b N; dsimp [F2, vertexEnv]
  rw [show N - a = b by omega, show N - b = a by omega, NNReal.left_distrib]
  have scale_term : ∀ (x y r : Nat),
      NNReal.ofNat 16 * (NNReal.ofNat x * (NNReal.ofNat (y * (y - 1)) * NNReal.sqrt (NNReal.ofNat r))) =
      NNReal.ofNat (4 * x * y) * (NNReal.ofNat (2 * (y - 1)) * NNReal.sqrt (NNReal.ofNat (4 * r))) := by
    intro x y r
    rw [← two_mul_sqrt_nat r, ← NNReal.mul_assoc, ← NNReal.mul_assoc,
        ← NNReal.ofNat_mul, ← NNReal.ofNat_mul,
        ← NNReal.mul_assoc (NNReal.ofNat (4 * x * y)),
        ← NNReal.mul_assoc (NNReal.ofNat (4 * x * y) * NNReal.ofNat (2 * (y - 1))),
        ← NNReal.ofNat_mul, ← NNReal.ofNat_mul]
    congr 2; grind
  rw [scale_term a b, scale_term b a, show 4 * b * a = 4 * a * b by grind, ← NNReal.left_distrib]

private theorem sixteen_mul_F2_lt_envelope (a D : Nat) (ha : 1 ≤ a) (hD : 1 ≤ D) :
    let b := a + D
    let N := a + b
    NNReal.ofNat 16 * F2 N a <
    NNReal.ofNat (2 * (N - 2) * (4 * a * b)) * NNReal.sqrt (NNReal.ofNat (3 * (N * N + D * D))) := by
  intro b N; rw [sixteen_mul_F2_eq a D ha]
  let rMinus := 4 * (b * b + 2 * a * a)
  let rPlus := 4 * (a * a + 2 * b * b)
  let X := 3 * (N * N + D * D)
  have hs_lt : NNReal.sqrt (NNReal.ofNat rMinus) < NNReal.sqrt (NNReal.ofNat rPlus) := by
    rw [NNReal.sqrt_lt_sqrt_iff, NNReal.ofNat_lt_iff]
    dsimp [rMinus, rPlus, b]; have := Nat.mul_pos ha hD; grind
  have hcheb : NNReal.ofNat (2 * (b - 1)) * NNReal.sqrt (NNReal.ofNat rMinus) +
      NNReal.ofNat (2 * (a - 1)) * NNReal.sqrt (NNReal.ofNat rPlus) <
      NNReal.ofNat (N - 2) *
        (NNReal.sqrt (NNReal.ofNat rMinus) + NNReal.sqrt (NNReal.ofNat rPlus)) := by
    have hc1 : 2 * (b - 1) = (N - 2) + D := by dsimp [N, b]; omega
    have hc2 : N - 2 = 2 * (a - 1) + D := by dsimp [N, b]; omega
    have hgap := NNReal.mul_lt_mul_of_pos_left hs_lt (ofNat_pos_of_pos hD)
    have rearr : ∀ A B C E : NNReal, ((A + B) + C) + E = (A + (C + E)) + B := fun A B C E => by
      rw [NNReal.add_assoc (A + B), NNReal.add_assoc A B, NNReal.add_comm B (C + E), ← NNReal.add_assoc A]
    have hlhs : (NNReal.ofNat (2 * (b - 1)) * NNReal.sqrt (NNReal.ofNat rMinus) +
        NNReal.ofNat (2 * (a - 1)) * NNReal.sqrt (NNReal.ofNat rPlus)) +
        NNReal.ofNat D * NNReal.sqrt (NNReal.ofNat rPlus) =
        NNReal.ofNat (N - 2) * (NNReal.sqrt (NNReal.ofNat rMinus) + NNReal.sqrt (NNReal.ofNat rPlus)) +
        NNReal.ofNat D * NNReal.sqrt (NNReal.ofNat rMinus) := by
      rw [hc1, NNReal.ofNat_add, NNReal.right_distrib, rearr,
          ← NNReal.right_distrib (NNReal.ofNat (2 * (a - 1))) (NNReal.ofNat D),
          ← NNReal.ofNat_add, ← hc2, ← NNReal.left_distrib]
    have hrhs := NNReal.add_lt_add_left
      (NNReal.ofNat (N - 2) * (NNReal.sqrt (NNReal.ofNat rMinus) + NNReal.sqrt (NNReal.ofNat rPlus))) hgap
    rw [← hlhs] at hrhs
    exact Classical.byContradiction fun hge => by
      rw [NNReal.not_lt] at hge
      exact NNReal.lt_irrefl _ (NNReal.lt_of_lt_of_le hrhs (NNReal.add_le_add hge (NNReal.le_refl _)))
  have hconc : NNReal.sqrt (NNReal.ofNat rMinus) + NNReal.sqrt (NNReal.ofNat rPlus) ≤
      NNReal.ofNat 2 * NNReal.sqrt (NNReal.ofNat X) := by
    rw [← NNReal.sq_le_sq_iff]
    let s1 := NNReal.sqrt (NNReal.ofNat rMinus)
    let s2 := NNReal.sqrt (NNReal.ofNat rPlus)
    have hexp : (s1 + s2) * (s1 + s2) = (s1 * s1 + s2 * s2) + (s1 * s2 + s1 * s2) := by
      rw [NNReal.left_distrib, NNReal.right_distrib, NNReal.right_distrib, NNReal.mul_comm s2 s1]
      rw [NNReal.add_assoc (s1 * s1), NNReal.add_comm (s1 * s2) (s1 * s2 + s2 * s2),
          NNReal.add_assoc (s1 * s2) (s2 * s2) (s1 * s2), NNReal.add_comm (s2 * s2) (s1 * s2),
          ← NNReal.add_assoc (s1 * s2) (s1 * s2) (s2 * s2),
          NNReal.add_comm (s1 * s2 + s1 * s2) (s2 * s2), ← NNReal.add_assoc]
    have hs12 : s1 * s2 ≤ NNReal.ofNat X := by
      rw [← NNReal.sq_le_sq_iff]; dsimp [s1, s2]
      rw [sqrt_mul_sqrt_sq, ← NNReal.ofNat_mul, NNReal.ofNat_le_iff]
      have : rMinus * rPlus + 4 * N * N * D * D = X * X := by dsimp [rMinus, rPlus, X, N, b]; grind
      omega
    dsimp [s1, s2] at hexp hs12 ⊢
    rw [hexp, NNReal.sqrt_sq, NNReal.sqrt_sq, ← NNReal.ofNat_add,
        show rMinus + rPlus = 2 * X by dsimp [rMinus, rPlus, X, N, b]; grind,
        ofNat_mul_sqrt_sq, show 2 * 2 * X = 2 * X + (X + X) by omega,
        NNReal.ofNat_add, NNReal.ofNat_add]
    exact NNReal.add_le_add (NNReal.le_refl _) (NNReal.add_le_add hs12 hs12)
  have hbrack := NNReal.lt_of_lt_of_le hcheb (NNReal.mul_le_mul (NNReal.le_refl _) hconc)
  have h4ab_pos : NNReal.zero < NNReal.ofNat (4 * a * b) := by
    rw [Nat.mul_assoc]; exact ofNat_pos_of_pos (Nat.mul_pos (by omega) (Nat.mul_pos ha (by dsimp [b]; omega)))
  have hfinal := NNReal.mul_lt_mul_of_pos_left hbrack h4ab_pos
  rwa [← NNReal.mul_assoc, ← NNReal.mul_assoc, ← NNReal.ofNat_mul, ← NNReal.ofNat_mul,
       show 4 * a * b * (N - 2) * 2 = 2 * (N - 2) * (4 * a * b) by grind] at hfinal

private theorem envelope_mono_nat (M U1 δ : Nat) :
    (M * M) * (3 * ((M + (U1 + δ)) + (U1 + δ))) ≤
    ((M + δ) * (M + δ)) * (3 * ((M + (U1 + δ)) + U1)) := by
  have hid : (M * M) * (3 * ((M + (U1 + δ)) + (U1 + δ))) +
      3 * δ * (M * M + 4 * M * U1 + 3 * M * δ + 2 * U1 * δ + δ * δ) =
      ((M + δ) * (M + δ)) * (3 * ((M + (U1 + δ)) + U1)) := by grind
  omega

theorem F2_lt_balanced {n a : Nat} (ha1 : 1 ≤ a) (halt : a < n / 2) :
    F2 n a < F2 n (n / 2) := by
  let b := n - a
  let D := b - a
  have hb_eq : b = a + D := by dsimp [D, b]; omega
  have hN_eq : n = a + b := by dsimp [b]; omega
  have henv : NNReal.ofNat 16 * F2 n a <
      NNReal.ofNat (2 * (n - 2)) *
        (NNReal.ofNat (4 * a * b) * NNReal.sqrt (NNReal.ofNat (3 * (n * n + D * D)))) := by
    have h := sixteen_mul_F2_lt_envelope a D ha1 (by dsimp [D, b]; omega)
    dsimp at h; rw [← hb_eq, ← hN_eq, NNReal.ofNat_mul, NNReal.mul_assoc] at h; exact h
  have h4ab_eq : 4 * a * b + D * D = n * n := by rw [hN_eq, hb_eq]; grind
  let m := n / 2
  by_cases heven : n % 2 = 0
  · have hn_2m : n = 2 * m := by dsimp [m]; omega
    have hmono : NNReal.ofNat (4 * a * b) * NNReal.sqrt (NNReal.ofNat (3 * (n * n + D * D))) ≤
        NNReal.ofNat (n * n) * NNReal.sqrt (NNReal.ofNat (3 * (n * n))) := by
      rw [← NNReal.sq_le_sq_iff, ofNat_mul_sqrt_sq, ofNat_mul_sqrt_sq, NNReal.ofNat_le_iff]
      have hm_nat := envelope_mono_nat (4 * a * b) 0 (D * D)
      simp only [Nat.zero_add] at hm_nat; rwa [h4ab_eq] at hm_nat
    have henv0 := NNReal.lt_of_lt_of_le henv (NNReal.mul_le_mul (NNReal.le_refl _) hmono)
    have hbal : NNReal.ofNat 16 * F2 n m =
        NNReal.ofNat (2 * (n - 2)) *
          (NNReal.ofNat (n * n) * NNReal.sqrt (NNReal.ofNat (3 * (n * n)))) := by
      dsimp [F2]; rw [show n - m = m by omega]; dsimp [vertexEnv]; rw [show n - m = m by omega]
      rw [show m * m + 2 * m * m = 3 * (m * m) by grind,
          ← NNReal.one_mul (NNReal.ofNat m * _), ← NNReal.right_distrib, ← NNReal.ofNat_add,
          show 3 * (n * n) = 4 * (3 * (m * m)) by rw [hn_2m]; grind,
          ← two_mul_sqrt_nat (3 * (m * m))]
      let S := NNReal.sqrt (NNReal.ofNat (3 * (m * m)))
      change NNReal.ofNat 16 *
          (NNReal.ofNat (1 + 1) * (NNReal.ofNat m * (NNReal.ofNat (m * (m - 1)) * S))) =
        NNReal.ofNat (2 * (n - 2)) * (NNReal.ofNat (n * n) * (NNReal.ofNat 2 * S))
      rw [← NNReal.mul_assoc, ← NNReal.mul_assoc, ← NNReal.mul_assoc,
          ← NNReal.ofNat_mul, ← NNReal.ofNat_mul, ← NNReal.ofNat_mul,
          ← NNReal.mul_assoc (NNReal.ofNat (2 * (n - 2))),
          ← NNReal.mul_assoc (NNReal.ofNat (2 * (n - 2)) * NNReal.ofNat (n * n)),
          ← NNReal.ofNat_mul, ← NNReal.ofNat_mul]
      congr 2; rw [hn_2m, show 2 * m - 2 = 2 * (m - 1) by omega]; grind
    rw [← hbal] at henv0
    exact (mul_pos_cancel_left (ofNat_pos_of_pos (by omega : 0 < 16))).2.1.mp henv0
  · have hn_odd : n = 2 * m + 1 := by dsimp [m]; omega
    have hD3 : 3 ≤ D := by dsimp [D, b]; omega
    let δ := D * D - 9
    let X1 := 3 * (n * n + 9)
    have hmono9 : NNReal.ofNat (4 * a * b) * NNReal.sqrt (NNReal.ofNat (3 * (n * n + D * D))) ≤
        NNReal.ofNat (n * n - 9) * NNReal.sqrt (NNReal.ofNat X1) := by
      rw [← NNReal.sq_le_sq_iff, ofNat_mul_sqrt_sq, ofNat_mul_sqrt_sq, NNReal.ofNat_le_iff]
      have hm_nat := envelope_mono_nat (4 * a * b) 9 δ
      have h9δ : 9 + δ = D * D := by have := Nat.mul_le_mul hD3 hD3; dsimp [δ]; omega
      rw [h9δ, h4ab_eq, show 4 * a * b + δ = n * n - 9 by omega] at hm_nat
      exact hm_nat
    have henv9 : NNReal.ofNat 16 * F2 n a <
        NNReal.ofNat (2 * (n - 2) * (n * n - 9)) * NNReal.sqrt (NNReal.ofNat X1) := by
      rw [NNReal.ofNat_mul, NNReal.mul_assoc]
      exact NNReal.lt_of_lt_of_le henv (NNReal.mul_le_mul (NNReal.le_refl _) hmono9)
    let k := m - 2
    have hmk : m = k + 2 := by dsimp [k, m]; omega
    let r0Minus := 4 * ((m + 1) * (m + 1) + 2 * m * m)
    let r0Plus := 4 * (m * m + 2 * (m + 1) * (m + 1))
    have hX1_exp : X1 = 12 * k * k + 60 * k + 102 := by dsimp [X1]; rw [hn_odd, hmk]; grind
    have he1 : X1 - n - 14 = 12 * k * k + 58 * k + 83 := by rw [hX1_exp, hn_odd, hmk]; omega
    have he2 : X1 + n - 14 = 12 * k * k + 62 * k + 93 := by rw [hX1_exp, hn_odd, hmk]; omega
    have hbal16 : NNReal.ofNat 16 * F2 n m =
        NNReal.ofNat (4 * m * (m + 1)) *
          (NNReal.ofNat (2 * m) * NNReal.sqrt (NNReal.ofNat r0Minus) +
           NNReal.ofNat (2 * (m - 1)) * NNReal.sqrt (NNReal.ofNat r0Plus)) := by
      have h := sixteen_mul_F2_eq m 1 (by omega); dsimp at h
      rwa [show m + (m + 1) = n by omega] at h
    have htan_minus : NNReal.ofNat (X1 - n - 14) ≤
        NNReal.sqrt (NNReal.ofNat X1) * NNReal.sqrt (NNReal.ofNat r0Minus) := by
      rw [← NNReal.sq_le_sq_iff, sqrt_mul_sqrt_sq, ← NNReal.ofNat_mul, NNReal.ofNat_le_iff]
      have : (X1 - n - 14) * (X1 - n - 14) + (44 * k * k + 164 * k + 47) = X1 * r0Minus := by
        rw [he1, hX1_exp]; dsimp [r0Minus]; rw [hmk]; grind
      omega
    have htan_plus : NNReal.ofNat (X1 + n - 14) ≤
        NNReal.sqrt (NNReal.ofNat X1) * NNReal.sqrt (NNReal.ofNat r0Plus) := by
      rw [← NNReal.sq_le_sq_iff, sqrt_mul_sqrt_sq, ← NNReal.ofNat_mul, NNReal.ofNat_le_iff]
      have : (X1 + n - 14) * (X1 + n - 14) + (44 * k * k + 276 * k + 327) = X1 * r0Plus := by
        rw [he2, hX1_exp]; dsimp [r0Plus]; rw [hmk]; grind
      omega
    have hsX1_pos : NNReal.zero < NNReal.sqrt (NNReal.ofNat X1) :=
      NNReal.sqrt_pos_iff.mpr (ofNat_pos_of_pos (by dsimp [X1]; omega))
    have hU_mul : NNReal.sqrt (NNReal.ofNat X1) * (NNReal.ofNat 16 * F2 n a) <
        NNReal.ofNat (2 * (n - 2) * (n * n - 9) * X1) := by
      have hm := NNReal.mul_lt_mul_of_pos_left henv9 hsX1_pos
      have hrhs : NNReal.sqrt (NNReal.ofNat X1) *
          (NNReal.ofNat (2 * (n - 2) * (n * n - 9)) * NNReal.sqrt (NNReal.ofNat X1)) =
          NNReal.ofNat (2 * (n - 2) * (n * n - 9) * X1) := by
        rw [NNReal.mul_comm (NNReal.sqrt _), NNReal.mul_assoc, NNReal.sqrt_sq, ← NNReal.ofNat_mul]
      rwa [hrhs] at hm
    have hL_mul : NNReal.ofNat ((4 * m * (m + 1)) *
          (2 * m * (X1 - n - 14) + 2 * (m - 1) * (X1 + n - 14))) ≤
        NNReal.sqrt (NNReal.ofNat X1) * (NNReal.ofNat 16 * F2 n m) := by
      rw [hbal16, ← NNReal.mul_assoc, NNReal.mul_comm (NNReal.sqrt _), NNReal.mul_assoc,
          NNReal.left_distrib,
          ← NNReal.mul_assoc (NNReal.sqrt _) (NNReal.ofNat (2 * m)),
          NNReal.mul_comm (NNReal.sqrt _) (NNReal.ofNat (2 * m)), NNReal.mul_assoc,
          ← NNReal.mul_assoc (NNReal.sqrt _) (NNReal.ofNat (2 * (m - 1))),
          NNReal.mul_comm (NNReal.sqrt _) (NNReal.ofNat (2 * (m - 1))), NNReal.mul_assoc,
          NNReal.ofNat_mul (4 * m * (m + 1)), NNReal.ofNat_add,
          NNReal.ofNat_mul (2 * m), NNReal.ofNat_mul (2 * (m - 1))]
      exact NNReal.mul_le_mul (NNReal.le_refl _)
        (NNReal.add_le_add
          (NNReal.mul_le_mul (NNReal.le_refl _) htan_minus)
          (NNReal.mul_le_mul (NNReal.le_refl _) htan_plus))
    have hcubic : 2 * (n - 2) * (n * n - 9) * X1 <
        (4 * m * (m + 1)) * (2 * m * (X1 - n - 14) + 2 * (m - 1) * (X1 + n - 14)) := by
      have he4 : n * n - 9 = 4 * k * k + 20 * k + 16 := by
        have : n * n = 4 * k * k + 20 * k + 25 := by rw [hn_odd, hmk]; grind
        omega
      rw [he1, he2, show n - 2 = 2 * k + 3 by omega, he4,
          show m - 1 = k + 1 by omega, hX1_exp, hmk]
      have : 2 * (2 * k + 3) * (4 * k * k + 20 * k + 16) * (12 * k * k + 60 * k + 102) +
            (144 * k * k * k + 920 * k * k + 2824 * k + 2640) =
          (4 * (k + 2) * (k + 2 + 1)) *
            (2 * (k + 2) * (12 * k * k + 58 * k + 83) +
             2 * (k + 1) * (12 * k * k + 62 * k + 93)) := by grind
      omega
    have hchain := NNReal.lt_of_lt_of_le
      (NNReal.lt_trans hU_mul (NNReal.ofNat_lt_iff.mpr hcubic)) hL_mul
    exact (mul_pos_cancel_left (ofNat_pos_of_pos (by omega : 0 < 16))).2.1.mp
      ((mul_pos_cancel_left hsX1_pos).2.1.mp hchain)

/-- **Theorem 2 (Complete Bipartite Optimization)**:
    `TSO(K_{a, n-a}) ≤ TSO(K_{⌊n/2⌋, ⌈n/2⌉})`, with equality iff `a ∈ {⌊n/2⌋, ⌈n/2⌉}`. -/
theorem tso_completeBipartite_le_balanced {n a : Nat} (hn : 3 ≤ n) (ha1 : 1 ≤ a) (han : a ≤ n - 1) :
    (completeBipartite n a).TSO ≤ (completeBipartite n (n / 2)).TSO ∧
    ((completeBipartite n a).TSO = (completeBipartite n (n / 2)).TSO ↔
     (a = n / 2 ∨ a = n - n / 2)) := by
  have h2pos := ofNat_pos_of_pos (by omega : 0 < 2)
  have ha_le : a ≤ n := by omega
  have hm_le : n / 2 ≤ n := by omega
  have hF : F2 n a ≤ F2 n (n / 2) ∧ (F2 n a = F2 n (n / 2) ↔ (a = n / 2 ∨ a = n - n / 2)) := by
    by_cases h1 : a < n / 2
    · have hs := F2_lt_balanced ha1 h1
      exact ⟨NNReal.le_of_lt hs, ⟨fun h => absurd (h ▸ hs) (NNReal.lt_irrefl _), fun _ => by omega⟩⟩
    · by_cases h2 : n - n / 2 < a
      · have hs := F2_lt_balanced (n := n) (a := n - a) (by omega) (by omega)
        rw [F2_symm n a ha_le] at hs
        exact ⟨NNReal.le_of_lt hs, ⟨fun h => absurd (h ▸ hs) (NNReal.lt_irrefl _), fun _ => by omega⟩⟩
      · rcases (by omega : a = n / 2 ∨ a = n - n / 2) with rfl | rfl
        · exact ⟨NNReal.le_refl _, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
        · rw [F2_symm n (n / 2) hm_le]
          exact ⟨NNReal.le_refl _, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
  rw [← (mul_pos_cancel_left h2pos).1, ← (mul_pos_cancel_left h2pos).2.2,
      two_mul_tso_completeBipartite n a ha_le, two_mul_tso_completeBipartite n (n / 2) hm_le]
  exact hF

theorem tso_balanced_pos {n : Nat} (hn : 3 ≤ n) :
    NNReal.zero < (completeBipartite n (n / 2)).TSO := by
  have h2pos := ofNat_pos_of_pos (by omega : 0 < 2)
  have hterm : NNReal.zero < NNReal.ofNat (n / 2) * vertexEnv n (n - n / 2) :=
    NNReal.mul_pos (ofNat_pos_of_pos (by omega)) (vertexEnv_pos (by omega))
  have hF : NNReal.zero < F2 n (n / 2) := by
    dsimp [F2]; rw [← NNReal.zero_add NNReal.zero]
    exact NNReal.add_lt_add_of_lt_of_le hterm (NNReal.zero_le _)
  rw [← two_mul_tso_completeBipartite n (n / 2) (by omega), ← NNReal.mul_zero (NNReal.ofNat 2)] at hF
  exact (mul_pos_cancel_left h2pos).2.1.mp hF

/-! ### 5. Theorem 3: Complete Resolution of Ding–Zuo–Jahanbani Conjecture 2 -/

/-- **Main Theorem (Resolution & Strengthening of Ding, Zuo, and Jahanbani Conjecture 2)**:
    For every (not necessarily connected) triangle-free simple graph `G` on `n ≥ 3` vertices,
    `TSO(G) ≤ TSO(K_{⌊n/2⌋, ⌈n/2⌉})`, with equality iff `G ≅ K_{⌊n/2⌋, ⌈n/2⌉}`. -/
theorem ding_zuo_jahanbani_conjecture_2 {n : Nat} (G : SimpleGraph n) (hn : 3 ≤ n)
    (htf : G.TriangleFree) :
    G.TSO ≤ (completeBipartite n (n / 2)).TSO ∧
    (G.TSO = (completeBipartite n (n / 2)).TSO ↔
     GraphIso G (completeBipartite n (n / 2))) := by
  by_cases hΔ1 : G.maxDeg ≤ 1
  · have hz := tso_eq_zero_of_maxDeg_le_one G htf hΔ1
    have hpos := tso_balanced_pos hn
    rw [hz]
    refine ⟨NNReal.le_of_lt hpos, ⟨fun h => absurd (h ▸ hpos) (NNReal.lt_irrefl _), fun hiso => ?_⟩⟩
    have heq := tso_eq_of_graphIso_triangleFree htf hiso
    rw [hz] at heq; exact absurd (heq ▸ hpos) (NNReal.lt_irrefl _)
  · rcases G.exists_maxDeg_vertex (by omega) with ⟨vStar, hvStar⟩
    have hΔ_ub : G.maxDeg ≤ n - 1 := by have := G.deg_lt_order vStar; omega
    have h1 := tso_le_completeBipartite_maxDeg G (by omega) htf
    rcases tso_completeBipartite_le_balanced (n := n) (a := G.maxDeg) hn (by omega) hΔ_ub with
      ⟨h2, h2_eq⟩
    refine ⟨NNReal.le_trans h1 h2, ⟨fun heq => ?_, tso_eq_of_graphIso_triangleFree htf⟩⟩
    have heq1 : G.TSO = (completeBipartite n G.maxDeg).TSO := NNReal.le_antisymm h1 (heq ▸ h2)
    have hiso1 := (tso_eq_completeBipartite_maxDeg_iff G hn htf (by omega)).mp heq1
    rcases h2_eq.mp (heq1.symm.trans heq) with h_half | h_comp
    · rwa [h_half] at hiso1
    · rw [h_comp] at hiso1
      exact graphIso_trans hiso1 (graphIso_symm (completeBipartite_symm_iso n (n / 2) (by omega)))

end TripletSombor
