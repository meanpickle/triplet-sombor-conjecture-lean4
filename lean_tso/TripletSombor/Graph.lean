/-
  TripletSombor/Graph.lean
  Concise formalization of finite `NNReal` sums, simple graphs on `Fin n`,
  vertex degrees, triangle-freeness, induced connected 3-vertex subgraphs,
  the Triplet Sombor Index `TSO(G)`, complete bipartite graphs `K_{a, n-a}`,
  graph isomorphism invariance, and the exact wedge-sum decomposition.
-/
import TripletSombor.NNReal

namespace TripletSombor

/-! ### 1. Finite Lists and `NNReal` Summation Combinators -/

def listSum {α : Type} (xs : List α) (f : α → NNReal) : NNReal :=
  match xs with
  | [] => NNReal.zero
  | x :: rest => f x + listSum rest f

@[simp] theorem listSum_nil {α : Type} (f : α → NNReal) : listSum ([] : List α) f = NNReal.zero := rfl
@[simp] theorem listSum_cons {α : Type} (x : α) (xs : List α) (f : α → NNReal) :
    listSum (x :: xs) f = f x + listSum xs f := rfl

theorem listSum_append {α : Type} (xs ys : List α) (f : α → NNReal) :
    listSum (xs ++ ys) f = listSum xs f + listSum ys f := by
  induction xs with
  | nil => simp [NNReal.zero_add]
  | cons _ _ ih => simp [ih, NNReal.add_assoc]

theorem listSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → NNReal) :
    listSum (xs.map g) f = listSum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem listSum_congr {α : Type} {xs : List α} {f g : α → NNReal}
    (h : ∀ x ∈ xs, f x = g x) : listSum xs f = listSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [listSum_cons]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_const {α : Type} (xs : List α) (c : NNReal) :
    listSum xs (fun _ => c) = NNReal.ofNat xs.length * c := by
  induction xs with
  | nil => simp [NNReal.ofNat, NNReal.zero_mul]
  | cons _ rest ih =>
    simp only [listSum_cons, List.length_cons]
    rw [ih, Nat.add_comm rest.length 1, NNReal.ofNat_add, NNReal.right_distrib, NNReal.one_mul]

theorem listSum_mul_left {α : Type} (xs : List α) (c : NNReal) (f : α → NNReal) :
    c * listSum xs f = listSum xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [NNReal.mul_zero]
  | cons _ _ ih => simp only [listSum_cons]; rw [NNReal.left_distrib, ih]

theorem listSum_add_distrib {α : Type} (xs : List α) (f g : α → NNReal) :
    listSum xs (fun x => f x + g x) = listSum xs f + listSum xs g := by
  induction xs with
  | nil => simp [NNReal.add_zero]
  | cons x rest ih =>
    simp only [listSum_cons]; rw [ih]
    rw [NNReal.add_assoc (f x) (g x), ← NNReal.add_assoc (g x) (listSum rest f),
        NNReal.add_comm (g x) (listSum rest f), NNReal.add_assoc (listSum rest f), ← NNReal.add_assoc]

theorem listSum_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → NNReal) :
    listSum (xs.filter p) f = listSum xs (fun x => if p x then f x else NNReal.zero) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => cases hp : p x <;> simp [List.filter, hp, ih, NNReal.zero_add]

theorem listSum_filter_partition {α : Type} (xs : List α) (p : α → Bool) (f : α → NNReal) :
    listSum xs f = listSum (xs.filter p) f + listSum (xs.filter (fun x => !p x)) f := by
  induction xs with
  | nil => simp [NNReal.add_zero]
  | cons x rest ih =>
    cases hp : p x with
    | true => simp only [List.filter, hp, Bool.not_true, listSum_cons]; rw [ih, ← NNReal.add_assoc]
    | false =>
      simp only [List.filter, hp, Bool.not_false, listSum_cons]
      rw [ih, ← NNReal.add_assoc (f x), NNReal.add_comm (f x) (listSum (rest.filter p) f), NNReal.add_assoc]

theorem listSum_le_listSum {α : Type} {xs : List α} {f g : α → NNReal}
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum xs f ≤ listSum xs g := by
  induction xs with
  | nil => exact NNReal.le_refl _
  | cons x rest ih =>
    exact NNReal.add_le_add (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))

theorem add_eq_add_iff_eq_and_eq {a b c d : NNReal} (h1 : a ≤ c) (h2 : b ≤ d)
    (heq : a + b = c + d) : a = c ∧ b = d := by
  refine ⟨Classical.byContradiction fun hne => ?_, Classical.byContradiction fun hne => ?_⟩
  · have hlt : a < c := ⟨h1, fun hge => hne (NNReal.le_antisymm h1 hge)⟩
    have := NNReal.add_lt_add_of_lt_of_le hlt h2
    rw [heq] at this; exact NNReal.lt_irrefl _ this
  · have hlt : b < d := ⟨h2, fun hge => hne (NNReal.le_antisymm h2 hge)⟩
    have := NNReal.add_lt_add_of_le_of_lt h1 hlt
    rw [heq] at this; exact NNReal.lt_irrefl _ this

theorem listSum_eq_iff_forall_eq {α : Type} {xs : List α} {f g : α → NNReal}
    (hle : ∀ x ∈ xs, f x ≤ g x) :
    listSum xs f = listSum xs g ↔ ∀ x ∈ xs, f x = g x := by
  constructor
  · induction xs with
    | nil => intro _ x hx; cases hx
    | cons x rest ih =>
      intro heq y hy
      have hrest_pt := fun z hz => hle z (List.Mem.tail _ hz)
      rcases add_eq_add_iff_eq_and_eq (hle x (List.Mem.head _))
        (listSum_le_listSum hrest_pt) heq with ⟨hfx, hrest⟩
      cases hy with
      | head => exact hfx
      | tail _ hy' => exact ih hrest_pt hrest y hy'
  · exact listSum_congr

theorem listSum_zero {α : Type} {xs : List α} {f : α → NNReal}
    (h : ∀ x ∈ xs, f x = NNReal.zero) : listSum xs f = NNReal.zero := by
  rw [listSum_congr (g := fun _ => NNReal.zero) h, listSum_const, NNReal.mul_zero]

theorem listSum_perm_nodup {α : Type} [DecidableEq α] {xs ys : List α}
    (hxs : List.Pairwise (· ≠ ·) xs) (hys : List.Pairwise (· ≠ ·) ys)
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) (f : α → NNReal) :
    listSum xs f = listSum ys f := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exfalso; cases (hmem y).mpr (List.Mem.head _)
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hxs with ⟨hx_not_mem, hrest_nd⟩
    rw [listSum_filter_partition ys (fun z => decide (z = x)) f]
    have hsingle : listSum (ys.filter (fun z => decide (z = x))) f = f x := by
      have hx_in_ys : x ∈ ys := (hmem x).mp (List.Mem.head _)
      clear hxs hmem rest hx_not_mem hrest_nd ih
      induction ys with
      | nil => cases hx_in_ys
      | cons y tail ihy =>
        rcases List.pairwise_cons.mp hys with ⟨hy_ne, htail_nd⟩
        by_cases hyx : y = x
        · subst hyx
          simp only [List.filter, decide_true, listSum_cons]
          have hnil : tail.filter (fun z => decide (z = y)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz => by simp; exact fun h => hy_ne z hz h.symm)
          rw [hnil, listSum_nil, NNReal.add_zero]
        · simp only [List.filter, decide_eq_false hyx]
          cases hx_in_ys with
          | head => exact absurd rfl hyx
          | tail _ hxt => exact ihy htail_nd hxt
    rw [hsingle]; simp only [listSum_cons]; congr 1
    apply ih hrest_nd (List.Pairwise.filter _ hys)
    intro z; rw [List.mem_filter]
    refine ⟨fun hz => ⟨(hmem z).mp (List.Mem.tail _ hz), by
      have hzx : z ≠ x := fun heq => by subst heq; exact hx_not_mem z hz rfl
      simp [hzx]⟩, fun ⟨hz_ys, hzne⟩ => ?_⟩
    cases (hmem z).mpr hz_ys with
    | head => exfalso; simp at hzne
    | tail _ hzr => exact hzr

/-! ### 2. Canonical Vertex List `finList n`, Pairs, and Triples -/

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | m + 1 => ⟨0, by omega⟩ :: (finList m).map (fun i => ⟨i.val + 1, by omega⟩)

theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [finList, ih]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact absurd x.isLt (by omega)
  | succ m ih =>
    rcases x with ⟨val, _⟩
    cases val with
    | zero => exact List.Mem.head _
    | succ k =>
      exact List.Mem.tail _ (List.mem_map_of_mem
        (f := fun i : Fin m => (⟨i.val + 1, by omega⟩ : Fin (m + 1))) (ih ⟨k, by omega⟩))

def StrictInc {n : Nat} : List (Fin n) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.val < y.val) ∧ StrictInc xs

private theorem strictInc_map_succ {m : Nat} {xs : List (Fin m)} (h : StrictInc xs) :
    StrictInc (xs.map (fun i : Fin m => (⟨i.val + 1, by omega⟩ : Fin (m + 1)))) := by
  induction xs with
  | nil => trivial
  | cons a _ ih =>
    rcases h with ⟨ha, hrest⟩
    refine ⟨fun y hy => ?_, ih hrest⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have := ha b hb; simp; omega

theorem strictInc_finList (n : Nat) : StrictInc (finList n) := by
  induction n with
  | zero => trivial
  | succ _ ih =>
    refine ⟨fun y hy => ?_, strictInc_map_succ ih⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; simp

theorem strictInc_filter {n : Nat} {xs : List (Fin n)} (h : StrictInc xs) (p : Fin n → Bool) :
    StrictInc (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x _ ih =>
    rcases h with ⟨hx, hrest⟩
    cases hp : p x <;> simp only [List.filter, hp]
    · exact ih hrest
    · exact ⟨fun y hy => hx y (List.mem_filter.mp hy).1, ih hrest⟩

theorem strictInc_nodup {n : Nat} {xs : List (Fin n)} (h : StrictInc xs) :
    List.Pairwise (· ≠ ·) xs := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x _ ih =>
    rcases h with ⟨hx, hrest⟩
    exact List.pairwise_cons.mpr ⟨fun y hy hxy => by have := hx y hy; subst hxy; omega, ih hrest⟩

theorem listSum_fin_bijection {n : Nat} (f g : Fin n → Fin n)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (F : Fin n → NNReal) :
    listSum (finList n) (fun x => F (f x)) = listSum (finList n) F := by
  rw [← listSum_map]
  refine listSum_perm_nodup ?_ (strictInc_nodup (strictInc_finList n))
    (fun y => ⟨fun _ => mem_finList y, fun _ => List.mem_map.mpr ⟨g y, mem_finList (g y), hfg y⟩⟩) F
  have hnd := strictInc_nodup (strictInc_finList n)
  generalize finList n = xs at hnd
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x _ ih =>
    rcases List.pairwise_cons.mp hnd with ⟨hx, hrest⟩
    refine List.pairwise_cons.mpr ⟨fun y hy hfy => ?_, ih hrest⟩
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    have := congrArg g hfy; rw [hgf x, hgf z] at this
    exact hx z hz this

theorem filter_part_length {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x _ ih => cases hp : p x <;> simp [List.filter, hp] <;> omega

theorem filter_disjoint_length {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true → False) :
    (xs.filter p).length + (xs.filter q).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have ih' := ih (fun y hy => h y (List.Mem.tail _ hy))
    have hx := h x (List.Mem.head _)
    cases hp : p x <;> cases hq : q x <;>
      first | (simp [List.filter, hp, hq]; omega) | exact False.elim (hx hp hq)

theorem filter_subset_length {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have ih' := ih (fun y hy => h y (List.Mem.tail _ hy))
    have hx := h x (List.Mem.head _)
    cases hp : p x <;> cases hq : q x <;>
      first | (simp [List.filter, hp, hq]; omega) | (exfalso; have := hx hp; rw [hq] at this; cases this)

theorem filter_eq_of_subset_of_length_eq {α : Type} (xs : List α) (p q : α → Bool)
    (hsub : ∀ x ∈ xs, p x = true → q x = true)
    (hlen : (xs.filter p).length = (xs.filter q).length) :
    ∀ x ∈ xs, p x = q x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons x rest ih =>
    have hrest_sub := fun y hy => hsub y (List.Mem.tail _ hy)
    have hrest_le := filter_subset_length rest p q hrest_sub
    have hx := hsub x (List.Mem.head _)
    cases hp : p x <;> cases hq : q x
    · simp [List.filter, hp, hq] at hlen
      intro y hy; cases hy with | head => rw [hp, hq] | tail _ hy' => exact ih hrest_sub hlen y hy'
    · simp [List.filter, hp, hq] at hlen; omega
    · exfalso; have := hx hp; rw [hq] at this; cases this
    · simp [List.filter, hp, hq] at hlen
      intro y hy; cases hy with | head => rw [hp, hq] | tail _ hy' => exact ih hrest_sub (by omega) y hy'

theorem filter_lt_length (n a : Nat) (ha : a ≤ n) :
    ((finList n).filter (fun u : Fin n => decide (u.val < a))).length = a := by
  induction n generalizing a with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    cases a with
    | zero =>
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]; rfl
    | succ a' =>
      simp only [finList, List.filter]
      have h0 : decide ((0 : Nat) < a' + 1) = true := by simp
      rw [h0]; simp only [List.length_cons, List.filter_map]
      have hcomp : ((fun u : Fin (m + 1) => decide (u.val < a' + 1)) ∘
          (fun i : Fin m => (⟨i.val + 1, by omega⟩ : Fin (m + 1)))) =
          (fun i : Fin m => decide (i.val < a')) := by funext i; simp
      rw [hcomp, List.length_map, ih a' (by omega)]

def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: rest => rest.map (fun y => (x, y)) ++ orderedPairs rest

theorem two_mul_orderedPairs_length {α : Type} (xs : List α) :
    2 * (orderedPairs xs).length = xs.length * (xs.length - 1) := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons]
    have hmul : 2 * (rest.length + (orderedPairs rest).length) =
        2 * rest.length + 2 * (orderedPairs rest).length := by omega
    rw [hmul, ih]
    cases rest.length with
    | zero => simp
    | succ k =>
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]; grind

theorem mem_orderedPairs {α : Type} {xs : List α} {p : α × α}
    (hp : p ∈ orderedPairs xs) : p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => cases hp
  | cons _ _ ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, hy, rfl⟩ | hrest
    · exact ⟨List.Mem.head _, List.Mem.tail _ hy⟩
    · exact ⟨List.Mem.tail _ (ih hrest).1, List.Mem.tail _ (ih hrest).2⟩

theorem listSum_orderedPairs_filter {α : Type} (xs : List α) (q : α → Bool)
    (f : α × α → NNReal) :
    listSum (orderedPairs (xs.filter q)) f =
    listSum (orderedPairs xs) (fun (a, b) => if q a && q b then f (a, b) else NNReal.zero) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hq : q x with
    | true =>
      simp only [List.filter, hq, orderedPairs, listSum_append, listSum_map]
      rw [ih, listSum_filter]; rfl
    | false =>
      simp only [List.filter, hq, orderedPairs, listSum_append, listSum_map]
      rw [ih]
      have hz : listSum rest (fun y => if false && q y then f (x, y) else NNReal.zero) =
          NNReal.zero := listSum_zero (fun _ _ => rfl)
      rw [hz, NNReal.zero_add]

theorem two_mul_listSum_orderedPairs_symm {α : Type} [DecidableEq α]
    (xs : List α) (hnd : List.Pairwise (· ≠ ·) xs)
    (w : α → α → NNReal) (hsym : ∀ a b, w a b = w b a) :
    NNReal.ofNat 2 * listSum (orderedPairs xs) (fun (a, b) => w a b) =
    listSum xs (fun a => listSum xs (fun b => if a = b then NNReal.zero else w a b)) := by
  have h2 : ∀ z : NNReal, NNReal.ofNat 2 * z = z + z := fun z => by
    rw [NNReal.ofNat_add 1 1, NNReal.right_distrib, NNReal.one_mul]
  induction xs with
  | nil => simp [orderedPairs, NNReal.mul_zero]
  | cons x rest ih =>
    rcases List.pairwise_cons.mp hnd with ⟨hx, hrest⟩
    simp only [orderedPairs, listSum_append, listSum_map, listSum_cons, ↓reduceIte]
    rw [NNReal.zero_add, NNReal.left_distrib, ih hrest, h2 (listSum rest (fun y => w x y))]
    have hhead : listSum rest (fun b => if x = b then NNReal.zero else w x b) =
        listSum rest (fun y => w x y) :=
      listSum_congr fun y hy => by
        have hne : x ≠ y := hx y hy
        simp [hne]
    have htail : listSum rest (fun a =>
        (if a = x then NNReal.zero else w a x) +
        listSum rest (fun b => if a = b then NNReal.zero else w a b)) =
      listSum rest (fun y => w x y) +
      listSum rest (fun a => listSum rest (fun b => if a = b then NNReal.zero else w a b)) := by
      rw [listSum_add_distrib]; congr 1
      exact listSum_congr fun y hy => by
        have hne : y ≠ x := fun h => hx y hy h.symm
        simp [hne, hsym y x]
    rw [hhead, htail, NNReal.add_assoc]

def orderedTriples {α : Type} : List α → List (α × α × α)
  | [] => []
  | x :: rest => (orderedPairs rest).map (fun (y, z) => (x, y, z)) ++ orderedTriples rest

/-! ### 3. Simple Graphs, Degrees, Connected Triples, and `TSO(G)` -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

namespace SimpleGraph

def nbrs {n : Nat} (G : SimpleGraph n) (v : Fin n) : List (Fin n) :=
  (finList n).filter (fun u => G.adj v u)

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat := (G.nbrs v).length

def maxDegList {n : Nat} (G : SimpleGraph n) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => if G.deg v ≥ G.maxDegList vs then G.deg v else G.maxDegList vs

def maxDeg {n : Nat} (G : SimpleGraph n) : Nat := G.maxDegList (finList n)

theorem deg_le_maxDegList {n : Nat} (G : SimpleGraph n) (vs : List (Fin n)) :
    ∀ v ∈ vs, G.deg v ≤ G.maxDegList vs := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons _ _ ih =>
    intro v hv; simp only [maxDegList]
    cases hv with | head => split <;> omega | tail _ hv' => have := ih v hv'; split <;> omega

theorem deg_le_maxDeg {n : Nat} (G : SimpleGraph n) (v : Fin n) : G.deg v ≤ G.maxDeg :=
  G.deg_le_maxDegList (finList n) v (mem_finList v)

theorem exists_deg_eq_maxDegList {n : Nat} (G : SimpleGraph n) :
    ∀ (vs : List (Fin n)), vs ≠ [] → ∃ v ∈ vs, G.deg v = G.maxDegList vs
  | [], hne => absurd rfl hne
  | [v], _ => ⟨v, List.Mem.head _, by simp [maxDegList]⟩
  | v :: u :: rest, _ => by
    rcases G.exists_deg_eq_maxDegList (u :: rest) (by simp) with ⟨w, hw, hweq⟩
    unfold maxDegList
    by_cases h : G.deg v ≥ G.maxDegList (u :: rest)
    · refine ⟨v, List.Mem.head _, ?_⟩
      split
      · rfl
      · next hnot => exact absurd h hnot
    · refine ⟨w, List.Mem.tail _ hw, ?_⟩
      split
      · next hyes => exact absurd hyes h
      · exact hweq

theorem exists_maxDeg_vertex {n : Nat} (G : SimpleGraph n) (hn : 0 < n) :
    ∃ v : Fin n, G.deg v = G.maxDeg := by
  have hne : finList n ≠ [] := fun h => by have := finList_length n; rw [h] at this; simp at this; omega
  rcases G.exists_deg_eq_maxDegList (finList n) hne with ⟨v, _, hv⟩
  exact ⟨v, hv⟩

theorem deg_lt_order {n : Nat} (G : SimpleGraph n) (v : Fin n) : G.deg v < n := by
  dsimp [deg, nbrs]
  have hdisj : ((finList n).filter (fun u => G.adj v u)).length +
      ((finList n).filter (fun u => decide (u = v))).length ≤ (finList n).length :=
    filter_disjoint_length _ _ _ fun u _ hadj heq => by
      simp only [decide_eq_true_eq] at heq; subst heq; rw [G.loopless] at hadj; cases hadj
  have hmem : v ∈ (finList n).filter (fun u => decide (u = v)) :=
    List.mem_filter.mpr ⟨mem_finList v, by simp⟩
  have hv_pos : 1 ≤ ((finList n).filter (fun u => decide (u = v))).length := by
    cases h : (finList n).filter (fun u => decide (u = v)) with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => simp
  rw [finList_length] at hdisj; omega

def TriangleFree {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = true → False

/-- Induced 3-vertex connectivity via path reachability inside `{u, v, w}`. -/
def isConnectedTriple {n : Nat} (G : SimpleGraph n) (u v w : Fin n) : Bool :=
  (G.adj u v || (G.adj u w && G.adj w v)) && (G.adj u w || (G.adj u v && G.adj v w))

theorem isConnectedTriple_iff_two_edges {n : Nat} (G : SimpleGraph n) (u v w : Fin n) :
    G.isConnectedTriple u v w = true ↔
    ((G.adj u v && G.adj u w) || (G.adj u v && G.adj v w) || (G.adj u w && G.adj v w)) = true := by
  dsimp [isConnectedTriple]; rw [G.symm w v]
  cases G.adj u v <;> cases G.adj u w <;> cases G.adj v w <;> decide

def connectedTriples {n : Nat} (G : SimpleGraph n) : List (Fin n × Fin n × Fin n) :=
  (orderedTriples (finList n)).filter (fun (u, v, w) => G.isConnectedTriple u v w)

def tripleWeight {n : Nat} (G : SimpleGraph n) (u v w : Fin n) : NNReal :=
  NNReal.sqrt (NNReal.ofNat (G.deg u * G.deg u + G.deg v * G.deg v + G.deg w * G.deg w))

theorem tripleWeight_perm12 {n : Nat} (G : SimpleGraph n) (u v w : Fin n) :
    G.tripleWeight v u w = G.tripleWeight u v w := by dsimp [tripleWeight]; congr 2; omega
theorem tripleWeight_perm13 {n : Nat} (G : SimpleGraph n) (u v w : Fin n) :
    G.tripleWeight w u v = G.tripleWeight u v w := by dsimp [tripleWeight]; congr 2; omega
theorem tripleWeight_perm23 {n : Nat} (G : SimpleGraph n) (u v w : Fin n) :
    G.tripleWeight u w v = G.tripleWeight u v w := by dsimp [tripleWeight]; congr 2; omega

/-- **The Triplet Sombor Index** `TSO(G) = ∑_{{u,v,w} ∈ T(G)} √(d_u² + d_v² + d_w²)`. -/
def TSO {n : Nat} (G : SimpleGraph n) : NNReal :=
  listSum G.connectedTriples (fun (u, v, w) => G.tripleWeight u v w)

/-! ### 4. Exact Wedge-Sum Decomposition of `TSO(G)` for Triangle-Free Graphs -/

private theorem triples_eq_wedges_on {n : Nat} (G : SimpleGraph n) (htf : G.TriangleFree)
    (xs : List (Fin n)) :
    listSum (orderedTriples xs)
      (fun (u, v, w) => if G.isConnectedTriple u v w then G.tripleWeight u v w else NNReal.zero) =
    listSum xs (fun c => listSum (orderedPairs xs)
      (fun (a, b) => if G.adj c a && G.adj c b then G.tripleWeight c a b else NNReal.zero)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [orderedTriples, listSum_append, listSum_map, listSum_cons, orderedPairs]
    have hx_head : listSum rest (fun y =>
        if G.adj x x && G.adj x y then G.tripleWeight x x y else NNReal.zero) = NNReal.zero :=
      listSum_zero fun _ _ => by simp [G.loopless x]
    rw [hx_head, NNReal.zero_add, listSum_add_distrib rest, ← ih, ← NNReal.add_assoc]; congr 1
    have hdouble : ∀ zs : List (Fin n),
        listSum zs (fun c => listSum zs (fun y =>
          if G.adj c x && G.adj c y then G.tripleWeight c x y else NNReal.zero)) =
        listSum (orderedPairs zs) (fun (y, z) =>
          (if G.adj y x && G.adj y z then G.tripleWeight y x z else NNReal.zero) +
          (if G.adj z x && G.adj z y then G.tripleWeight z x y else NNReal.zero)) := by
      intro zs; induction zs with
      | nil => rfl
      | cons z tail ihz =>
        simp only [listSum_cons, orderedPairs, listSum_append, listSum_map]
        have hdiag : (if G.adj z x && G.adj z z then G.tripleWeight z x z else NNReal.zero) =
            NNReal.zero := by simp [G.loopless z]
        rw [hdiag, NNReal.zero_add, listSum_add_distrib tail, ihz, ← NNReal.add_assoc,
            ← listSum_add_distrib]
    rw [hdouble rest, ← listSum_add_distrib]
    apply listSum_congr; rintro ⟨y, z⟩ _
    simp only [isConnectedTriple, G.symm y x, G.symm z x, G.symm z y,
               G.tripleWeight_perm12 x y z, G.tripleWeight_perm13 x y z]
    cases hxy : G.adj x y <;> cases hxz : G.adj x z <;> cases hyz : G.adj y z <;>
      first
        | exact False.elim (htf x y z hxy hyz hxz)
        | simp [NNReal.zero_add, NNReal.add_zero]

theorem tso_eq_wedge_sum {n : Nat} (G : SimpleGraph n) (htf : G.TriangleFree) :
    G.TSO = listSum (finList n) (fun v =>
      listSum (orderedPairs (G.nbrs v)) (fun (u, w) => G.tripleWeight v u w)) := by
  dsimp [TSO, connectedTriples]
  rw [listSum_filter, triples_eq_wedges_on G htf (finList n)]
  apply listSum_congr; intro v _
  dsimp [nbrs]
  rw [listSum_orderedPairs_filter]

/-! ### 5. Complete Bipartite Graphs `K_{a, n-a}` and Graph Isomorphism -/

def completeBipartite (n a : Nat) : SimpleGraph n where
  adj := fun u v => decide (u.val < a) != decide (v.val < a)
  symm := fun u v => by cases decide (u.val < a) <;> cases decide (v.val < a) <;> rfl
  loopless := fun u => by cases decide (u.val < a) <;> rfl

theorem completeBipartite_triangleFree (n a : Nat) : (completeBipartite n a).TriangleFree := by
  intro u v w huv hvw huw
  dsimp [completeBipartite] at huv hvw huw; revert huv hvw huw
  cases decide (u.val < a) <;> cases decide (v.val < a) <;> cases decide (w.val < a) <;> decide

def GraphIso {n : Nat} (G H : SimpleGraph n) : Prop :=
  ∃ (f g : Fin n → Fin n),
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ (∀ u v, G.adj u v = H.adj (f u) (f v))

theorem graphIso_symm {n : Nat} {G H : SimpleGraph n} (h : GraphIso G H) : GraphIso H G := by
  rcases h with ⟨f, g, hgf, hfg, hadj⟩
  refine ⟨g, f, hfg, hgf, fun u v => ?_⟩
  have := hadj (g u) (g v); rw [hfg u, hfg v] at this; exact this.symm

theorem graphIso_trans {n : Nat} {G H K : SimpleGraph n}
    (h1 : GraphIso G H) (h2 : GraphIso H K) : GraphIso G K := by
  rcases h1 with ⟨f1, g1, hgf1, hfg1, hadj1⟩
  rcases h2 with ⟨f2, g2, hgf2, hfg2, hadj2⟩
  exact ⟨fun x => f2 (f1 x), fun z => g1 (g2 z),
    fun x => by dsimp; rw [hgf2, hgf1],
    fun z => by dsimp; rw [hfg1, hfg2],
    fun u v => by dsimp; rw [hadj1, hadj2]⟩

theorem graphIso_triangleFree {n : Nat} {G H : SimpleGraph n}
    (hiso : GraphIso G H) (htf : G.TriangleFree) : H.TriangleFree := by
  rcases hiso with ⟨_, g, _, hfg, hadj⟩
  intro u v w huv hvw huw
  exact htf (g u) (g v) (g w)
    (by rw [hadj, hfg, hfg]; exact huv)
    (by rw [hadj, hfg, hfg]; exact hvw)
    (by rw [hadj, hfg, hfg]; exact huw)

theorem graphIso_deg {n : Nat} {G H : SimpleGraph n}
    (f g : Fin n → Fin n) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    (hadj : ∀ u v, G.adj u v = H.adj (f u) (f v)) (u : Fin n) :
    G.deg u = H.deg (f u) := by
  apply NNReal.ofNat_inj
  have deg_as_sum : ∀ (K : SimpleGraph n) (x : Fin n),
      NNReal.ofNat (K.deg x) =
      listSum (finList n) (fun w => if K.adj x w then NNReal.ofNat 1 else NNReal.zero) := by
    intro K x; dsimp [deg, nbrs]
    have hc := listSum_const ((finList n).filter (fun w => K.adj x w)) (NNReal.ofNat 1)
    rw [NNReal.mul_one] at hc; rw [← hc, listSum_filter]
  rw [deg_as_sum G u, deg_as_sum H (f u)]
  have hbij := listSum_fin_bijection f g hgf hfg
    (fun w => if H.adj (f u) w then NNReal.ofNat 1 else NNReal.zero)
  rw [← hbij]
  exact listSum_congr fun v _ => by rw [hadj u v]

theorem tso_eq_of_graphIso_triangleFree {n : Nat} {G H : SimpleGraph n}
    (htf : G.TriangleFree) (hiso : GraphIso G H) : G.TSO = H.TSO := by
  have htfH : H.TriangleFree := graphIso_triangleFree hiso htf
  rcases hiso with ⟨f, g, hgf, hfg, hadj⟩
  have hdeg := graphIso_deg f g hgf hfg hadj
  have htwo_pos : NNReal.zero < NNReal.ofNat 2 :=
    NNReal.ofNat_lt_iff.mpr (by omega : 0 < 2)
  suffices h2eq : NNReal.ofNat 2 * G.TSO = NNReal.ofNat 2 * H.TSO by
    exact Classical.byContradiction fun hne => by
      rcases NNReal.le_total G.TSO H.TSO with hle | hge
      · have := NNReal.mul_lt_mul_of_pos_left ⟨hle, fun h => hne (NNReal.le_antisymm hle h)⟩ htwo_pos
        rw [h2eq] at this; exact NNReal.lt_irrefl _ this
      · have := NNReal.mul_lt_mul_of_pos_left ⟨hge, fun h => hne (NNReal.le_antisymm h hge)⟩ htwo_pos
        rw [h2eq] at this; exact NNReal.lt_irrefl _ this
  have expand2 : ∀ (K : SimpleGraph n), K.TriangleFree →
      NNReal.ofNat 2 * K.TSO =
      listSum (finList n) (fun c => listSum (finList n) (fun a => listSum (finList n) (fun b =>
        if a = b then NNReal.zero
        else if K.adj c a && K.adj c b then K.tripleWeight c a b else NNReal.zero))) := by
    intro K hK; rw [tso_eq_wedge_sum K hK, listSum_mul_left]
    apply listSum_congr; intro c _; dsimp [nbrs]; rw [listSum_orderedPairs_filter]
    exact two_mul_listSum_orderedPairs_symm (finList n) (strictInc_nodup (strictInc_finList n))
      (fun a b => if K.adj c a && K.adj c b then K.tripleWeight c a b else NNReal.zero)
      (fun a b => by
        cases K.adj c a <;> cases K.adj c b <;> simp [K.tripleWeight_perm23 c a b])
  rw [expand2 G htf, expand2 H htfH]; symm
  rw [← listSum_fin_bijection f g hgf hfg]; apply listSum_congr; intro c _
  rw [← listSum_fin_bijection f g hgf hfg]; apply listSum_congr; intro a _
  rw [← listSum_fin_bijection f g hgf hfg]; apply listSum_congr; intro b _
  by_cases hab : a = b
  · simp [hab]
  · have hfab : f a ≠ f b := fun h => hab (by have := congrArg g h; rwa [hgf, hgf] at this)
    simp only [hab, hfab, ↓reduceIte]
    rw [← hadj c a, ← hadj c b]; dsimp [tripleWeight]; rw [← hdeg c, ← hdeg a, ← hdeg b]

private def indexOfFin {n : Nat} (x : Fin n) : List (Fin n) → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else indexOfFin x ys + 1

private theorem indexOfFin_lt {n : Nat} (x : Fin n) (xs : List (Fin n)) (h : x ∈ xs) :
    indexOfFin x xs < xs.length := by
  induction xs with
  | nil => cases h
  | cons y _ ih =>
    simp only [indexOfFin, List.length_cons]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      cases h with | head => exact absurd rfl hxy | tail _ hy => have := ih hy; omega

private theorem getElem_indexOfFin {n : Nat} (x : Fin n) (xs : List (Fin n)) (h : x ∈ xs) :
    xs[indexOfFin x xs]'(indexOfFin_lt x xs h) = x := by
  induction xs with
  | nil => cases h
  | cons y _ ih =>
    by_cases hxy : x = y
    · subst hxy; simp [indexOfFin]
    · cases h with
      | head => exact absurd rfl hxy
      | tail _ hy => simp only [indexOfFin, hxy, ↓reduceIte, List.getElem_cons_succ]; exact ih hy

private theorem indexOfFin_getElem {n : Nat} (xs : List (Fin n)) (hnodup : List.Pairwise (· ≠ ·) xs)
    (i : Nat) (hi : i < xs.length) :
    indexOfFin (xs[i]'hi) xs = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hne, hrest⟩
    cases i with
    | zero => simp [indexOfFin]
    | succ j =>
      have hj : j < ys.length := by simp at hi; omega
      have hnej : ys[j]'hj ≠ y := fun heq => hne y (heq ▸ List.getElem_mem hj) rfl
      simp [List.getElem_cons_succ, indexOfFin, hnej, ih hrest j hj]

theorem graphIso_completeBipartite_of_bipartition {n a : Nat} (G : SimpleGraph n)
    (p : Fin n → Bool) (hlen : ((finList n).filter p).length = a)
    (hadj : ∀ u v : Fin n, G.adj u v = (p u != p v)) :
    GraphIso G (completeBipartite n a) := by
  let S := (finList n).filter p
  let R := (finList n).filter (fun x => !p x)
  let order := S ++ R
  have hlen_order : order.length = n := by
    dsimp [order, S, R]; rw [List.length_append, filter_part_length, finList_length]
  have hmem_order : ∀ x : Fin n, x ∈ order := fun x => by
    dsimp [order, S, R]; rw [List.mem_append, List.mem_filter, List.mem_filter]
    cases hp : p x with
    | true => exact Or.inl ⟨mem_finList x, rfl⟩
    | false => exact Or.inr ⟨mem_finList x, rfl⟩
  have hnodup_order : List.Pairwise (· ≠ ·) order := by
    rw [List.pairwise_append]
    refine ⟨strictInc_nodup (strictInc_filter (strictInc_finList n) p),
            strictInc_nodup (strictInc_filter (strictInc_finList n) _),
            fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx' := (List.mem_filter.mp hx).2; have hy' := (List.mem_filter.mp hy).2
    rw [hx'] at hy'; simp at hy'
  let f : Fin n → Fin n := fun x =>
    ⟨indexOfFin x order, by have := indexOfFin_lt x order (hmem_order x); omega⟩
  let g : Fin n → Fin n := fun i => order[i.val]'(by have := i.isLt; omega)
  have hfg : ∀ i : Fin n, f (g i) = i := fun i =>
    Fin.ext (indexOfFin_getElem order hnodup_order i.val (by have := i.isLt; omega))
  have hgf : ∀ x : Fin n, g (f x) = x := fun x =>
    getElem_indexOfFin x order (hmem_order x)
  have hp_iff : ∀ i : Fin n, p (g i) = decide (i.val < a) := fun i => by
    dsimp [g, order]
    by_cases hi : i.val < S.length
    · rw [List.getElem_append_left hi, (List.mem_filter.mp (List.getElem_mem hi)).2]
      rw [hlen] at hi; simp [hi]
    · rw [List.getElem_append_right (by omega : S.length ≤ i.val)]
      have hiR : i.val - S.length < R.length := by
        have hsum : S.length + R.length = n := by
          dsimp [order] at hlen_order; rwa [List.length_append] at hlen_order
        have := i.isLt; omega
      have hpR := (List.mem_filter.mp (List.getElem_mem hiR)).2
      rw [hlen] at hi
      cases hpx : p (R[i.val - S.length]'hiR) with
      | true => rw [hpx] at hpR; simp at hpR
      | false => simp [hi]
  refine ⟨f, g, hgf, hfg, fun u v => ?_⟩
  rw [hadj u v]; dsimp [completeBipartite]
  have hu := hp_iff (f u); rw [hgf u] at hu
  have hv := hp_iff (f v); rw [hgf v] at hv
  rw [hu, hv]

theorem completeBipartite_symm_iso (n a : Nat) (ha : a ≤ n) :
    GraphIso (completeBipartite n a) (completeBipartite n (n - a)) := by
  apply graphIso_completeBipartite_of_bipartition (completeBipartite n a)
    (fun v => !decide (v.val < a))
  · have hp := filter_part_length (finList n) (fun v => decide (v.val < a))
    rw [finList_length, filter_lt_length n a ha] at hp; omega
  · intro u v; dsimp [completeBipartite]
    cases decide (u.val < a) <;> cases decide (v.val < a) <;> rfl

theorem completeBipartite_deg (n a : Nat) (ha : a ≤ n) (v : Fin n) :
    (completeBipartite n a).deg v = if v.val < a then n - a else a := by
  have hS := filter_lt_length n a ha
  have hR : ((finList n).filter (fun u : Fin n => !decide (u.val < a))).length = n - a := by
    have hp := filter_part_length (finList n) (fun u : Fin n => decide (u.val < a))
    rw [finList_length, hS] at hp; omega
  dsimp [deg, nbrs, completeBipartite]
  by_cases hv : v.val < a
  · have hfn : (fun u : Fin n => (decide (v.val < a) != decide (u.val < a))) =
        (fun u : Fin n => !decide (u.val < a)) := by funext u; simp [hv]
    rw [hfn, hR]; simp [hv]
  · have hfn : (fun u : Fin n => (decide (v.val < a) != decide (u.val < a))) =
        (fun u : Fin n => decide (u.val < a)) := by funext u; simp [hv]
    rw [hfn, hS]; simp [hv]

end SimpleGraph
end TripletSombor
