import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The level inequality for split polygons

`SplitPolygons.level_form` is Conjecture 23 of *Localized Erdős–Szekeres inequalities for
convex polygons* (Tarab AI, version 1.0.0, 19 December 2026), for every two-colouring of the
triples of a finite linear order. `SplitPolygons.level_form_plus` is the one-sided strengthening. -/

namespace SplitPolygons
open Finset

variable {α : Type*} [LinearOrder α]

/-- `P S p q i j m`: a positive path in `S` with first edge `p q`, last edge `i j`, `m` edges. -/
inductive P (pos : α → α → α → Prop) (S : Finset α) : α → α → α → α → ℕ → Prop
  | one {i j} : i ∈ S → j ∈ S → i < j → P pos S i j i j 1
  | step {p q i j k m} : P pos S p q i j m → k ∈ S → j < k → pos i j k → P pos S p q j k (m + 1)

namespace P
variable {pos : α → α → α → Prop} {S T : Finset α} {p q i j : α} {m : ℕ}

theorem mono (h : P pos S p q i j m) (st : S ⊆ T) : P pos T p q i j m := by
  induction h with
  | one hi hj ij => exact .one (st hi) (st hj) ij
  | step _ hk jk t ih => exact .step ih (st hk) jk t

theorem last (h : P pos S p q i j m) : i ∈ S ∧ j ∈ S ∧ i < j := by
  cases h with
  | one hi hj ij => exact ⟨hi,hj,ij⟩
  | step h hk jk _ => cases h with
    | one _ hj _ => exact ⟨hj,hk,jk⟩
    | step _ hj _ _ => exact ⟨hj,hk,jk⟩

theorem first (h : P pos S p q i j m) : p ∈ S ∧ q ∈ S ∧ p < q ∧ 1 ≤ m := by
  induction h with
  | one hi hj ij => exact ⟨hi,hj,ij,le_rfl⟩
  | step _ _ _ _ ih => exact ⟨ih.1,ih.2.1,ih.2.2.1,by omega⟩

theorem grow {x : α → α → ℕ} (h : P pos S p q i j m)
    (gx : ∀ h ∈ S, ∀ i ∈ S, ∀ j ∈ S, h < i → i < j → pos h i j → x h i < x i j) :
    x p q + m ≤ x i j + 1 := by
  induction h with
  | one => omega
  | step h hk jk t ih =>
    have := gx _ h.last.1 _ h.last.2.1 _ hk h.last.2.2 jk t
    omega
end P

/-- Labelled diagrams with budgets. `D v` is a down-set of pairs of positive integers with
width `c v` and height `b v`. -/
structure Board (pos : α → α → α → Prop) (S : Finset α) (D : α → ℕ → ℕ → Prop)
    (c b a : α → ℕ) (x y : α → α → ℕ) : Prop where
  posD : ∀ v ∈ S, ∀ r t, D v r t → 1 ≤ r ∧ 1 ≤ t
  down : ∀ v ∈ S, ∀ r t r' t', D v r t → 1 ≤ r' → r' ≤ r → 1 ≤ t' → t' ≤ t → D v r' t'
  size : ∀ v ∈ S, ∀ r t, D v r t → r ≤ c v ∧ t ≤ b v
  wide : ∀ v ∈ S, 1 ≤ c v → D v (c v) 1
  tall : ∀ v ∈ S, 1 ≤ b v → D v 1 (b v)
  bud : ∀ v ∈ S, c v + b v ≤ a v ∧ 1 ≤ a v
  mem : ∀ i ∈ S, ∀ j ∈ S, i < j → D j (x i j) (y i j)
  out : ∀ i ∈ S, ∀ j ∈ S, i < j → ¬ D i (x i j) (y i j)
  gx : ∀ h ∈ S, ∀ i ∈ S, ∀ j ∈ S, h < i → i < j → pos h i j → x h i < x i j
  gy : ∀ h ∈ S, ∀ i ∈ S, ∀ j ∈ S, h < i → i < j → ¬ pos h i j → y h i < y i j
  path : ∀ p q i j m, P pos S p q i j m → x p q + m + b j ≤ a p + 1

/-- The summand, with the convention that a binomial coefficient below its range is zero. -/
def term (K L a c : ℕ) : ℕ := if c ≤ L ∧ a ≤ K then (K - a).choose (L - c) else 0

namespace Board
variable {pos : α → α → α → Prop} {S T : Finset α} {D : α → ℕ → ℕ → Prop}
  {c b a : α → ℕ} {x y : α → α → ℕ}

theorem mono (B : Board pos S D c b a x y) (st : T ⊆ S) : Board pos T D c b a x y where
  posD v hv := B.posD v (st hv)
  down v hv := B.down v (st hv)
  size v hv := B.size v (st hv)
  wide v hv := B.wide v (st hv)
  tall v hv := B.tall v (st hv)
  bud v hv := B.bud v (st hv)
  mem i hi j hj := B.mem i (st hi) j (st hj)
  out i hi j hj := B.out i (st hi) j (st hj)
  gx h hh i hi j hj := B.gx h (st hh) i (st hi) j (st hj)
  gy h hh i hi j hj := B.gy h (st hh) i (st hi) j (st hj)
  path p q i j m h := B.path p q i j m (h.mono st)

theorem lt_budget (B : Board pos S D c b a x y) {v : α} (hv : v ∈ S) : c v < a v := by
  have h := B.bud v hv
  rcases Nat.eq_zero_or_pos (c v) with z | z
  · omega
  have := (B.size v hv _ _ (B.wide v hv z)).2
  omega

/-- At most one vertex has an empty diagram. -/
theorem empty_unique (B : Board pos S D c b a x y) :
    (S.filter (fun v => c v = 0)).card ≤ 1 := by
  rw [card_le_one]
  have key : ∀ u ∈ S, ∀ v ∈ S, c v = 0 → ¬ u < v := by
    intro u hu v hv z lt
    have m := B.mem u hu v hv lt
    have := B.posD v hv _ _ m
    have := B.size v hv _ _ m
    omega
  intro u hu v hv
  simp only [mem_filter] at hu hv
  exact le_antisymm (not_lt.mp (key v hv.1 u hu.1 hu.2)) (not_lt.mp (key u hu.1 v hv.1 hv.2))

end Board

section Step
variable {pos : α → α → α → Prop} {S : Finset α} {D : α → ℕ → ℕ → Prop}
  {c b a : α → ℕ} {x y : α → α → ℕ} {L d : ℕ}

/-- The narrow vertices. -/
def narrow (S : Finset α) (c a : α → ℕ) (L d : ℕ) : Finset α :=
  S.filter (fun v => c v < L ∧ a v ≤ c v + d)

/-- The vertices of width `L` and height `d`. -/
def broad (S : Finset α) (c b : α → ℕ) (L d : ℕ) : Finset α :=
  S.filter (fun v => c v = L ∧ b v = d)

/-- Candidates for the lowered label on an edge between two broad vertices. -/
def Cand (pos : α → α → α → Prop) (A T : Finset α) (x : α → α → ℕ) (i j : α) (r : ℕ) : Prop :=
  r + 1 = x i j ∨ ∃ p q m, p ∈ A ∧ P pos T p q i j m ∧ r + 1 = x p q + m

open Classical in
/-- The lowered label: the largest candidate, which never exceeds `N`. -/
noncomputable def low (pos : α → α → α → Prop) (A E T : Finset α) (x : α → α → ℕ) (N : ℕ)
    (i j : α) : ℕ :=
  if i ∈ E ∧ j ∈ E then Nat.findGreatest (Cand pos A T x i j) N else x i j

omit [LinearOrder α] in
theorem sdisj {v : α} (hA : v ∈ narrow S c a L d) (hB : v ∈ broad S c b L d) : False := by
  simp only [narrow,broad,mem_filter] at hA hB
  omega

/-- The reduction from level `L` to level `L-1`. -/
theorem reduce (B : Board pos S D c b a x y) (hL : 2 ≤ L) (hd : 1 ≤ d) :
    ∃ D' c' b' a' x' y', Board pos (narrow S c a L d ∪ broad S c b L d) D' c' b' a' x' y' ∧
      (∀ v ∈ narrow S c a L d, c' v = c v ∧ a' v = a v) ∧
      (∀ v ∈ broad S c b L d, c' v = L - 1 ∧ a' v = L + d - 1) := by
  classical
  set A := narrow S c a L d with hA
  set E := broad S c b L d with hE
  set T := A ∪ E with hT
  have As : ∀ v ∈ A, v ∈ S ∧ c v < L ∧ a v ≤ c v + d := fun v h => by
    simpa [hA,narrow] using h
  have Es : ∀ v ∈ E, v ∈ S ∧ c v = L ∧ b v = d := fun v h => by
    simpa [hE,broad] using h
  have AE : ∀ v, v ∈ A → v ∉ E := fun v h g => sdisj h g
  have Ts : T ⊆ S := by
    intro v h
    rcases mem_union.mp h with h | h
    · exact (As v h).1
    exact (Es v h).1
  have B0 := B.mono Ts
  have At : A ⊆ T := subset_union_left
  have Et : E ⊆ T := subset_union_right
  -- the first column of a broad vertex is full, so labels between broad vertices are at least 2
  have two : ∀ i ∈ E, ∀ j ∈ E, i < j → 2 ≤ x i j := by
    intro i hi j hj ij
    obtain ⟨is,ci,bi⟩ := Es i hi
    obtain ⟨js,cj,bj⟩ := Es j hj
    have m := B.mem i is j js ij
    have p := B.posD j js _ _ m
    have s := B.size j js _ _ m
    by_contra! lt
    have x1 : x i j = 1 := by omega
    refine B.out i is j js ij ?_
    rw [x1]
    exact B.down i is 1 (b i) 1 (y i j) (B.tall i is (by omega)) le_rfl le_rfl p.2 (by omega)
  have leL : ∀ i ∈ T, ∀ j ∈ E, i < j → x i j ≤ L := by
    intro i hi j hj ij
    have := B.size j (Es j hj).1 _ _ (B.mem i (Ts hi) j (Es j hj).1 ij)
    have := (Es j hj).2.1
    omega
  -- a path that starts at a narrow vertex and ends at a broad one stays below L
  have start : ∀ p ∈ A, ∀ q i j m, P pos T p q i j m → j ∈ E → x p q + m ≤ L := by
    intro p hp q i j m h hj
    have h1 := B0.path p q i j m h
    have := As p hp
    have := Es j hj
    omega
  have candN : ∀ i ∈ E, ∀ j ∈ E, i < j → ∀ r, Cand pos A T x i j r → r ≤ L - 1 := by
    intro i hi j hj ij r h
    rcases h with h | ⟨p,q,m,hp,hP,h⟩
    · have := leL i (Et hi) j hj ij
      omega
    have := start p hp q i j m hP hj
    omega
  let x' := low pos A E T x (L-1)
  have xun : ∀ i j, ¬ (i ∈ E ∧ j ∈ E) → x' i j = x i j := fun i j h => by
    simp only [x',low,ite_eq_right h]
  have xin : ∀ i ∈ E, ∀ j ∈ E, x' i j = Nat.findGreatest (Cand pos A T x i j) (L-1) :=
    fun i hi j hj => by simp only [x',low,ite_eq_left (And.intro hi hj)]
  have xge : ∀ i ∈ E, ∀ j ∈ E, i < j → ∀ r, Cand pos A T x i j r → r ≤ x' i j := by
    intro i hi j hj ij r h
    rw [xin i hi j hj]
    exact Nat.le_findGreatest (candN i hi j hj ij r h) h
  have xca : ∀ i ∈ E, ∀ j ∈ E, i < j → Cand pos A T x i j (x' i j) := by
    intro i hi j hj ij
    have c1 : Cand pos A T x i j (x i j - 1) := .inl (by have := two i hi j hj ij; omega)
    rw [xin i hi j hj]
    exact Nat.findGreatest_spec (candN i hi j hj ij _ c1) c1
  have xle : ∀ i ∈ T, ∀ j ∈ T, i < j → x' i j ≤ x i j := by
    intro i hi j hj ij
    by_cases h : i ∈ E ∧ j ∈ E
    · rcases xca i h.1 j h.2 ij with g | ⟨p,q,m,hp,hP,g⟩
      · omega
      have := hP.grow B0.gx
      omega
    exact (xun i j h).le
  have xN : ∀ i ∈ T, ∀ j ∈ E, i < j → x' i j ≤ L - 1 := by
    intro i hi j hj ij
    by_cases h : i ∈ E
    · exact candN i h j hj ij _ (xca i h j hj ij)
    rw [xun i j (fun g => h g.1)]
    have iA : i ∈ A := (mem_union.mp hi).resolve_right h
    have := start i iA j i j 1 (.one hi (Et hj) ij) hj
    omega
  have xpos : ∀ i ∈ T, ∀ j ∈ T, i < j → 1 ≤ x' i j := by
    intro i hi j hj ij
    by_cases h : i ∈ E ∧ j ∈ E
    · have t := two i h.1 j h.2 ij
      have := xge i h.1 j h.2 ij (x i j - 1) (.inl (by omega))
      omega
    rw [xun i j h]
    exact (B0.posD j hj _ _ (B0.mem i hi j hj ij)).1
  have ypos : ∀ i ∈ T, ∀ j ∈ T, i < j → 1 ≤ y i j := fun i hi j hj ij =>
    (B0.posD j hj _ _ (B0.mem i hi j hj ij)).2
  -- growth of the new labels
  have gx' : ∀ h ∈ T, ∀ i ∈ T, ∀ j ∈ T, h < i → i < j → pos h i j → x' h i < x' i j := by
    intro h hh i hi j hj hi' ij t
    have old := B0.gx h hh i hi j hj hi' ij t
    by_cases g : i ∈ E ∧ j ∈ E
    · by_cases k : h ∈ E
      · rcases xca h k i g.1 hi' with e | ⟨p,q,m,hp,hP,e⟩
        · have := xge i g.1 j g.2 ij (x i j - 1) (.inl (by omega))
          omega
        have := xge i g.1 j g.2 ij (x' h i + 1)
          (.inr ⟨p,q,m+1,hp,hP.step hj ij t,by omega⟩)
        omega
      rw [xun h i (fun e => k e.1)]
      have hA' : h ∈ A := (mem_union.mp hh).resolve_right k
      have := xge i g.1 j g.2 ij (x h i + 1)
        (.inr ⟨h,i,2,hA',(P.one hh hi hi').step hj ij t,by omega⟩)
      omega
    rw [xun i j g]
    exact (xle h hh i hi hi').trans_lt old
  let D' : α → ℕ → ℕ → Prop := fun v r t =>
    if v ∈ E then 1 ≤ r ∧ 1 ≤ t ∧
      ((r ≤ L-1 ∧ t = 1) ∨ (∃ h ∈ T, h < v ∧ r ≤ x' h v ∧ t ≤ y h v) ∨ (r = 1 ∧ False))
    else D v r t
  let b' : α → ℕ := fun v => if v ∈ E then
    max 1 (((T.filter (· < v)).sup (fun h => y h v))) else b v
  let c' : α → ℕ := fun v => if v ∈ E then L-1 else c v
  let a' : α → ℕ := fun v => if v ∈ E then L+d-1 else a v
  have Dn : ∀ v, v ∉ E → D' v = D v := fun v h => by funext r t; simp only [D',ite_eq_right h]
  have De : ∀ v ∈ E, ∀ r t, D' v r t ↔ 1 ≤ r ∧ 1 ≤ t ∧
      ((r ≤ L-1 ∧ t = 1) ∨ (∃ h ∈ T, h < v ∧ r ≤ x' h v ∧ t ≤ y h v)) := fun v h r t => by
    simp only [D',ite_eq_left h,and_false,or_false]
  have be : ∀ v ∈ E, b' v = max 1 ((T.filter (· < v)).sup (fun h => y h v)) := fun v h => by
    simp only [b',ite_eq_left h]
  have bn : ∀ v, v ∉ E → b' v = b v := fun v h => by simp only [b',ite_eq_right h]
  have ce : ∀ v ∈ E, c' v = L-1 := fun v h => by simp only [c',ite_eq_left h]
  have cn : ∀ v, v ∉ E → c' v = c v := fun v h => by simp only [c',ite_eq_right h]
  have ae : ∀ v ∈ E, a' v = L+d-1 := fun v h => by simp only [a',ite_eq_left h]
  have an : ∀ v, v ∉ E → a' v = a v := fun v h => by simp only [a',ite_eq_right h]
  have ble : ∀ v ∈ T, b' v ≤ b v := by
    intro v hv
    by_cases h : v ∈ E
    · obtain ⟨vs,_,bv⟩ := Es v h
      rw [be v h,bv]
      refine max_le hd (Finset.sup_le ?_)
      intro u hu
      obtain ⟨ut,uv⟩ := mem_filter.mp hu
      have := (B.size v vs _ _ (B.mem u (Ts ut) v vs uv)).2
      omega
    exact (bn v h).le
  have dims : ∀ v ∈ T, c' v + b' v ≤ L + d - 1 := by
    intro v hv
    have h1 := ble v hv
    by_cases h : v ∈ E
    · have := Es v h
      rw [ce v h]
      omega
    have := As v ((mem_union.mp hv).resolve_right h)
    have := (B0.bud v hv).1
    rw [cn v h]
    omega
  have size' : ∀ v ∈ T, ∀ r t, D' v r t → r ≤ c' v ∧ t ≤ b' v := by
    intro v hv r t h
    by_cases g : v ∈ E
    · rw [ce v g,be v g]
      obtain ⟨_,_,h | ⟨u,hu,uv,hr,ht⟩⟩ := (De v g r t).mp h
      · exact ⟨h.1,h.2.le.trans (le_max_left _ _)⟩
      refine ⟨hr.trans (xN u hu v g uv),ht.trans (le_max_of_le_right ?_)⟩
      exact Finset.le_sup (f := fun h => y h v) (mem_filter.mpr ⟨hu,uv⟩)
    rw [cn v g,bn v g]
    rw [Dn v g] at h
    exact B0.size v hv r t h
  have mem' : ∀ i ∈ T, ∀ j ∈ T, i < j → D' j (x' i j) (y i j) := by
    intro i hi j hj ij
    by_cases g : j ∈ E
    · exact (De j g _ _).mpr ⟨xpos i hi j hj ij,ypos i hi j hj ij,.inr ⟨i,hi,ij,le_rfl,le_rfl⟩⟩
    rw [Dn j g,xun i j (fun h => g h.2)]
    exact B0.mem i hi j hj ij
  refine ⟨D',c',b',a',x',y,⟨?_,?_,size',?_,?_,?_,mem',?_,gx',B0.gy,?_⟩,?_,?_⟩
  · intro v hv r t h
    by_cases g : v ∈ E
    · have := (De v g r t).mp h
      exact ⟨this.1,this.2.1⟩
    rw [Dn v g] at h
    exact B0.posD v hv r t h
  · intro v hv r t r' t' h r1 rr t1 tt
    by_cases g : v ∈ E
    · obtain ⟨_,_,h | ⟨u,hu,uv,hr,ht⟩⟩ := (De v g r t).mp h
      · exact (De v g r' t').mpr ⟨r1,t1,.inl ⟨by omega,by omega⟩⟩
      exact (De v g r' t').mpr ⟨r1,t1,.inr ⟨u,hu,uv,by omega,by omega⟩⟩
    rw [Dn v g] at h ⊢
    exact B0.down v hv r t r' t' h r1 rr t1 tt
  · intro v hv h
    by_cases g : v ∈ E
    · rw [ce v g]
      exact (De v g _ _).mpr ⟨by omega,le_rfl,.inl ⟨le_rfl,rfl⟩⟩
    rw [cn v g] at h ⊢
    rw [Dn v g]
    exact B0.wide v hv h
  · intro v hv h
    by_cases g : v ∈ E
    · rcases Nat.eq_or_lt_of_le (show 1 ≤ b' v by rw [be v g]; exact le_max_left _ _) with e | lt
      · rw [← e]
        exact (De v g _ _).mpr ⟨le_rfl,le_rfl,.inl ⟨by omega,rfl⟩⟩
      have e : b' v = (T.filter (· < v)).sup (fun h => y h v) := by
        rw [be v g] at lt ⊢
        omega
      have ne : (T.filter (· < v)).Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty.mp hn,sup_empty] at e
        simp only [bot_eq_zero'] at e
        omega
      obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ ne (fun h => y h v)
      obtain ⟨ut,uv⟩ := mem_filter.mp hu
      refine (De v g _ _).mpr ⟨le_rfl,h,.inr ⟨u,ut,uv,xpos u ut v hv uv,?_⟩⟩
      rw [e,eu]
    rw [bn v g] at h ⊢
    rw [Dn v g]
    exact B0.tall v hv h
  · intro v hv
    by_cases g : v ∈ E
    · have := dims v hv
      rw [ae v g]
      exact ⟨this,by omega⟩
    rw [cn v g,bn v g,an v g]
    exact B0.bud v hv
  · intro i hi j hj ij h
    by_cases g : i ∈ E
    · obtain ⟨_,_,h | ⟨u,hu,ui,hr,ht⟩⟩ := (De i g _ _).mp h
      · -- the extra cell: the old diagram contained the whole first row
        obtain ⟨is,ci,_⟩ := Es i g
        refine B.out i is j (Ts hj) ij ?_
        rw [h.2]
        have xi : x i j ≤ L := by
          by_cases k : j ∈ E
          · exact leL i hi j k ij
          have := As j ((mem_union.mp hj).resolve_right k)
          have := (B0.size j hj _ _ (B0.mem i hi j hj ij)).1
          omega
        exact B.down i is (c i) 1 (x i j) 1 (B.wide i is (by omega))
          (B0.posD j hj _ _ (B0.mem i hi j hj ij)).1 (by omega) le_rfl le_rfl
      by_cases t : pos u i j
      · exact (gx' u hu i hi j hj ui ij t).not_ge hr
      exact (B0.gy u hu i hi j hj ui ij t).not_ge ht
    rw [Dn i g,xun i j (fun k => g k.1)] at h
    exact B0.out i hi j hj ij h
  · intro p q i j m h
    by_cases g : p ∈ E
    · have h1 := h.grow gx'
      have l := h.last
      have h2 := (size' j l.2.1 _ _ (mem' i l.1 j l.2.1 l.2.2)).1
      have h3 := dims j l.2.1
      rw [ae p g]
      omega
    rw [an p g,xun p q (fun k => g k.1)]
    have h1 := B0.path p q i j m h
    have h2 := ble j h.last.2.1
    omega
  · intro v hv
    exact ⟨cn v (AE v hv),an v (AE v hv)⟩
  · intro v hv
    exact ⟨ce v hv,ae v hv⟩

end Step

/-- Hockey stick in the form used for the sum over `d`. -/
theorem hockey (r s : ℕ) : ∑ i ∈ range s, (r + i).choose r = (r + s).choose (r + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,ih,show r + (s+1) = (r+s)+1 by omega,Nat.choose_succ_succ']
    omega

/-- One vertex, summed over `d = 1, …, K-L`. -/
theorem slices {K L a c b : ℕ} (hL : 1 ≤ L) (LK : L < K) (hc : c < a) (ab : c + b ≤ a)
    (hb : c = L → 1 ≤ b) :
    term K L a c ≤ ∑ i ∈ range (K-L),
      ((if c < L ∧ a ≤ c + (i+1) then term (L+i) (L-1) a c else 0) +
       (if c = L ∧ b = i+1 then 1 else 0)) := by
  unfold term
  by_cases h : c ≤ L ∧ a ≤ K
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  rcases Nat.eq_or_lt_of_le h.1 with e | lt
  · subst e
    have hb' := hb rfl
    rw [Nat.sub_self,Nat.choose_zero_right]
    refine le_trans ?_ (single_le_sum (f := fun i =>
      ((if c < c ∧ a ≤ c + (i+1) then (if c ≤ c-1 ∧ a ≤ c+i then (c+i-a).choose (c-1-c) else 0) else 0) +
       (if c = c ∧ b = i+1 then 1 else 0))) (fun _ _ => Nat.zero_le _) (mem_range.mpr (show b-1 < K-c by omega)))
    simp only [lt_self_iff_false,false_and,ite_false,true_and,zero_add]
    rw [ite_eq_left (by omega)]
  by_cases small : a - c ≤ K - L
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  -- the nonzero summands are i = a-c-1, …, K-L-1
  have e := hockey (L-1-c) (K-L-(a-c-1))
  have t1 : L-1-c + (K-L-(a-c-1)) = K - a := by omega
  have t2 : L-1-c+1 = L-c := by omega
  rw [t1,t2] at e
  rw [← e]
  have sub : (range (K-L-(a-c-1))).image (fun i => a-c-1+i) ⊆ range (K-L) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image (by intro i _ j _ h; simp only at h; omega)]
  refine sum_le_sum ?_
  intro i hi
  rw [ite_eq_left ⟨lt,by omega⟩,ite_eq_left ⟨by omega,by omega⟩,show L+(a-c-1+i)-a = L-1-c+i by omega]
  exact Nat.le_add_right _ _

/-- The inequality for boards. -/
theorem Board.level {pos : α → α → α → Prop} : ∀ (L : ℕ) (K : ℕ) (S : Finset α)
    (D : α → ℕ → ℕ → Prop) (c b a : α → ℕ) (x y : α → α → ℕ), Board pos S D c b a x y →
    L < K → ∑ v ∈ S, term K L (a v) (c v) ≤ (K-1).choose L := by
  intro L
  induction L with
  | zero =>
    intro K S D c b a x y B _
    rw [Nat.choose_zero_right]
    calc ∑ v ∈ S, term K 0 (a v) (c v) ≤ ∑ v ∈ S, (if c v = 0 then 1 else 0) := by
          refine sum_le_sum fun v _ => ?_
          unfold term
          split_ifs <;> simp_all
      _ = (S.filter (fun v => c v = 0)).card := by rw [card_filter]
      _ ≤ 1 := B.empty_unique
  | succ N ih =>
    intro K S D c b a x y B LK
    -- one value of d
    have one : ∀ i, ∑ v ∈ narrow S c a (N+1) (i+1), term (N+1+i) N (a v) (c v) +
        (broad S c b (N+1) (i+1)).card ≤ (N+i).choose N := by
      intro i
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · -- empty diagrams and equal columns
        rw [Nat.choose_zero_right]
        have h1 : ∑ v ∈ narrow S c a (0+1) (i+1), term (0+1+i) 0 (a v) (c v) ≤
            (narrow S c a (0+1) (i+1)).card := by
          rw [card_eq_sum_ones]
          refine sum_le_sum fun v _ => ?_
          unfold term
          split_ifs <;> simp_all
        have hA : ∀ v ∈ narrow S c a (0+1) (i+1), v ∈ S ∧ c v = 0 ∧ a v ≤ i+1 := by
          intro v h
          simp only [narrow,mem_filter] at h
          exact ⟨h.1,by omega,by omega⟩
        have hE : ∀ v ∈ broad S c b (0+1) (i+1), v ∈ S ∧ c v = 1 ∧ b v = i+1 := by
          intro v h
          simpa [broad] using h
        have cA : (narrow S c a (0+1) (i+1)).card ≤ 1 :=
          (card_le_card fun v h => mem_filter.mpr ⟨(hA v h).1,(hA v h).2.1⟩).trans B.empty_unique
        have col : ∀ u ∈ S, ∀ v ∈ S, u < v → c v = 1 → x u v = 1 ∧ 1 ≤ y u v ∧ y u v ≤ b v := by
          intro u hu v hv uv cv
          have m := B.mem u hu v hv uv
          have := B.posD v hv _ _ m
          have := B.size v hv _ _ m
          omega
        have ltE : ∀ u ∈ broad S c b (0+1) (i+1), ∀ v ∈ broad S c b (0+1) (i+1), ¬ u < v := by
          intro u hu v hv uv
          obtain ⟨us,cu,bu⟩ := hE u hu
          obtain ⟨vs,cv,bv⟩ := hE v hv
          obtain ⟨x1,y1,y2⟩ := col u us v vs uv cv
          refine B.out u us v vs uv ?_
          rw [x1]
          exact B.down u us 1 (b u) 1 _ (B.tall u us (by omega)) le_rfl le_rfl y1 (by omega)
        have cE : (broad S c b (0+1) (i+1)).card ≤ 1 := by
          rw [card_le_one]
          intro u hu v hv
          exact le_antisymm (not_lt.mp (ltE v hv u hu)) (not_lt.mp (ltE u hu v hv))
        by_cases eE : (broad S c b (0+1) (i+1)).card = 0
        · omega
        by_cases eA : (narrow S c a (0+1) (i+1)).card = 0
        · omega
        obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero eA)
        obtain ⟨q,hq⟩ := card_pos.mp (Nat.pos_of_ne_zero eE)
        obtain ⟨ps,cp,ap⟩ := hA p hp
        obtain ⟨qs,cq,bq⟩ := hE q hq
        exfalso
        rcases lt_trichotomy p q with lt | eq | gt
        · have x1 := (col p ps q qs lt cq).1
          have := B.path p q p q 1 (.one ps qs lt)
          omega
        · subst eq; omega
        have m := B.mem q qs p ps gt
        have := B.posD p ps _ _ m
        have := B.size p ps _ _ m
        omega
      obtain ⟨D',c',b',a',x',y',B',nA,nE⟩ := reduce (L := N+1) (d := i+1) B (by omega) (by omega)
      have main := ih (N+1+i) _ D' c' b' a' x' y' B' (by omega)
      rw [show N+1+i-1 = N+i by omega] at main
      refine le_trans (le_of_eq ?_) main
      rw [sum_union (disjoint_left.mpr fun v h g => sdisj h g)]
      congr 1
      · exact sum_congr rfl fun v h => by rw [(nA v h).1,(nA v h).2]
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun v h => ?_
      rw [(nE v h).1,(nE v h).2]
      unfold term
      rw [ite_eq_left ⟨by omega,by omega⟩,show N - (N+1-1) = 0 by omega,Nat.choose_zero_right]
    calc ∑ v ∈ S, term K (N+1) (a v) (c v)
        ≤ ∑ v ∈ S, ∑ i ∈ range (K-(N+1)),
          ((if c v < N+1 ∧ a v ≤ c v + (i+1) then term (N+1+i) (N+1-1) (a v) (c v) else 0) +
           (if c v = N+1 ∧ b v = i+1 then 1 else 0)) := by
          refine sum_le_sum fun v hv => ?_
          refine slices (by omega) LK (B.lt_budget hv) (B.bud v hv).1 ?_
          intro e
          exact (B.size v hv _ _ (B.wide v hv (by omega))).2
      _ = ∑ i ∈ range (K-(N+1)), (∑ v ∈ narrow S c a (N+1) (i+1), term (N+1+i) N (a v) (c v) +
            (broad S c b (N+1) (i+1)).card) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_add_distrib,narrow,broad,sum_filter,card_filter]
          rfl
      _ ≤ ∑ i ∈ range (K-(N+1)), (N+i).choose N := sum_le_sum fun i _ => one i
      _ = (K-1).choose (N+1) := by
          rw [hockey,show N + (K-(N+1)) = K-1 by omega]

/-! ## Colourings of triples

A colouring is a relation `R` on triples: `R u v w` for a positive triple, `¬ R u v w` for a
negative one. Only the values at `u < v < w` matter. -/

section Colouring
variable {α : Type*} [LinearOrder α]

/-- `f 0 < f 1 < ⋯ < f m`, with every three consecutive values in `R`: a path with `m` edges. -/
structure IsPath (R : α → α → α → Prop) (m : ℕ) (f : ℕ → α) : Prop where
  mono : ∀ i < m, f i < f (i + 1)
  turn : ∀ i, i + 2 ≤ m → R (f i) (f (i + 1)) (f (i + 2))

/-- The opposite colour. -/
def neg (R : α → α → α → Prop) : α → α → α → Prop := fun u v w => ¬ R u v w

/-- The largest number of edges of a path in colour `R` ending at `v`. -/
noncomputable def width (R : α → α → α → Prop) (v : α) : ℕ :=
  sSup {m | ∃ f, IsPath R m f ∧ f m = v}

/-- Sizes of split polygons containing `v`: a positive path `f` with `m` edges and a negative
path `g` with `n` edges ending at the same vertex, of size `m + n`. -/
def sizes (R : α → α → α → Prop) (v : α) : Set ℕ :=
  {k | ∃ m f n g, IsPath R m f ∧ IsPath (neg R) n g ∧ f m = g n ∧
    ((∃ i ≤ m, f i = v) ∨ (∃ i ≤ n, g i = v)) ∧ m + n = k}

/-- The same, with `v` on the positive path. -/
def sizesPlus (R : α → α → α → Prop) (v : α) : Set ℕ :=
  {k | ∃ m f n g, IsPath R m f ∧ IsPath (neg R) n g ∧ f m = g n ∧
    (∃ i ≤ m, f i = v) ∧ m + n = k}

/-- `s v`: the largest size of a split polygon containing `v`, and 1 if there is only one vertex.
See `s_eq` for the case of two or more vertices, where the maximum with 1 changes nothing. -/
noncomputable def s (R : α → α → α → Prop) (v : α) : ℕ := max 1 (sSup (sizes R v))

/-- `sPlus v`: the largest size of a split polygon with `v` on its positive path. -/
noncomputable def sPlus (R : α → α → α → Prop) (v : α) : ℕ := max 1 (sSup (sizesPlus R v))

variable {R : α → α → α → Prop}

theorem IsPath.lt {m : ℕ} {f : ℕ → α} (h : IsPath R m f) :
    ∀ j i, i < j → j ≤ m → f i < f j := by
  intro j
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi hj
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | l
    · exact h.mono _ hj
    exact (ih i l (by omega)).trans (h.mono j (by omega))

theorem isPath_zero (R : α → α → α → Prop) (v : α) : IsPath R 0 (fun _ => v) :=
  ⟨fun i h => absurd h (by omega),fun i h => absurd h (by omega)⟩

theorem isPath_one (R : α → α → α → Prop) {u v : α} (h : u < v) :
    IsPath R 1 (fun n => if n = 0 then u else v) := by
  refine ⟨fun i hi => ?_,fun i hi => absurd hi (by omega)⟩
  obtain rfl : i = 0 := by omega
  simpa using h

theorem IsPath.extend {m : ℕ} {f : ℕ → α} {k : α} (h : IsPath R m f) (lt : f m < k)
    (t : 1 ≤ m → R (f (m - 1)) (f m) k) :
    IsPath R (m + 1) (fun n => if n ≤ m then f n else k) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | l
    · rw [ite_eq_left le_rfl,ite_eq_right (by omega)]
      exact lt
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    exact h.mono i l
  rcases Nat.eq_or_lt_of_le hi with e | l
  · obtain rfl : m = i + 1 := by omega
    rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    exact t (by omega)
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  exact h.turn i (by omega)

theorem IsPath.toP {S : Finset α} {m : ℕ} {f : ℕ → α} (h : IsPath R (m + 1) f)
    (hS : ∀ v, v ∈ S) : P R S (f 0) (f 1) (f m) (f (m + 1)) (m + 1) := by
  induction m with
  | zero => exact .one (hS _) (hS _) (h.mono 0 (by omega))
  | succ m ih =>
    exact .step (ih ⟨fun i hi => h.mono i (by omega),fun i hi => h.turn i (by omega)⟩) (hS _)
      (h.mono _ (by omega)) (h.turn m (by omega))

/-- A path ending with the edge `p q` followed by a path starting with it. -/
theorem P.through {S : Finset α} {p q u v : α} {n m : ℕ} {f : ℕ → α}
    (h : P R S p q u v n) (h1 : IsPath R m f) (hm : 1 ≤ m) :
    f (m - 1) = p → f m = q → ∃ g, IsPath R (m + n - 1) g ∧ g (m - 1) = p ∧
      g (m + n - 1 - 1) = u ∧ g (m + n - 1) = v := by
  induction h with
  | one hi hj ij =>
    intro e1 e2
    exact ⟨f,by simpa using h1,e1,by simpa using e1,by simpa using e2⟩
  | @step i j k n hP hk jk t ih =>
    intro e1 e2
    obtain ⟨g,hg,g1,g2,g3⟩ := ih e1 e2
    have hn := hP.first.2.2.2
    have e : m + (n + 1) - 1 = (m + n - 1) + 1 := by omega
    rw [e]
    refine ⟨fun r => if r ≤ m + n - 1 then g r else k,hg.extend ?_ ?_,?_,?_,?_⟩
    · rw [g3]; exact jk
    · intro _; rw [g2,g3]; exact t
    · dsimp only; rw [ite_eq_left (by omega)]; exact g1
    · dsimp only; rw [ite_eq_left (by omega),Nat.add_sub_cancel]; exact g3
    · dsimp only; rw [ite_eq_right (by omega)]

theorem P.fn {S : Finset α} {p q u v : α} {n : ℕ} (h : P R S p q u v n) :
    ∃ g, IsPath R n g ∧ g (n - 1) = u ∧ g n = v := by
  obtain ⟨g,hg,_,g2,g3⟩ := h.through (isPath_one R h.first.2.2.1) le_rfl (by simp) (by simp)
  rw [show 1 + n - 1 = n by omega] at hg g2 g3
  exact ⟨g,hg,g2,g3⟩

variable [Fintype α]

theorem IsPath.card {m : ℕ} {f : ℕ → α} (h : IsPath R m f) : m + 1 ≤ Fintype.card α := by
  have inj : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), f i = f j → i = j := by
    intro i hi j hj e
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    rcases lt_trichotomy i j with l | l | l
    · exact absurd e (h.lt j i l (by omega)).ne
    · exact l
    · exact absurd e.symm (h.lt i j l (by omega)).ne
  calc m + 1 = ((range (m + 1)).image f).card := by rw [card_image_of_injOn inj,card_range]
    _ ≤ Fintype.card α := card_le_univ _

theorem bdd_width (R : α → α → α → Prop) (v : α) :
    BddAbove {m | ∃ f, IsPath R m f ∧ f m = v} :=
  ⟨Fintype.card α,by rintro m ⟨f,h,_⟩; have := h.card; omega⟩

theorem le_width {m : ℕ} {f : ℕ → α} {v : α} (h : IsPath R m f) (e : f m = v) :
    m ≤ width R v := le_csSup (bdd_width R v) ⟨f,h,e⟩

theorem width_spec (R : α → α → α → Prop) (v : α) :
    ∃ f, IsPath R (width R v) f ∧ f (width R v) = v :=
  Nat.sSup_mem (s := {m | ∃ f, IsPath R m f ∧ f m = v})
    ⟨0,fun _ => v,isPath_zero R v,rfl⟩ (bdd_width R v)

theorem bdd_sizes (R : α → α → α → Prop) (v : α) : BddAbove (sizes R v) :=
  ⟨2 * Fintype.card α,by
    rintro k ⟨m,f,n,g,hf,hg,_,_,rfl⟩
    have := hf.card
    have := hg.card
    omega⟩

omit [Fintype α] in
theorem plus_sub (R : α → α → α → Prop) (v : α) : sizesPlus R v ⊆ sizes R v := by
  rintro k ⟨m,f,n,g,hf,hg,e,h,r⟩
  exact ⟨m,f,n,g,hf,hg,e,.inl h,r⟩

theorem sPlus_le (R : α → α → α → Prop) (v : α) : sPlus R v ≤ s R v :=
  max_le_max le_rfl (csSup_le_csSup (bdd_sizes R v)
    ⟨0,0,fun _ => v,0,fun _ => v,isPath_zero R v,isPath_zero _ v,rfl,⟨0,le_rfl,rfl⟩,rfl⟩
    (plus_sub R v))

theorem le_sPlus {v : α} {m n i : ℕ} {f g : ℕ → α} (hf : IsPath R m f) (hg : IsPath (neg R) n g)
    (e : f m = g n) (hi : i ≤ m) (hv : f i = v) : m + n ≤ sPlus R v :=
  le_max_of_le_right (le_csSup ((bdd_sizes R v).mono (plus_sub R v))
    ⟨m,f,n,g,hf,hg,e,⟨i,hi,hv⟩,rfl⟩)

/-- With at least two vertices, `s v` is exactly the largest size of a split polygon at `v`. -/
theorem s_eq [Nontrivial α] (R : α → α → α → Prop) (v : α) : IsGreatest (sizes R v) (s R v) := by
  have ne : (sizes R v).Nonempty :=
    ⟨0,0,fun _ => v,0,fun _ => v,isPath_zero R v,isPath_zero _ v,rfl,.inl ⟨0,le_rfl,rfl⟩,rfl⟩
  have two : 2 ∈ sizes R v := by
    obtain ⟨w,hw⟩ := exists_ne v
    rcases lt_or_gt_of_ne hw with l | l
    · exact ⟨1,_,1,_,isPath_one R l,isPath_one _ l,rfl,.inl ⟨1,le_rfl,by simp⟩,rfl⟩
    exact ⟨1,_,1,_,isPath_one R l,isPath_one _ l,rfl,.inl ⟨0,by omega,by simp⟩,rfl⟩
  have big := le_csSup (bdd_sizes R v) two
  have e : s R v = sSup (sizes R v) := max_eq_right (by omega)
  rw [e]
  exact ⟨Nat.sSup_mem ne (bdd_sizes R v),fun k hk => le_csSup (bdd_sizes R v) hk⟩

/-- The same for `sPlus`. -/
theorem sPlus_eq [Nontrivial α] (R : α → α → α → Prop) (v : α) :
    IsGreatest (sizesPlus R v) (sPlus R v) := by
  have bd := (bdd_sizes R v).mono (plus_sub R v)
  have ne : (sizesPlus R v).Nonempty :=
    ⟨0,0,fun _ => v,0,fun _ => v,isPath_zero R v,isPath_zero _ v,rfl,⟨0,le_rfl,rfl⟩,rfl⟩
  have two : 2 ∈ sizesPlus R v := by
    obtain ⟨w,hw⟩ := exists_ne v
    rcases lt_or_gt_of_ne hw with l | l
    · exact ⟨1,_,1,_,isPath_one R l,isPath_one _ l,rfl,⟨1,le_rfl,by simp⟩,rfl⟩
    exact ⟨1,_,1,_,isPath_one R l,isPath_one _ l,rfl,⟨0,by omega,by simp⟩,rfl⟩
  have big := le_csSup bd two
  have e : sPlus R v = sSup (sizesPlus R v) := max_eq_right (by omega)
  rw [e]
  exact ⟨Nat.sSup_mem ne bd,fun k hk => le_csSup bd hk⟩

/-- The longest path in colour `R` whose last edge is `i j`. -/
noncomputable def lab (R : α → α → α → Prop) (i j : α) : ℕ :=
  sSup {m | ∃ p q, P R univ p q i j m}

theorem bdd_lab (R : α → α → α → Prop) (i j : α) :
    BddAbove {m | ∃ p q, P R univ p q i j m} :=
  ⟨Fintype.card α,by
    rintro m ⟨p,q,h⟩
    obtain ⟨g,hg,_⟩ := h.fn
    have := hg.card
    omega⟩

theorem le_lab {p q i j : α} {m : ℕ} (h : P R univ p q i j m) : m ≤ lab R i j :=
  le_csSup (bdd_lab R i j) ⟨p,q,h⟩

theorem lab_spec (R : α → α → α → Prop) {i j : α} (ij : i < j) :
    ∃ p q, P R univ p q i j (lab R i j) :=
  Nat.sSup_mem (s := {m | ∃ p q, P R univ p q i j m})
    ⟨1,i,j,.one (mem_univ _) (mem_univ _) ij⟩ (bdd_lab R i j)

theorem lab_pos (R : α → α → α → Prop) {i j : α} (ij : i < j) : 1 ≤ lab R i j :=
  le_lab (.one (mem_univ _) (mem_univ _) ij)

theorem lab_grow {h i j : α} (hi : h < i) (ij : i < j) (t : R h i j) :
    lab R h i < lab R i j := by
  obtain ⟨p,q,hP⟩ := lab_spec R hi
  exact le_lab (hP.step (mem_univ _) ij t)

theorem lab_le_width (R : α → α → α → Prop) {i j : α} (ij : i < j) : lab R i j ≤ width R j := by
  obtain ⟨p,q,hP⟩ := lab_spec R ij
  obtain ⟨g,hg,_,e⟩ := hP.fn
  exact le_width hg e

theorem exists_lab (R : α → α → α → Prop) {v : α} (h : 1 ≤ width R v) :
    ∃ i, i < v ∧ width R v ≤ lab R i v := by
  obtain ⟨f,hf,e⟩ := width_spec R v
  obtain ⟨m,hm⟩ : ∃ m, width R v = m + 1 := ⟨width R v - 1,by omega⟩
  rw [hm] at hf e ⊢
  refine ⟨f m,?_,?_⟩
  · rw [← e]; exact hf.mono m (by omega)
  rw [← e]
  exact le_lab (hf.toP mem_univ)

/-- Every colouring gives a board, with `sPlus` as budget. -/
theorem board (R : α → α → α → Prop) :
    Board R univ (fun v r t => 1 ≤ r ∧ 1 ≤ t ∧ ∃ h, h < v ∧ r ≤ lab R h v ∧ t ≤ lab (neg R) h v)
      (width R) (width (neg R)) (sPlus R) (lab R) (lab (neg R)) where
  posD v _ r t h := ⟨h.1,h.2.1⟩
  down := by
    rintro v _ r t r' t' ⟨_,_,h,hv,hr,ht⟩ r1 rr t1 tt
    exact ⟨r1,t1,h,hv,by omega,by omega⟩
  size := by
    rintro v _ r t ⟨_,_,h,hv,hr,ht⟩
    exact ⟨hr.trans (lab_le_width R hv),ht.trans (lab_le_width _ hv)⟩
  wide := by
    intro v _ h
    obtain ⟨i,iv,e⟩ := exists_lab R h
    exact ⟨h,le_rfl,i,iv,e,lab_pos _ iv⟩
  tall := by
    intro v _ h
    obtain ⟨i,iv,e⟩ := exists_lab (neg R) h
    exact ⟨le_rfl,h,i,iv,lab_pos _ iv,e⟩
  bud := by
    intro v _
    obtain ⟨f,hf,ef⟩ := width_spec R v
    obtain ⟨g,hg,eg⟩ := width_spec (neg R) v
    exact ⟨le_sPlus hf hg (ef.trans eg.symm) le_rfl ef,le_max_left _ _⟩
  mem i _ j _ ij := ⟨lab_pos _ ij,lab_pos _ ij,i,ij,le_rfl,le_rfl⟩
  out := by
    rintro i _ j _ ij ⟨_,_,h,hi,hx,hy⟩
    by_cases t : R h i j
    · exact (lab_grow hi ij t).not_ge hx
    exact (lab_grow (R := neg R) hi ij t).not_ge hy
  gx h _ i _ j _ hi ij t := lab_grow hi ij t
  gy h _ i _ j _ hi ij t := lab_grow (R := neg R) hi ij t
  path := by
    intro p q i j m h
    have pq := h.first.2.2.1
    obtain ⟨u,w,h0⟩ := lab_spec R pq
    have pos := lab_pos R pq
    obtain ⟨f,hf,f1,f2⟩ := h0.fn
    obtain ⟨g,hg,g1,_,g3⟩ := h.through hf pos f1 f2
    obtain ⟨g',hg',e'⟩ := width_spec (neg R) j
    have := le_sPlus hg hg' (g3.trans e'.symm) (i := lab R p q - 1) (by omega) g1
    omega

/-- **One-sided level inequality.** -/
theorem level_form_plus (R : α → α → α → Prop) {K L : ℕ} (h : L < K) :
    ∑ v, term K L (sPlus R v) (width R v) ≤ (K - 1).choose L :=
  Board.level L K univ _ _ _ _ _ _ (board R) h

theorem term_mono {K L a a' c : ℕ} (h : a ≤ a') : term K L a' c ≤ term K L a c := by
  unfold term
  by_cases g : c ≤ L ∧ a' ≤ K
  · rw [ite_eq_left g,ite_eq_left ⟨g.1,h.trans g.2⟩]
    exact Nat.choose_le_choose _ (by omega)
  rw [ite_eq_right g]
  exact Nat.zero_le _

/-- **The level inequality**, both parts, for every `K` and every level `L < K`. -/
theorem level_both (R : α → α → α → Prop) {K L : ℕ} (h : L < K) :
    ∑ v, term K L (s R v) (width R v) ≤ ∑ v, term K L (sPlus R v) (width R v) ∧
    ∑ v, term K L (sPlus R v) (width R v) ≤ (K - 1).choose L :=
  ⟨sum_le_sum fun v _ => term_mono (sPlus_le R v),level_form_plus R h⟩

/-- **Conjecture 23.** Here `K` is the largest `s v`, and `width R v + 1` is the number of
vertices of a longest positive path ending at `v`. -/
theorem level_form (R : α → α → α → Prop) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ univ.sup (s R)) :
    ∑ v, (if width R v + 1 ≤ l then
        (univ.sup (s R) - s R v).choose (l - (width R v + 1)) else 0)
      ≤ (univ.sup (s R) - 1).choose (l - 1) := by
  refine le_trans (sum_le_sum fun v _ => ?_)
    (level_form_plus R (K := univ.sup (s R)) (L := l - 1) (by omega))
  refine le_trans (le_of_eq ?_) (term_mono (sPlus_le R v))
  have hv : s R v ≤ univ.sup (s R) := le_sup (f := s R) (mem_univ v)
  unfold term
  by_cases g : width R v + 1 ≤ l
  · rw [ite_eq_left g,ite_eq_left ⟨by omega,hv⟩,show l - (width R v + 1) = l - 1 - width R v by omega]
  rw [ite_eq_right g,ite_eq_right (by omega)]

theorem row_sum {K a c : ℕ} (ca : c < a) (aK : a ≤ K) :
    2 ^ (K - a) ≤ ∑ L ∈ range K, term K L a c := by
  rw [← Nat.sum_range_choose]
  have sub : (range (K - a + 1)).image (fun i => c + i) ⊆ range K := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image (by intro i _ j _ h; simp only at h; omega)]
  refine sum_le_sum fun i _ => ?_
  unfold term
  rw [ite_eq_left ⟨by omega,aK⟩,Nat.add_sub_cancel_left]

theorem localized_nat (R : α → α → α → Prop) {K : ℕ} (hK : ∀ v, sPlus R v ≤ K) :
    ∑ v, 2 ^ (K - sPlus R v) ≤ 2 ^ (K - 1) := by
  rcases Nat.eq_zero_or_pos K with rfl | pos
  · have : IsEmpty α := ⟨fun v => by
      have := hK v
      have : 1 ≤ sPlus R v := le_max_left _ _
      omega⟩
    simp
  calc ∑ v, 2 ^ (K - sPlus R v)
      ≤ ∑ v, ∑ L ∈ range K, term K L (sPlus R v) (width R v) :=
        sum_le_sum fun v _ => row_sum ((board R).lt_budget (mem_univ v)) (hK v)
    _ = ∑ L ∈ range K, ∑ v, term K L (sPlus R v) (width R v) := sum_comm
    _ ≤ ∑ L ∈ range K, (K - 1).choose L :=
        sum_le_sum fun L hL => level_form_plus R (mem_range.mp hL)
    _ = 2 ^ (K - 1) := by
        rw [← Nat.sum_range_choose,Nat.sub_add_cancel pos]

/-- **Localized inequality, one-sided:** `∑ 2^(1 - sPlus v) ≤ 1`. -/
theorem localized_plus (R : α → α → α → Prop) :
    ∑ v, (1 / 2 : ℚ) ^ (sPlus R v - 1) ≤ 1 := by
  have hK : ∀ v, sPlus R v ≤ univ.sup (sPlus R) + 1 := fun v =>
    (le_sup (f := sPlus R) (mem_univ v)).trans (Nat.le_succ _)
  have h := localized_nat R hK
  set K := univ.sup (sPlus R) + 1
  have h' : ∑ v, (2 : ℚ) ^ (K - sPlus R v) ≤ 2 ^ (K - 1) := by exact_mod_cast h
  have e : ∀ v, (2 : ℚ) ^ (K - sPlus R v) = 2 ^ (K - 1) * (1 / 2) ^ (sPlus R v - 1) := by
    intro v
    have p : 1 ≤ sPlus R v := le_max_left _ _
    have q := hK v
    rw [show K - 1 = (K - sPlus R v) + (sPlus R v - 1) by omega,pow_add,mul_assoc,← mul_pow]
    norm_num
  rw [sum_congr rfl fun v _ => e v,← mul_sum] at h'
  have pos : (0 : ℚ) < 2 ^ (K - 1) := by positivity
  exact le_of_mul_le_mul_left (by simpa using h') pos

/-- **Localized inequality for split polygons:** `∑ 2^(1 - s v) ≤ 1`. -/
theorem localized (R : α → α → α → Prop) : ∑ v, (1 / 2 : ℚ) ^ (s R v - 1) ≤ 1 := by
  refine le_trans (sum_le_sum fun v _ => ?_) (localized_plus R)
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have := sPlus_le R v
  omega

section Weighted
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem row_weight {K a c : ℕ} (ca : c < a) (aK : a ≤ K) {x : F} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    x ^ c * (1 - x) ^ (a - 1 - c) ≤
      ∑ L ∈ range K, (term K L a c : F) * (x ^ L * (1 - x) ^ (K - 1 - L)) := by
  have y0 : 0 ≤ 1 - x := sub_nonneg.mpr x1
  have one : ∑ i ∈ range (K - a + 1), x ^ i * (1 - x) ^ (K - a - i) * ((K - a).choose i : F) = 1 := by
    rw [← add_pow,add_sub_cancel,one_pow]
  have sub : (range (K - a + 1)).image (fun i => c + i) ⊆ range K := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub fun L _ _ => by positivity)
  rw [sum_image (by intro i _ j _ h; simp only at h; omega)]
  calc x ^ c * (1 - x) ^ (a - 1 - c)
      = x ^ c * (1 - x) ^ (a - 1 - c) *
          ∑ i ∈ range (K - a + 1), x ^ i * (1 - x) ^ (K - a - i) * ((K - a).choose i : F) := by
        rw [one,mul_one]
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        unfold term
        rw [ite_eq_left ⟨by omega,aK⟩,Nat.add_sub_cancel_left,pow_add,
          show K - 1 - (c + i) = (a - 1 - c) + (K - a - i) by omega,pow_add]
        ring

/-- **Weighted form**, one-sided, for every weight between 0 and 1. -/
theorem weighted_plus (R : α → α → α → Prop) {x : F} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∑ v, x ^ width R v * (1 - x) ^ (sPlus R v - 1 - width R v) ≤ 1 := by
  have y0 : 0 ≤ 1 - x := sub_nonneg.mpr x1
  have hK : ∀ v, sPlus R v ≤ univ.sup (sPlus R) + 1 := fun v =>
    (le_sup (f := sPlus R) (mem_univ v)).trans (Nat.le_succ _)
  set K := univ.sup (sPlus R) + 1 with hKd
  calc ∑ v, x ^ width R v * (1 - x) ^ (sPlus R v - 1 - width R v)
      ≤ ∑ v, ∑ L ∈ range K,
          (term K L (sPlus R v) (width R v) : F) * (x ^ L * (1 - x) ^ (K - 1 - L)) :=
        sum_le_sum fun v _ => row_weight ((board R).lt_budget (mem_univ v)) (hK v) x0 x1
    _ = ∑ L ∈ range K, ((∑ v, term K L (sPlus R v) (width R v) : ℕ) : F) *
          (x ^ L * (1 - x) ^ (K - 1 - L)) := by
        rw [sum_comm]
        refine sum_congr rfl fun L _ => ?_
        rw [Nat.cast_sum,sum_mul]
    _ ≤ ∑ L ∈ range K, ((K - 1).choose L : F) * (x ^ L * (1 - x) ^ (K - 1 - L)) := by
        refine sum_le_sum fun L hL => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast level_form_plus R (mem_range.mp hL)
    _ = (x + (1 - x)) ^ (K - 1) := by
        rw [add_pow,show K - 1 + 1 = K by omega]
        exact sum_congr rfl fun L _ => mul_comm _ _
    _ = 1 := by rw [add_sub_cancel,one_pow]

/-- **Weighted form.** -/
theorem weighted (R : α → α → α → Prop) {x : F} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∑ v, x ^ width R v * (1 - x) ^ (s R v - 1 - width R v) ≤ 1 := by
  refine le_trans (sum_le_sum fun v _ => ?_) (weighted_plus R x0 x1)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine pow_le_pow_of_le_one (sub_nonneg.mpr x1) (sub_le_self _ x0) ?_
  have := sPlus_le R v
  omega

end Weighted

end Colouring

end SplitPolygons
