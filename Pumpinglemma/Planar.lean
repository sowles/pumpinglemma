import Pumpinglemma.Map

set_option linter.style.header false

/-!
# Planarity by certificate

A planar embedding is certified by a **rotation system**: the `n` darts
(half-edges) of a graph, an involution `α` pairing each dart with the other
half of its edge, and a permutation `σ` giving the next dart counterclockwise
around each vertex. Vertices are the orbits of `σ`, edges the orbits of `α`,
faces the orbits of `σ ∘ α`, and the map is planar when it is connected and
`V - E + F = 2`.

`Cert` and `check` are raw lists and a `Bool` function the kernel can
evaluate by `decide`: no search, every step walks an array and counts. The
mathematical definitions, `Map` and `Map.Planar`, are in `Map.lean`.

`planar_of_check` proves once that a certificate the checker accepts
describes a planar map. After that, planarity of any concrete graph is
`planar_of_check _ (by decide)`.
-/

namespace Pumpinglemma

/-! ## Certificates and the checker -/

/-- A rotation system on darts `0, …, n - 1` as raw data: `σ` and `α` list
the image of each dart. -/
structure Cert where
  n : Nat
  σ : List Nat
  α : List Nat

/-- Apply a list as a function on `Nat`, with `0` out of range. -/
def ap (l : List Nat) (i : Nat) : Nat := l.getD i 0

/-- `iter l k d` is `l` applied `k` times to `d`. -/
def iter (l : List Nat) : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => iter l k (ap l d)

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-- `l` lists a permutation of `0, …, n - 1`. -/
def permOK (l : List Nat) (n : Nat) : Bool :=
  l.length == n && l.all (fun x => x < n) && allDistinct l

/-- `l` is an involution without fixed points. -/
def involOK (l : List Nat) (n : Nat) : Bool :=
  (List.range n).all fun d => ap l (ap l d) == d && ap l d != d

/-- Dart `d` is the least element of its orbit: no iterate within `n` steps
is smaller. -/
def isMin (l : List Nat) (n d : Nat) : Bool :=
  (List.range n).all fun i => d ≤ iter l i d

/-- Number of orbits, counted as the number of orbit minima. -/
def countOrbits (l : List Nat) (n : Nat) : Nat :=
  ((List.range n).filter fun d => isMin l n d).length

/-- The composite `σ ∘ α` as a list: apply `α`, then `σ`. -/
def comp (σ α : List Nat) (n : Nat) : List Nat :=
  (List.range n).map fun d => ap σ (ap α d)

/-- One round of reachability: a dart is marked if it was, or if its
`σ`-image or `α`-image was. -/
def stepMarks (σ α : List Nat) (n : Nat) (m : List Bool) : List Bool :=
  (List.range n).map fun d =>
    m.getD d false || m.getD (ap σ d) false || m.getD (ap α d) false

/-- Marks after `k` rounds, starting from dart `0`. -/
def marksAfter (σ α : List Nat) (n : Nat) : Nat → List Bool
  | 0 => (List.range n).map fun d => d == 0
  | k + 1 => stepMarks σ α n (marksAfter σ α n k)

def connectedOK (σ α : List Nat) (n : Nat) : Bool :=
  (marksAfter σ α n n).all id

/-- The planarity checker. Linear passes over the lists and orbit counts;
nothing is searched. -/
def check (c : Cert) : Bool :=
  permOK c.σ c.n && permOK c.α c.n && involOK c.α c.n && connectedOK c.σ c.α c.n &&
    countOrbits c.σ c.n + countOrbits (comp c.σ c.α c.n) c.n == countOrbits c.α c.n + 2

/-- `f` is the permutation that the list `l` describes. -/
def Describes {n : Nat} (f : Equiv.Perm (Fin n)) (l : List Nat) : Prop :=
  ∀ d : Fin n, (f d).val = ap l d

/-- The certificate describes a planar map. -/
def Cert.Planar (c : Cert) : Prop :=
  ∃ m : Map c.n, Describes m.σ c.σ ∧ Describes m.α c.α ∧ m.Planar

/-! ## Building a permutation from a checked list -/

theorem allDistinct_nodup : ∀ {l : List Nat}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    refine List.nodup_cons.mpr ⟨?_, allDistinct_nodup h.2⟩
    intro hx
    have := List.contains_iff_mem.mpr hx
    rw [h.1] at this
    exact Bool.false_ne_true this

theorem permOK_spec {l : List Nat} {n : Nat} (h : permOK l n = true) :
    l.length = n ∧ (∀ x ∈ l, x < n) ∧ l.Nodup := by
  simp only [permOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, allDistinct_nodup h.2⟩

theorem ap_lt {l : List Nat} {n : Nat} (h : permOK l n = true) (d : Fin n) : ap l d < n := by
  obtain ⟨hlen, hlt, _⟩ := permOK_spec h
  have hd : d.val < l.length := hlen ▸ d.isLt
  rw [ap, ← List.getElem_eq_getD 0 (h := hd)]
  exact hlt _ (List.getElem_mem hd)

/-- The permutation a checked list describes. -/
noncomputable def toPerm (l : List Nat) (n : Nat) (h : permOK l n = true) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun d => ⟨ap l d, ap_lt h d⟩) <| by
    refine Finite.injective_iff_bijective.mp fun d e hde => ?_
    obtain ⟨hlen, _, hnd⟩ := permOK_spec h
    have hd : d.val < l.length := hlen ▸ d.isLt
    have he : e.val < l.length := hlen ▸ e.isLt
    have : ap l d = ap l e := congrArg Fin.val hde
    rw [ap, ap, ← List.getElem_eq_getD 0 (h := hd), ← List.getElem_eq_getD 0 (h := he)] at this
    exact Fin.ext ((hnd.getElem_inj).mp this)

theorem toPerm_describes (l : List Nat) (n : Nat) (h : permOK l n = true) :
    Describes (toPerm l n h) l := fun _ => rfl

/-! ## Orbit counts -/

section Orbits

variable {n : Nat} {f : Equiv.Perm (Fin n)} {l : List Nat}

theorem iter_eq (h : Describes f l) (k : Nat) (d : Fin n) :
    iter l k d.val = ((f ^ k) d).val := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [iter, ← h d, ih (f d), Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, Function.iterate_succ_apply]

theorem isMin_iff (h : Describes f l) (d : Fin n) :
    isMin l n d.val = true ↔ ∀ e, f.SameCycle d e → d ≤ e := by
  simp only [isMin, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hmin e he
    by_cases hd : d ∈ f.support
    · obtain ⟨i, hi, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq_of_mem_support he hd
      have hin : i < n := lt_of_lt_of_le hi (card_finset_fin_le _)
      rw [Fin.le_def, ← iter_eq h]
      exact hmin i hin
    · obtain ⟨i, rfl⟩ := he
      rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (Equiv.Perm.notMem_support.mp hd)]
  · intro hmin i _
    rw [iter_eq h, ← Fin.le_def]
    exact hmin _ ⟨i, by simp⟩

theorem countOrbits_eq (h : Describes f l) : countOrbits l n = numOrbits f := by
  classical
  have hfilter : Finset.univ.filter (fun d : Fin n => ∀ e, f.SameCycle d e → d ≤ e) =
      Finset.univ.filter (fun d : Fin n => isMin l n d.val = true) :=
    Finset.filter_congr fun d _ => (isMin_iff h d).symm
  rw [numOrbits, hfilter, countOrbits, ← List.map_coe_finRange_eq_range, List.filter_map,
    List.length_map]
  simp [Fin.univ_def, Finset.card_def, Finset.filter_val, Multiset.filter_coe, Function.comp_def]

end Orbits

/-! ## Connectivity -/

section Connectivity

variable {n : Nat} (m : Map n) {σl αl : List Nat}

theorem length_marksAfter (k : Nat) : (marksAfter σl αl n k).length = n := by
  cases k <;> simp [marksAfter, stepMarks]

theorem marks_iff (hσ : Describes m.σ σl) (hα : Describes m.α αl) (k : Nat) (d : Fin n) :
    (marksAfter σl αl n k).getD d.val false = true ↔ m.Reach k d := by
  induction k generalizing d with
  | zero =>
    simp [marksAfter, Map.Reach, List.getElem_map]
  | succ k ih =>
    have hd : d.val < (stepMarks σl αl n (marksAfter σl αl n k)).length := by
      simp [stepMarks]
    rw [marksAfter, ← List.getElem_eq_getD false (h := hd), Map.Reach, ← ih d, ← ih (m.σ d),
      ← ih (m.α d), hσ d, hα d]
    simp [stepMarks, List.getElem_map, List.getElem_range, or_assoc]

theorem connected_of_check (hσ : Describes m.σ σl) (hα : Describes m.α αl)
    (h : connectedOK σl αl n = true) : m.Connected := by
  intro d
  refine ⟨n, (marks_iff m hσ hα n d).mp ?_⟩
  simp only [connectedOK, List.all_eq_true, id] at h
  have hd : d.val < (marksAfter σl αl n n).length := by rw [length_marksAfter]; exact d.isLt
  rw [← List.getElem_eq_getD false (h := hd)]
  exact h _ (List.getElem_mem hd)

end Connectivity

/-! ## The soundness theorem -/

theorem comp_describes {n : Nat} {σ α : Equiv.Perm (Fin n)} {σl αl : List Nat}
    (hσ : Describes σ σl) (hα : Describes α αl) : Describes (σ * α) (comp σl αl n) := by
  intro d
  have hd : d.val < ((List.range n).map fun d => ap σl (ap αl d)).length := by simp
  rw [Equiv.Perm.mul_apply, hσ, hα]
  change ap σl (ap αl d) = ((List.range n).map fun d => ap σl (ap αl d)).getD d 0
  rw [← List.getElem_eq_getD 0 (h := hd), List.getElem_map, List.getElem_range]

/-- **Soundness of the checker.** A certificate that `check` accepts
describes a connected combinatorial map satisfying Euler's formula. -/
theorem planar_of_check (c : Cert) (h : check c = true) : c.Planar := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hσ, hα⟩, hinv⟩, hconn⟩, heuler⟩ := h
  simp only [involOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at hinv
  let σ := toPerm c.σ c.n hσ
  let α := toPerm c.α c.n hα
  let m : Map c.n :=
    { σ := σ
      α := α
      α_invol := fun d => Fin.ext (hinv d.val d.isLt).1
      α_fixfree := fun d hd => (hinv d.val d.isLt).2 (congrArg Fin.val hd) }
  refine ⟨m, toPerm_describes _ _ hσ, toPerm_describes _ _ hα, And.intro ?_ ?_⟩
  · exact connected_of_check m (toPerm_describes _ _ hσ) (toPerm_describes _ _ hα) hconn
  · change numOrbits σ + numOrbits (σ * α) = numOrbits α + 2
    rw [← countOrbits_eq (toPerm_describes _ _ hσ), ← countOrbits_eq (toPerm_describes _ _ hα),
      ← countOrbits_eq (comp_describes (toPerm_describes _ _ hσ) (toPerm_describes _ _ hα))]
    exact heuler

/-! ## Example: K4 -/

/-- K4 drawn with vertex 3 inside the triangle 0, 1, 2. Edge `k` has darts
`2k` (forward) and `2k + 1` (back), for the edges 01, 02, 03, 12, 13, 23. -/
def K4 : Cert where
  n := 12
  σ := [4, 6, 0, 10, 2, 9, 8, 3, 1, 11, 7, 5]
  α := [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]

example : K4.Planar := planar_of_check K4 (by decide)

/-- The cube: inner square `0..3`, outer square `4..7`. Generated by
`scripts/cert.py cube`. -/
def cube : Cert where
  n := 24
  σ := [2, 8, 4, 11, 0, 18, 1, 12, 6, 17, 7, 14, 10, 21, 3, 23, 5, 20, 16, 15, 9, 22, 13, 19]
  α := [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22]

example : cube.Planar := planar_of_check cube (by decide)

/-- A rotation system for K5 (`scripts/cert.py K5`). K5 is not planar, so
no rotation system passes; this one has `V - E + F = 0`, the torus. The
checker rejects it. Rejecting one certificate proves nothing about K5
itself; that needs the face-degree bound, which is future work. -/
def K5 : Cert where
  n := 20
  σ := [2, 8, 4, 13, 6, 18, 0, 14, 10, 16, 12, 15, 1, 19, 9, 5, 7, 3, 11, 17]
  α := [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18]

example : check K5 = false := by decide

#print axioms planar_of_check

end Pumpinglemma
