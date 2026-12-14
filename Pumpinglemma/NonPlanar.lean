import Pumpinglemma.Planar

set_option linter.style.header false

/-!
# Non-planarity of K5 and K3,3

The face-degree bound. In a simple connected map every face has at least
three darts, so `3 F ≤ 2 E`; with Euler's formula that is `E ≤ 3 V - 6`. A
bipartite map has faces of at least four darts, giving `E ≤ 2 V - 4`. K5
(`V = 5, E = 10`) and K3,3 (`V = 6, E = 9`) violate these, so no rotation
system for either is planar.

The counting is elementary: if every orbit of a permutation of `Fin n` has
at least `k` elements, then `k * numOrbits ≤ n`, by an injection from
(orbit minima) × `Fin k` into `Fin n`.
-/

namespace Pumpinglemma

open Equiv

/-- `d` is the least dart of its `f`-orbit. -/
def IsMin {n : Nat} (f : Perm (Fin n)) (d : Fin n) : Prop :=
  ∀ e, f.SameCycle d e → d ≤ e

theorem IsMin.eq {n : Nat} {f : Perm (Fin n)} {d e : Fin n} (hd : IsMin f d) (he : IsMin f e)
    (h : f.SameCycle d e) : d = e :=
  le_antisymm (hd e h) (he d h.symm)

theorem numOrbits_eq_card {n : Nat} (f : Perm (Fin n)) [DecidablePred (IsMin f)] :
    numOrbits f = Fintype.card {d : Fin n // IsMin f d} := by
  rw [numOrbits]
  convert (Fintype.card_subtype (IsMin f)).symm
  exact Iff.rfl

/-- If no orbit of `f` has fewer than `k` elements, `k * numOrbits f ≤ n`. -/
theorem mul_numOrbits_le {n : Nat} (f : Perm (Fin n)) (k : Nat)
    (h : ∀ d, ∀ i, 0 < i → i < k → (f ^ i) d ≠ d) : k * numOrbits f ≤ n := by
  classical
  let g : {d : Fin n // IsMin f d} × Fin k → Fin n := fun p => (f ^ p.2.val) p.1.val
  have hg : Function.Injective g := by
    rintro ⟨⟨d, hd⟩, i⟩ ⟨⟨e, he⟩, j⟩ hij
    simp only [g] at hij
    have hde : f.SameCycle d e := by
      have h1 : f.SameCycle d ((f ^ i.val) d) := ⟨i.val, by simp⟩
      have h2 : f.SameCycle e ((f ^ j.val) e) := ⟨j.val, by simp⟩
      exact h1.trans (hij ▸ h2.symm)
    obtain rfl := hd.eq he hde
    suffices i = j by subst this; rfl
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · refine h ((f ^ i.val) d) (j.val - i.val) (by omega) (by omega) ?_
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact hij.symm
    · refine h ((f ^ j.val) d) (i.val - j.val) (by omega) (by omega) ?_
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact hij
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← numOrbits_eq_card] at this
  rwa [Nat.mul_comm]

/-! ## Edges: `2 E = n` -/

namespace Map

variable {n : Nat} (m : Map n)

theorem alpha_pow (i : Nat) (d : Fin n) : (m.α ^ i) d = d ∨ (m.α ^ i) d = m.α d := by
  have hsq : m.α ^ 2 = 1 := by
    ext d
    simp [pow_two, m.α_invol]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · left
    rw [pow_mul, hsq, one_pow, Perm.one_apply]
  · right
    rw [pow_succ, pow_mul, hsq, one_pow, one_mul]

theorem isMin_alpha (x : Fin n) : IsMin m.α (if x ≤ m.α x then x else m.α x) := by
  intro e he
  obtain ⟨i, _, rfl⟩ := he.exists_pow_eq'
  rcases m.alpha_pow i _ with h | h <;> rw [h]
  split_ifs with hx
  · exact hx
  · rw [m.α_invol]
    exact le_of_not_ge hx

theorem two_mul_E : 2 * m.E = n := by
  classical
  apply le_antisymm
  · refine mul_numOrbits_le _ 2 fun d i hi hi2 => ?_
    obtain rfl : i = 1 := by omega
    rw [pow_one]
    exact m.α_fixfree d
  · let g : {d : Fin n // IsMin m.α d} × Fin 2 → Fin n := fun p => (m.α ^ p.2.val) p.1.val
    have hg : Function.Surjective g := by
      intro x
      by_cases hx : x ≤ m.α x
      · exact ⟨⟨⟨_, m.isMin_alpha x⟩, 0⟩, by simp [g, hx]⟩
      · exact ⟨⟨⟨_, m.isMin_alpha x⟩, 1⟩, by simp [g, hx, m.α_invol]⟩
    have := Fintype.card_le_of_surjective g hg
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← numOrbits_eq_card] at this
    change n ≤ 2 * numOrbits m.α
    rwa [Nat.mul_comm]

/-! ## Faces of a simple map have at least three darts -/

/-- No loops: an edge's two darts lie at different vertices. No parallel
edges: two edges with the same endpoints are the same edge. -/
def Simple : Prop :=
  (∀ d, ¬ m.σ.SameCycle d (m.α d)) ∧
    (∀ d e, m.σ.SameCycle d e → m.σ.SameCycle (m.α d) (m.α e) → e = d)

/-- A proper 2-colouring of the vertices, carried by darts. -/
def Bipartite : Prop :=
  ∃ c : Fin n → Bool, (∀ d e, m.σ.SameCycle d e → c d = c e) ∧ ∀ d, c (m.α d) ≠ c d

/-- Reachability stays inside any set closed under `σ`- and `α`-preimages. -/
theorem reach_subset (S : Set (Fin n)) (hσ : ∀ x, m.σ x ∈ S → x ∈ S)
    (hα : ∀ x, m.α x ∈ S → x ∈ S) (h0 : ∀ x : Fin n, x.val = 0 → x ∈ S) :
    ∀ k x, m.Reach k x → x ∈ S
  | 0, x, h => h0 x h
  | k + 1, x, h => by
    rcases h with h | h | h
    · exact reach_subset S hσ hα h0 k x h
    · exact hσ x (reach_subset S hσ hα h0 k _ h)
    · exact hα x (reach_subset S hσ hα h0 k _ h)

theorem phi_ne_self (hs : m.Simple) (d : Fin n) : (m.σ * m.α) d ≠ d := by
  intro h
  rw [Perm.mul_apply] at h
  exact hs.1 d (Perm.SameCycle.symm ⟨1, by simpa using h⟩)

theorem phi_phi_ne_self (hs : m.Simple) (hc : m.Connected) (hn : 3 ≤ n) (d : Fin n) :
    (m.σ * m.α) ((m.σ * m.α) d) ≠ d := by
  intro h
  simp only [Perm.mul_apply] at h
  set e := m.σ (m.α d) with he_def
  by_cases he : e = m.α d
  · -- Both ends of the edge `d` have degree one: the component is that edge.
    have hσα : m.σ (m.α d) = m.α d := he_def ▸ he
    have hσd : m.σ d = d := by rw [he, m.α_invol] at h; exact h
    let S : Set (Fin n) := {x | x = d ∨ x = m.α d}
    have hσS : ∀ x, m.σ x ∈ S → x ∈ S := by
      rintro x (hx | hx)
      · exact Or.inl (m.σ.injective (hx.trans hσd.symm))
      · exact Or.inr (m.σ.injective (hx.trans hσα.symm))
    have hαS : ∀ x, m.α x ∈ S → x ∈ S := by
      rintro x (hx | hx)
      · exact Or.inr (by rw [← hx, m.α_invol])
      · exact Or.inl (by rw [← m.α_invol x, hx, m.α_invol])
    have hσS' : ∀ x, m.σ x ∈ Sᶜ → x ∈ Sᶜ := fun x hx hxS =>
      hx (by rcases hxS with rfl | rfl <;> simp [S, hσd, hσα])
    have hαS' : ∀ x, m.α x ∈ Sᶜ → x ∈ Sᶜ := fun x hx hxS =>
      hx (by rcases hxS with rfl | rfl <;> simp [S, m.α_invol])
    by_cases h0 : (⟨0, by omega⟩ : Fin n) ∈ S
    · -- Everything is reachable, so everything is `d` or `α d`: at most two darts.
      have hall : ∀ x, x ∈ S := fun x => by
        obtain ⟨k, hk⟩ := hc x
        exact m.reach_subset S hσS hαS (fun y hy => by
          have : y = ⟨0, by omega⟩ := Fin.ext hy
          exact this ▸ h0) k x hk
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {d, m.α d} := fun x _ => by
        rcases hall x with rfl | rfl <;> simp
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := d) (b := m.α d)
      omega
    · -- Dart `0` is outside the edge, so nothing in the edge is reachable.
      obtain ⟨k, hk⟩ := hc d
      exact m.reach_subset Sᶜ hσS' hαS' (fun y hy => by
        have : y = ⟨0, by omega⟩ := Fin.ext hy
        exact this ▸ h0) k d hk (Or.inl rfl)
  · -- Otherwise the edges of `d` and of `e` join the same two vertices.
    have h1 : m.σ.SameCycle (m.α d) e := ⟨1, by simp [he_def]⟩
    have h2 : m.σ.SameCycle (m.α e) d := ⟨1, by simpa using h⟩
    have := hs.2 d (m.α e) h2.symm (by rw [m.α_invol]; exact h1)
    exact he (by rw [← this, m.α_invol])

theorem phi_cube_ne_self (hb : m.Bipartite) (d : Fin n) :
    (m.σ * m.α) ((m.σ * m.α) ((m.σ * m.α) d)) ≠ d := by
  obtain ⟨c, hv, he⟩ := hb
  have step : ∀ x, c ((m.σ * m.α) x) ≠ c x := fun x => by
    rw [Perm.mul_apply, ← hv (m.α x) (m.σ (m.α x)) ⟨1, by simp⟩]
    exact he x
  have key : ∀ a b c d : Bool, a ≠ b → b ≠ c → c ≠ d → a ≠ d := by decide
  intro h
  exact key _ _ _ _ (step _) (step _) (step d) (by rw [h])

/-! ## The bounds -/

theorem three_mul_F_le (hs : m.Simple) (hc : m.Connected) (hn : 3 ≤ n) : 3 * m.F ≤ n := by
  refine mul_numOrbits_le _ 3 fun d i hi hi3 => ?_
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · rw [pow_one]; exact m.phi_ne_self hs d
  · rw [pow_two, Perm.mul_apply]; exact m.phi_phi_ne_self hs hc hn d

theorem four_mul_F_le (hs : m.Simple) (hb : m.Bipartite) (hc : m.Connected) (hn : 3 ≤ n) :
    4 * m.F ≤ n := by
  refine mul_numOrbits_le _ 4 fun d i hi hi4 => ?_
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · rw [pow_one]; exact m.phi_ne_self hs d
  · rw [pow_two, Perm.mul_apply]; exact m.phi_phi_ne_self hs hc hn d
  · rw [pow_succ, pow_two, Perm.mul_apply, Perm.mul_apply]; exact m.phi_cube_ne_self hb d

/-- A simple planar map with at least two edges has `E ≤ 3 V - 6`. -/
theorem edge_bound (hs : m.Simple) (hp : m.Planar) (hn : 3 ≤ n) : m.E + 6 ≤ 3 * m.V := by
  have hF := m.three_mul_F_le hs hp.1 hn
  have hE := m.two_mul_E
  have hEuler := hp.2
  omega

/-- A simple bipartite planar map with at least two edges has `E ≤ 2 V - 4`. -/
theorem bipartite_edge_bound (hs : m.Simple) (hb : m.Bipartite) (hp : m.Planar) (hn : 3 ≤ n) :
    m.E + 4 ≤ 2 * m.V := by
  have hF := m.four_mul_F_le hs hb hp.1 hn
  have hE := m.two_mul_E
  have hEuler := hp.2
  omega

end Map

/-- **K5 is not planar.** A simple graph on 5 vertices with 10 edges is K5,
so no simple map with 5 vertices and 20 darts is planar. -/
theorem K5_not_planar : ¬ ∃ m : Map 20, m.Simple ∧ m.V = 5 ∧ m.Planar := by
  rintro ⟨m, hs, hV, hp⟩
  have := m.edge_bound hs hp (by omega)
  have := m.two_mul_E
  omega

/-- **K3,3 is not planar.** A simple bipartite graph on 6 vertices with 9
edges is K3,3, so no simple bipartite map with 6 vertices and 18 darts is
planar. -/
theorem K33_not_planar : ¬ ∃ m : Map 18, m.Simple ∧ m.Bipartite ∧ m.V = 6 ∧ m.Planar := by
  rintro ⟨m, hs, hb, hV, hp⟩
  have := m.bipartite_edge_bound hs hb hp (by omega)
  have := m.two_mul_E
  omega

#print axioms K5_not_planar
#print axioms K33_not_planar

end Pumpinglemma
