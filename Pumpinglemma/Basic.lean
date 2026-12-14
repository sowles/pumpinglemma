import Mathlib.Computability.DFA
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option linter.style.header false

/-!
Sanity checks that Mathlib is wired up: the pumping lemma it already
ships, and two graph-theory facts this repo will build on.
-/

/-- Mathlib's pumping lemma for regular languages, as stated for a DFA. -/
example {α σ : Type} [Fintype σ] (M : DFA α σ) {x : List α}
    (hx : x ∈ M.accepts) (hlen : Fintype.card σ ≤ x.length) :
    ∃ a b c, x = a ++ b ++ c ∧ a.length + b.length ≤ Fintype.card σ ∧
      b ≠ [] ∧ {a} * KStar.kstar {b} * {c} ≤ M.accepts :=
  M.pumping_lemma hx hlen

/-- The handshake lemma: degrees sum to twice the edge count. -/
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, G.degree v = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- The complete graph on five vertices is connected. -/
example : (⊤ : SimpleGraph (Fin 5)).Connected :=
  SimpleGraph.connected_top
