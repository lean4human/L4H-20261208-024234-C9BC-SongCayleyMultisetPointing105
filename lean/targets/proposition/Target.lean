import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.NatCard
import Mathlib.RingTheory.PowerSeries.Derivative

open scoped BigOperators

universe u v

/-- The pattern (1^m2,1^ℓ), using zero-based ranks. -/
def song1015Pattern (m l : ℕ) (i : Fin (m + l + 1)) : Fin 2 :=
  if i.val = m then 1 else 0

/-- A scattered occurrence preserves the strict comparisons and ties of the pattern. -/
def song1015Contains {a n k : ℕ} (pattern : Fin a → Fin 2) (word : Fin n → Fin k) : Prop :=
  ∃ positions : Fin a → Fin n, StrictMono positions ∧
    ∀ i j : Fin a, i < j →
      ((word (positions i) < word (positions j) ↔ pattern i < pattern j) ∧
       (word (positions i) = word (positions j) ↔ pattern i = pattern j))

abbrev song1015RankedWord (n k : ℕ) :=
  {word : Fin n → Fin k // Function.Surjective word}

def song1015RankedAvoider (m l n k : ℕ) :=
  {word : song1015RankedWord n k // ¬ song1015Contains (song1015Pattern m l) word.val}

noncomputable def song1015Labels (U : Type u) [LinearOrder U] [Fintype U] :
    Fin (Fintype.card U) ≃o U :=
  Fintype.orderIsoFinOfCardEq U rfl

/-- The avoiders on a finite chain, indexed by their exact alphabet size. -/
noncomputable def song1015Avoiders (m l : ℕ) (U : Type u) [LinearOrder U] [Fintype U] :=
  Σ k : ℕ, {word : U → Fin k // Function.Surjective word ∧
    ¬ song1015Contains (song1015Pattern m l) (word ∘ song1015Labels U)}

abbrev song1015Cut (n : ℕ) := {s : Fin (n + 1) // 0 < s.val}

abbrev song1015Pointing (A : Type) (j : ℕ) := {M : Multiset A // M.card = j}

/-- A positive final segment of size s records the insertion size. The initial segment
carries an avoider and a multiset of order at most min(s, m + l - 1). -/
abbrev song1015RankedParts (m l n : ℕ) :=
  PLift (n = 0) ⊕ Σ c : song1015Cut n, Σ k,
    song1015RankedAvoider m l (n - c.val.val) k ×
      (Σ j : Fin (min c.val.val (m + l - 1) + 1),
        song1015Pointing (Fin (n - c.val.val)) j.val)

abbrev song1015Parts (m l : ℕ) (U : Type u) [Fintype U] :=
  song1015RankedParts m l (Fintype.card U)

/-- Relabel a word by composing with the inverse of an increasing bijection. -/
noncomputable def song1015RelabelWord {m l : ℕ} {U : Type u} {V : Type v}
    [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    (e : U ≃o V) (word : song1015Avoiders m l U) : song1015Avoiders m l V := by
  refine ⟨word.1, word.2.val ∘ e.symm, word.2.prop.1.comp e.symm.surjective, ?_⟩
  intro h
  apply word.2.prop.2
  let c := Fin.castOrderIso (Fintype.card_congr e.toEquiv)
  have hlabels : c.trans (song1015Labels V) = (song1015Labels U).trans e :=
    Subsingleton.elim _ _
  obtain ⟨f, hf, hpattern⟩ := h
  have hword (i : Fin (Fintype.card V)) :
      word.2.val (e.symm (song1015Labels V i)) =
        word.2.val (song1015Labels U (c.symm i)) := by
    have hlabel := congrArg (fun iso : Fin (Fintype.card U) ≃o V => iso (c.symm i)) hlabels
    change song1015Labels V (c (c.symm i)) = e (song1015Labels U (c.symm i)) at hlabel
    rw [OrderIso.apply_symm_apply] at hlabel
    rw [hlabel, OrderIso.symm_apply_apply]
  refine ⟨c.symm ∘ f, c.symm.strictMono.comp hf, ?_⟩
  simpa only [Function.comp_apply, hword] using hpattern

/-- Transport preserves rank coordinates, including the cut and multiset of prefix positions. -/
def song1015RelabelParts {m l : ℕ} {U : Type u} {V : Type v}
    [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    (e : U ≃o V) (parts : song1015Parts m l U) : song1015Parts m l V :=
  cast (congrArg (song1015RankedParts m l) (Fintype.card_congr e.toEquiv)) parts

/-- Multiset pointing multiplies each coefficient by the number of pointings in its degree. -/
noncomputable def song1015PointedSeries (j : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun p =>
    (Nat.card (song1015Pointing (Fin p) j) : ℚ) * PowerSeries.coeff p F

def wishpool_target_prop : Prop :=
  (∀ (m l : ℕ), 0 < m + l →
    ∃ family : (U : Type u) → [LinearOrder U] → [Fintype U] →
        song1015Avoiders m l U ≃ song1015Parts m l U,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (word : song1015Avoiders m l U),
        family V (song1015RelabelWord e word) = song1015RelabelParts e (family U word)) ∧
  (∀ p j : ℕ, Nat.card (song1015Pointing (Fin p) j) = (p + j - 1).choose j) ∧
  (∀ F : PowerSeries ℚ, song1015PointedSeries 0 F = F) ∧
  (∀ (F : PowerSeries ℚ) (j : ℕ), 0 < j →
    song1015PointedSeries j F =
      ∑ i ∈ Finset.range (j + 1),
        ((Nat.choose (j - 1) (j - i) : ℚ) / (i.factorial : ℚ)) •
          (PowerSeries.X ^ i * PowerSeries.derivative^[i] F))
