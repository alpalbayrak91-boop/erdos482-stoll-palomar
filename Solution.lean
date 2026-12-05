/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos482Stoll

@[expose] public section

/-!
# Erdős Problem 482: Stoll's explicit base-$g$ construction, proved

The statement is that of `Challenge.lean`; the proof is in `Erdos482Stoll.Explicit`.
-/

namespace Erdos482

/-- The explicit base-$g$ construction of Stoll [St05, Theorem 1.3] for Erdős Problem 482
([erdosproblems.com/482](https://www.erdosproblems.com/482)). For a normalized $t \in [1,g)$,
take $a = g/((g-1)(t+g))$ and $b = (g-1)(t+g)$. Every parameter
$-1/g \le \varepsilon < (g+1)(g-2)/g$ gives the base-$g$ digits of $t$ as the differences
$u_{2n+2} - g\,u_{2n}$. This is `Erdos482.erdos_482.variants.stoll_explicit` of
`google-deepmind/formal-conjectures`.

The sequence is indexed from zero, so the difference at $2n+2$ and $2n$ gives digit $n$,
including the leading digit at $n=0$. The floor difference uses the terminating expansion
when $t$ has two base-$g$ expansions.

[St05] T. Stoll, *On families of nonlinear recurrences related to digits*, J. Integer Seq. 8
(2005), Article 05.3.2. -/
theorem erdos_482.variants.stoll_explicit (g : ℕ) (hg : 2 ≤ g) (t : ℝ)
    (ht : 1 ≤ t) (htg : t < g) (ε : ℝ)
    (hεlo : -1 / (g : ℝ) ≤ ε)
    (hεhi : ε < ((g : ℝ) + 1) * ((g : ℝ) - 2) / g) :
    let a := (g : ℝ) / (((g : ℝ) - 1) * (t + g))
    let b := ((g : ℝ) - 1) * (t + g)
    ∀ n : ℕ,
      generalRecurrence g a b ε (2 * n + 2) -
          (g : ℤ) * generalRecurrence g a b ε (2 * n) =
        ⌊t * (g : ℝ) ^ n⌋ - (g : ℤ) * ⌊t * (g : ℝ) ^ n / g⌋ :=
  Explicit.stoll_explicit_proof g hg t ht htg ε hεlo hεhi

end Erdos482
