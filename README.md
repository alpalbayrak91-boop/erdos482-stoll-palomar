# Erdős Problem 482: Stoll's explicit base-$g$ construction, in Lean 4

[Erdős Problem 482](https://www.erdosproblems.com/482) concerns the Graham–Pollak recurrence,
whose even-index differences read off the binary digits of $\sqrt 2$. Stoll (2005, Theorem 1.3)
generalised this to every base $g \ge 2$ and every normalized real $t \in [1, g)$: with

$$a = \frac{g}{(g-1)(t+g)}, \qquad b = (g-1)(t+g),$$

the recurrence $u_0 = 1$, $u_{2k+1} = \lfloor a (u_{2k} + \varepsilon) \rfloor$,
$u_{2k+2} = \lfloor b (u_{2k+1} + 1/(g-1)) \rfloor$ satisfies, for every
$-1/g \le \varepsilon < (g+1)(g-2)/g$ and every $n \ge 0$,

$$u_{2n+2} - g\,u_{2n} = \lfloor t g^n \rfloor - g \lfloor t g^{n-1} \rfloor ,$$

the $n$-th base-$g$ digit of $t$ (counted from zero, so $n = 0$ gives the leading digit; at
$n = 0$ the exponent $n-1$ is the real exponent $-1$, so the second floor is $\lfloor t/g \rfloor = 0$).
When $t$ has two base-$g$ expansions, the floor formula gives the terminating one, for example
$g = 2$, $t = 1$ gives the digits $1, 0, 0, \ldots$. This repository contains a machine-checked proof.

The statement is `Erdos482.erdos_482.variants.stoll_explicit` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/482.lean),
where it is stated without proof. The definition `generalRecurrence` and the statement are
copied verbatim.

## Related Lean 4 formalizations

- [`gotrevor/lean-gallery`](https://github.com/gotrevor/lean-gallery/blob/main/LeanGallery/NumberTheory/Erdos482/General/Thm13Closed.lean)
  previously proved Stoll's Theorem 1.3 in Lean 4 (`thm13_closed`, `thm13_digits`, and
  `digit_recon`), formulated for $n \ge 1$ using 1-indexed recurrence gaps
  `gu(2n) - g * gu(2n - 2)` (where `gu m = u_{m+1}`) and Mathlib's `Real.digits`, rather than
  the 0-indexed floor-difference declaration $\lfloor t g^n \rfloor - g \lfloor t g^n / g \rfloor$
  ($n \ge 0$) of `google-deepmind/formal-conjectures` proved here.
- [`plby/lean-proofs`](https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos482.lean)
  previously formalized the original $\sqrt 2$ Graham–Pollak recurrence and Stoll's binary
  ($g = 2$) specialization (`stollBinary` for $1 \le t < 2$).
- Neither the general existence statement `stoll_general`, the binary construction
  `binary_explicit`, nor the original $\sqrt 2$ sequence in `formal-conjectures` is formalized
  in this repository.

## Layout

- `Challenge.lean`: the definition and the statement, with `sorry`. This is the part to audit.
- `Solution.lean`: the same statement, proved.
- `Erdos482Stoll/Defs.lean`: the definition, with the same imports as `Challenge.lean`.
- `Erdos482Stoll/Explicit.lean`: the argument.
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) metadata.

## The argument

By induction on $n$, $u_{2n} = \lfloor t g^{n-1} \rfloor + g^n$ (with $\lfloor t/g \rfloor = 0$
at $n = 0$). Given this, the odd term is pinned to $u_{2n+1} = 1 + g + \cdots + g^{n-1}$ (the empty sum $0$ at $n = 0$) by the
two floor bounds, which is where the range of $\varepsilon$ is used; then
$b\,(u_{2n+1} + 1/(g-1)) = (t+g) g^n$, so $u_{2n+2} = \lfloor t g^n \rfloor + g^{n+1}$. The
difference formula follows.

## Checking

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Lean `v4.37.0-rc1`, Mathlib pinned in `lake-manifest.json`. The theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Provenance and disclosure

The proof was written by AI agents and checked by Lean; no human edited the Lean source, and no
human has reviewed the mathematics line by line. It was first written against formal-conjectures
and moved here, unchanged apart from the theorem's name in `Erdos482Stoll/Explicit.lean`,
because long proofs are kept outside that repository. Details are in `formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- T. Stoll, *On families of nonlinear recurrences related to digits*, J. Integer Seq. 8 (2005),
  Article 05.3.2.
- R. L. Graham, H. O. Pollak, *Note on a nonlinear recurrence related to $\sqrt 2$*, Math. Mag.
  43 (1970), 143–145.
