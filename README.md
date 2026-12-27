# A sheaf realizing the four-term spinor

**Jared Castorena & GPT Astra 6.3 & Gemini**

[Read the paper (PDF, 4 pages)](FourTermSpinor.pdf) · [LaTeX source](FourTermSpinor.tex) · [Lean proofs](FourTermSpinor.lean)

Choose a point $p$ on a complex abelian surface $A$ and a point $q$ on another such surface $B$. In the product $X=A\times B$, the two surfaces $\lbrace p\rbrace\times B$ and $A\times\lbrace q\rbrace$ meet at the point $(p,q)$. The local functions that vanish on their union form the ideal sheaf $F=I_p\boxtimes I_q$.

**If we deform the complex structure of $X$, when can $F$ deform with it?**

To first order, we can deform $A$ and $B$ independently and carry $F$ along. Any nonzero component that mixes the two factors obstructs a lift of $F$.

## Where the four terms come from

Write $P$ and $Q$ for the point classes pulled back from $A$ and $B$. Each point ideal contributes one factor to the Chern character of $F$.

$$
\mathrm{ch}(F)=(1-P)(1-Q)=1-P-Q+PQ.
$$

The last term records the intersection point. Section 2 shows how to recover all four terms from a single spinor.

$$
f=(e_{01}+e_{67})(e_{23}+e_{45})
=e_{0123}+e_{0145}+e_{2367}+e_{4567}.
$$

Here $e_{ij}$ means $e_i\wedge e_j$. The indices $0,1,6,7$ belong to $A$, and $2,3,4,5$ belong to $B$. Acting on the chosen holomorphic volume form, the four terms of $f$ give $1,-Q,-P,PQ$, in that order. Their sum is the Chern character of $F$. This is what it means for the sheaf to *realize* the spinor.

## Two directions, one index apart

In an exterior product, a repeated index makes the term vanish. Try wedging $f$ with two different classes.

- **Within $A$**, take $e_{06}$. Every term of $f$ contains either $0$ or $6$, so $e_{06}\wedge f=0$.
- **Across $A$ and $B$**, take $e_{04}$. The term $e_{2367}$ survives, giving $e_{04}\wedge f=e_{023467}\ne 0$.

Section 3 proves that Hochschild evaluation on $F$ is surjective in every degree. A class acts trivially on $F$ exactly when its exterior product with $f$ vanishes. **In degree two, this action is the obstruction to lifting the sheaf.**

Section 4 explains why changes to the individual factors cannot cancel a mixed obstruction. Multiplication by $f$ sends all 16 mixed basis elements to distinct basis elements with three indices from each surface. Every surviving term from a single factor has four indices from one surface and two from the other. The kernel in $\mathrm{HH}^2(X)$ has dimension 10, with five dimensions from each factor.

## Checking the calculation in Lean

The paper gives the geometric proof. The Lean file checks the exterior algebra calculations using only the Lean standard library.

| Result | What Lean checks |
| --- | --- |
| [`realization`](FourTermSpinor.lean#L91) | The four signed images of the volume form |
| [`rank_certificate`](FourTermSpinor.lean#L108) | The distinct nonzero rows have disjoint supports, with counts $1,8,18,8,1$ in degrees zero through four |
| [`kernel_iff`](FourTermSpinor.lean#L152) | A degree-two class lies in the kernel exactly when its mixed coefficients vanish and it satisfies one equation on each factor |

With Elan installed, run this command from the repository directory.

```sh
lean +leanprover/lean4:v4.36.0 FourTermSpinor.lean
```

On success, Lean prints the axioms used by each of the three results and exits without errors.

## License

The [paper](FourTermSpinor.pdf) and its [LaTeX source](FourTermSpinor.tex) are licensed under [Creative Commons Attribution-NonCommercial 4.0 International (CC BY-NC 4.0)](https://creativecommons.org/licenses/by-nc/4.0/).

You may share and adapt the paper for noncommercial purposes. Please credit the authors, link to the license, and indicate any changes.

This license applies only to the paper and its LaTeX source. The [Lean file](FourTermSpinor.lean) has no separate software license at present.
