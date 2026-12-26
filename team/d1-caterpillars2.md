# D1 deck: all spiders are D1-determined

Date: 2026-12-23  
Author: `d1-counterexample` (team task-57)  
Scope: finite simple graphs; `D1(G)` is the multiset of
`P_{G-v}(x) = sum_{S subseteq V(G-v)} x^{e(G-v)[S]}`.

## 0. Summary

- **Main theorem proved here.** D1 determines every spider up to isomorphism.
  No case split on leg lengths or computational check is needed.
- The proof completes the reduction from the previous report:
  let `p_n(x)=P_{P_n}(x)` be the polynomial of the path on `n` vertices.
  We prove that
  \[
  \gcd(p_m,p_n)=1\quad\text{in }\mathbf Q[x]\quad\text{for all }m\ne n,\ m,n\ge 2.
  \]
  Hence a product of path polynomials determines its multiset of factors
  (up to the scalar factors `p_1=2`, handled by counting length-1 legs).
- Since the hub card of a spider is exactly the product of the path
  polynomials of its legs, D1 recovers all leg lengths.
- The proof of pairwise coprimality is algebraic: it excludes a root-of-unity
  ratio of the two characteristic roots attached to any root of `p_n`.
- **Caterpillars beyond core length 4 remain open.** Section 5 records an
  exact endpoint-tail reduction and the `P`-collision that blocks a naive
  endpoint-peeling induction. No D1 counterexample is known.

## 1. Path polynomials

For `n >= 0`, let `p_n(x)=P_{P_n}(x)`, where `P_0` is the empty path
(so `p_0=1`) and `P_1` is a single vertex (so `p_1=2`).

For `n >= 2`, applying the leaf-deletion identity
\[
P_H=(1+x)P_{H-\ell}+(1-x)P_{H-\{\ell,p\}}
\]
to an end leaf `ell` of `P_n` and its neighbour `p` gives
\[
p_n=(1+x)p_{n-1}+(1-x)p_{n-2}. \tag{1}
\]
Equivalently, with
\[
a=1+x,\qquad b=1-x, \tag{2}
\]
we have `p_n=a p_{n-1}+b p_{n-2}`.

For every `n >= 2`, `p_n` is monic of degree `n-1` and has constant term
`p_n(0)=F_{n+2}` (a Fibonacci number), though the latter formula will not be
needed. Also
\[
p_n(1)=2^n, \tag{3}
\]
because `P_H(1)=2^{|V(H)|}`.

## 2. Pairwise coprimality of the path polynomials

**Lemma 1 (characteristic ratio at a root of `p_n`).**
Let `n >= 2` and let `alpha` be a complex root of `p_n`. Let `r_1,r_2` be the
roots of
\[
t^2-(1+\alpha)t+(\alpha-1)=0. \tag{4}
\]
Equivalently, `r_1,r_2` are the characteristic roots for the recurrence (1)
specialized at `x=alpha`:
\[
r^2=a r+b,\qquad a=1+\alpha,\quad b=1-\alpha.
\]
Then:

1. `r_1,r_2` are nonzero and distinct;
2. `r_i+b != 0` for `i=1,2`;
3. `r_1/r_2` is **not** a root of unity.

*Proof.* Let `a=1+alpha`, `b=1-alpha`. Since `p_n(1)=2^n != 0`, we have
`alpha != 1`; hence `r_1r_2=alpha-1 != 0` by (4), so both roots are nonzero.

If `r_1=r_2=r`, then `a=2r` and `alpha-1=r^2`, so `b=1-alpha=-r^2`.
The recurrence has repeated characteristic root `r`; using the basis
`r^k` and `k r^k`, and the initial values, one obtains
\[
p_k(\alpha)=r^k\bigl((k+1)-kr\bigr).
\]
(Equivalently, use `q_k=k r^{k-1}` and `p_k=q_{k+1}+bq_k`.) Since `r != 0`,
`p_n(alpha)=0` would imply `(n+1)-nr=0`, i.e. `r=(n+1)/n`. But
`r_1=r_2` also gives `r^2-2r+2=0` (from `alpha-1=r^2` and `1+alpha=2r`),
whereas
\[
\left(\frac{n+1}{n}\right)^2-2\frac{n+1}{n}+2
=\frac{n^2+1}{n^2}\ne 0.
\]
Contradiction. Thus `r_1 != r_2`.

For (2), if `r_i+b=0`, then `r_i=-b`; substituting into `r_i^2=a r_i+b`
gives `b^2=-ab+b`, hence `b(a+b-1)=0`. But `b!=0` and `a+b=2`, so
`a+b-1=1 !=0`, a contradiction.

For (3), put
\[
\rho=\frac{r_1}{r_2},\qquad s=r_2,\qquad r_1=\rho s.
\]
Then `rho,s != 0`. From `r_1+r_2=1+alpha` and `r_1r_2=alpha-1`, we have
`1+alpha=2+rho s^2`, so
\[
\rho s^2-(\rho+1)s+2=0. \tag{5}
\]
Let
\[
q_k=\frac{r_1^k-r_2^k}{r_1-r_2}\quad(k\ge 0).
\]
Then `q_0=0`, `q_1=1`, and the recurrence gives `p_k=q_{k+1}+bq_k`. Hence
\[
p_k(\alpha)
=\frac{r_1^k(r_1+b)-r_2^k(r_2+b)}{r_1-r_2}. \tag{6}
\]
Using `b=1-alpha=-r_1r_2=-rho s^2`, we get
`r_1+b=rho s(1-s)` and `r_2+b=s(1-rho s)`. Setting (6) equal to zero for
`k=n`, and using `s!=0`, `rho!=1`, gives
\[
\rho^{n+1}(1-s)=1-\rho s. \tag{7}
\]

Now suppose, for contradiction, that `rho` is a root of unity.

If `rho^n=1`, then (7) becomes `rho(1-s)=1-rho s`, hence `rho=1`, contradicting
`r_1!=r_2`. Therefore `rho^n!=1`. Solving (7) for `s`,
\[
s=\frac{1-\rho^{n+1}}{\rho(1-\rho^n)}. \tag{8}
\]
Substitute (8) into (5). With `N=1-rho^{n+1}` and `D=rho(1-rho^n)`,
equation (5) becomes
\[
\rho N^2-(\rho+1)ND+2D^2=0.
\]
Expanding and cancelling the nonzero factor `rho^{n+2}` yields
\[
\rho^n+\rho^{-n}+\rho+\rho^{-1}-4=0. \tag{9}
\]
Write `rho=e^{i\theta}` (since `|rho|=1`). Dividing (9) by 2 gives
\[
\cos(n\theta)+\cos(\theta)=2.
\]
Both cosines are at most 1, so equality forces `cos(theta)=1` and
`cos(n theta)=1`; in particular `rho=e^{i theta}=1`, contradicting
`r_1!=r_2`. Thus `rho` is not a root of unity. ∎

**Theorem 1 (pairwise coprimality).**
For all `m!=n` with `m,n>=2`,
\[
\gcd(p_m,p_n)=1\quad\text{in }\mathbf Q[x].
\]

*Proof.* Suppose for contradiction that `p_m` and `p_n` have a common complex
root `alpha`; without loss of generality `m<n`. Let `a=1+alpha`, `b=1-alpha`
and let `r_1,r_2` be as in Lemma 1. By Lemma 1, `r_1,r_2` are distinct and
nonzero, `r_1+b` and `r_2+b` are nonzero, and `rho=r_1/r_2` is not a root of
unity.

By (6), `p_m(alpha)=p_n(alpha)=0` gives
\[
r_1^m(r_1+b)=r_2^m(r_2+b),\qquad
r_1^n(r_1+b)=r_2^n(r_2+b).
\]
Dividing the two equations by `r_2^m(r_1+b)` and `r_2^n(r_1+b)` respectively
gives
\[
\rho^m=\frac{r_2+b}{r_1+b}=\rho^n.
\]
Since `rho!=0`, this implies `rho^{n-m}=1`, i.e. `rho` is a root of unity.
Contradiction. Hence `p_m,p_n` have no common complex root, and since they
are polynomials over `Q` with leading coefficient 1, their gcd is 1. ∎

## 3. Product uniqueness for path polynomials

**Corollary 2.** Let `(\ell_1,...,\ell_k)` and `(m_1,...,m_k)` be two
multisets of `k` positive integers. If
\[
\prod_{i=1}^k p_{\ell_i}(x)=\prod_{j=1}^k p_{m_j}(x),
\]
then the two multisets are equal.

*Proof.* For `r>=2`, `p_r` is monic of degree `r-1`. The only constant
polynomial among the `p_r` is `p_1=2`. Comparing leading coefficients of the
two products gives
\[
2^{\#\{i:\ell_i=1\}}=2^{\#\{j:m_j=1\}},
\]
so the number of entries equal to 1 is the same on both sides. Cancel the
common power of 2.

For every `r>=2`, the polynomials `p_r` are pairwise coprime by Theorem 1.
Fix any `r>=2` and any irreducible factor `f` of `p_r` in `Q[x]`. Since `f`
divides none of the `p_s` with `s!=r`, comparing the exponent of `f` in the
two products gives
\[
\#\{i:\ell_i=r\}=\#\{j:m_j=r\}.
\]
(Here `v_f(p_r)>=1` is the same on both sides.) This holds for every `r>=2`,
so all multiplicities agree. ∎

## 4. D1 determines every spider

Recall that a spider is a tree with at most one vertex of degree at least 3.
If its maximum degree is at most 2, it is a path and is determined by `n` and
the number of edges, both of which D1 determines. Now let `T` be a spider
with a unique vertex `h` of degree `k>=3` (the hub). All other vertices have
degree 1 or 2, and `T` consists of `k` paths (legs) of positive lengths
`\ell_1,...,\ell_k` meeting only at `h`.

**Theorem 3.** `D1(T)` determines every spider `T` up to isomorphism.

*Proof.* D1 gives the degree of every vertex: as recalled from
[d1-counterexample.md](d1-counterexample.md), the polynomial degree of the
card `P_{T-v}` is `n-1-d(v)`. Thus the hub `h` is recognizable, and the card
`P_{T-h}` is the unique card whose polynomial degree is `n-1-k`; every other
vertex has degree at most 2, so its card has degree at least `n-3`, while
`n-1-k<=n-4`.

Deleting `h` leaves the disjoint union of `k` paths `P_{\ell_1},...,P_{\ell_k}`.
Since `P` is multiplicative on disjoint unions,
\[
P_{T-h}(x)=\prod_{i=1}^k P_{P_{\ell_i}}(x)
=\prod_{i=1}^k p_{\ell_i}(x).
\]
The number `k` is already known from D1 (the hub degree). By Corollary 2, this
product determines the multiset `{\ell_1,...,\ell_k}`. A spider is determined
up to isomorphism by its leg-length multiset, so `T` is determined. ∎

Thus the path-polynomial reduction announced in
[d1-caterpillars.md](d1-caterpillars.md) is now unconditional.

## 5. Caterpillars: what remains

The theorem in [d1-caterpillars.md](d1-caterpillars.md) proves D1 completeness
for caterpillars with core path of length at most 4 (equivalently diameter at
most 5). The present argument does not extend that proof to arbitrary core
length. The remaining obstruction can be stated precisely.

Let `T=(a_1,...,a_r)` be a caterpillar with `r>=2`, `a_1,a_r>=1`. From
`M(T)`, D1 identifies the two endpoint core vertices as precisely the
non-leaf vertices whose pair `(d,l)` satisfies `d-l=1`; the internal core
vertices have `d-l=2`. Hence D1 contains the two endpoint card polynomials
\[
2^{a_1}P_{S_2}(x),\qquad 2^{a_r}P_{S_{r-1}}(x), \tag{10}
\]
where `S_2` is the tree obtained from `T` by deleting the first endpoint
`v_1` (and its leaves), and `S_{r-1}` is the analogous prefix after deleting
`v_r`. These are themselves caterpillars (possibly with a smaller core).

A possible strengthening of the induction would be the following
**endpoint-tail lemma**:

> If two caterpillars have the same `M(T)` and the same multiset of endpoint
> card polynomials (the cards with `d>=2`, `d-l=1`), then they are isomorphic.

If this lemma were proved, a short induction would show that D1 determines all
caterpillars. It is open here. The single-polynomial endpoint peeling stops
because `P` is not injective on caterpillars: with
\[
A=(2,2,0,1,1),\qquad B=(2,0,1,2,1),
\]
one has `P_A=P_B` (see [d1-counterexample.md](d1-counterexample.md)), so the
endpoint card `2^c P_A=2^c P_B` of `(c,2,2,0,1,1)` and
`(c,2,0,1,2,1)` cannot distinguish those two suffixes. The example is not a
D1 collision; it only shows why the endpoint-tail lemma needs **both** endpoint
cards and the full deck data, not just one peeled card.

No D1 counterexample is known, and no large-scale enumeration was used in this
report.

## 6. Status

| Class | Status |
|---|---|
| all trees of diameter `<= 4` | proved (previous report) |
| caterpillars with core length `<= 4` (`diameter <= 5`) | proved (previous report) |
| all caterpillars | open; reduced above to the endpoint-tail lemma |
| all spiders | **proved here** via Theorem 1 and Theorem 3 |
| pairwise coprimality of `p_2,p_3,...` | **proved here** (Theorem 1) |
| D1 counterexample | none constructed |
