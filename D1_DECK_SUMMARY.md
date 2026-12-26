# D1 deck: concise theorem summary

Date: 2026-12-26

This is a clean overview; the detailed proofs and audit notes are in
`D1_DECK_PROOF_ATTEMPT.md` and `team/`. All statements are for finite
simple graphs unless stated otherwise.

## Definition

For a graph \(G\) and \(S\subseteq V(G)\), let \(e(G[S])\) be the number of
edges induced by \(S\), and set

\[
P_G(x)=\sum_{S\subseteq V(G)}x^{e(G[S])}.
\]

The vertex-deleted induced-edge-count deck is the multiset

\[
D1(G)=\{P_{G-v}(x):v\in V(G)\}.
\]

All restricted-class statements below are **class-relative** unless
explicitly stated: if two graphs in the named class have the same D1, they
are isomorphic. A collision between different classes has not been ruled
out.

For \(n\ge3\), D1 determines \(n\), \(m=e(G)\), and the degree sequence.
For \(n=2\), \(K_2\) and \(2K_1\) have the same D1, so \(n\ge3\) is
essential for the general statements.

## Proven facts

1. **Degree-sequence classes.** Every unigraph (a graph uniquely determined
   by its degree sequence) is D1-determined; in particular complete
   multipartite graphs are covered.

2. **Leaf-neighbour invariant.** For a tree \(T\), the card \(P_{T-v}\)
   determines \(d(v)\) from its degree and \(l(v)\) from its leading
   coefficient:
   \[
   [x^{e(T-v)}]P_{T-v}=2^{l(v)}.
   \]
   Hence D1 determines the paired multiset
   \(M(T)=\{(d(v),l(v)):v\in V(T)\}\).

3. **Diameter at most 4.** D1 determines every tree of diameter at most 4
   (using only \(M(T)\); the center is the unique \(d-l\ge2\) entry after
   deleting all \((1,0)\) entries in the diameter-4 case).

4. **Diameter 5.** D1 determines every tree of diameter 5 within the
   diameter-5 class. The proof uses the central edge, center-card formulas,
   and a coefficient-peeling lemma to recover the split of branch sizes.

5. **Spiders.** D1 determines every spider. The proof uses the theorem that
   the path polynomials \(p_m=P_{P_m}\) are pairwise coprime in
   \(\mathbb Q[x]\) for \(m\ge2\), so the hub-card product determines the
   leg-length multiset.

6. **Short caterpillars.** D1 determines every caterpillar of core-path
   length at most 4 (equivalently, all caterpillar diameter-5 trees).
   Longer core is open. \(L_2\) and \(L_3\) are proved: for core length at
   most 3, \(P_T\) alone determines \(M(T)\); \(L_4\) remains open.

7. **Diameter 6, restricted classes.** D1 determines:
   - class \(G\): every branch has exactly one positive depth-2 child;
   - class \(G^0\): leaf branches are also allowed, provided the number of
     long branches is at least 3;
   - class \(H_p\): every branch has exactly \(p\ge1\) positive depth-2
     children, when \(k\ne p+1\);
   - mixed class \(M\): every branch has \(p_i\ge1\) positive children and
     all \(z_i\ge1\) (no bound on \(p_i\)).

8. **Arithmetic lemma.** For every finite multiset of positive integers
   \(T\),
   \[
   T\longmapsto\prod_{t\in T}(1+2^{-t})
   \]
   is injective (arbitrary size). The proof uses the standard
   Bang–Zsigmondy theorem and the unique multiplicative relation
   \((2^1+1)^2=2^3+1\).

## Open points

- General diameter-6 trees; in particular the label-collision windows
  \(k=p+1\) with some \(z_i=0\), zero/leaf-branch mixtures, and mixed
  branch sizes not covered by class \(M\).
- All caterpillars: \(L_4\) and the endpoint-tail lemma remain open.
- Trees of diameter at least 7.
- All trees and all simple graphs.
- Cross-diameter/class collisions and D1-determinedness of diameter.
- No D1 counterexample has been found; no claim of literature novelty.

For arbitrary simple graphs, D1-completeness would imply the classical
graph reconstruction conjecture, since equal vertex-decks force equal D1
decks. It is therefore not a near-term consequence of the restricted
results here.

## Computational evidence (not proofs)

- all simple graphs through n=9: 0 D1 collisions;
- all trees through n=17: 0 D1 collisions;
- diameter-6 trees through n=18: the refined invariant
  \(M_1(T)=\{(d(v),l(v),P_{T-v}(0))\}\) had 0 collisions;
- the explicit n=19 diameter-6 pair in `team/d1-diameter6b.md` has equal
  \(M\) and equal center card but **different full D1**.

## Source map

- Full chronological proofs/notes: `D1_DECK_PROOF_ATTEMPT.md`
- Team reports and audit trail: `team/README.md`
- Literature/novelty notes: `ORIGINALITY_SEARCH.md`
