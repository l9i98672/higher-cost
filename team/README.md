# D1 research team reports (2026-12-23)

Three teammates worked on the D1 induced-edge-count deck problem.

- `d1-counterexample.md` (task-51): proves D1 determines every tree of
  diameter at most 4 via the paired invariant
  `M(T) = {(d(v), l(v))}`, where `l(v)` is the number of leaf neighbours;
  gives explicit obstructions showing `P_H` alone does not determine a tree
  (n=10 tree pair; n=11 caterpillar pair) and that `M(T)` does not determine
  caterpillars.
- `d1-diameter4.md` (task-50): proves the center-card matching conjecture
  and gives an explicit reconstruction algorithm for diameter-4 trees;
  includes a cross-check of `d1-counterexample.md`'s shorter Theorem 2.
- `d1-audit.md` (task-52): audits Proposition 1-9 and documents corrections:
  complete-multipartite multiplicity formula; quadratic roots are `2^a,2^b`;
  n≥3 is necessary; literature relation to subgraph component polynomial /
  reconstruction. Also records two small Lean-checked counting lemmas.
- `d1-diameter5.md` (task-53): proves all diameter-5 trees are D1-recoverable
  (class-relative); uses center cards, `F_a/G_a`, and a coefficient-peeling
  lemma to recover the split of branch sizes between the two center sides.
- `d1-caterpillars.md` (task-54): proves D1 determines all caterpillars of
  core-path length ≤4 (diameter ≤5); records the conditional spider
  reduction via pairwise coprimality of path polynomials.
- `d1-audit2.md` (task-55): audits the two new reports; main proofs pass;
  notes a few typo/scope issues in the reports (edge-count name collision
  `m`, leaf counts in an example, the z1 factor in the side note, and the
  class-relative statement).
- `d1-caterpillars2.md` (task-57): proves all spiders are D1-determined
  (class-relative) via pairwise coprimality of the path polynomials
  `p_m=P_{P_m}`; leaves longer caterpillars open.
- `d1-diameter6.md` (task-56): diameter-6 structure/card formulas, explicit
  M(T) ambiguity examples, one restricted subclass theorem, and exact
  open reductions (C1) center-card identification and (C2) branch
  allocation from `(M, center card)`.
- `d1-audit3.md` (task-58): audits the spider coprimality proof and the
  diameter-6 report; main arguments pass, with minor wording typo notes.
- `d1-diameter6b.md` (task-60): refutes the proposed `(M, center card)`
  reconstruction (explicit n=19 pair with same M and center card but
  non-isomorphic), shows the naive center-label criterion fails, and proves
  a larger restricted class `G`.
- `d1-all-caterpillars.md` (task-59): reduces all caterpillars to an
  endpoint-tail lemma; gives transfer-matrix formulas and precise obstacles;
  the lemma remains unproved.
- `d1-audit4.md` (task-61): audits both reports; core results pass, with
  small note corrections (e.g. `W_z(t)=W_t(z)` symmetry, sufficient vs
  exact reduction).
- `d1-caterpillars3.md` (task-62): shows even `(M(T), P_T)` does not
  determine a caterpillar; endpoint-tail lemma still open.
- `d1-diameter6c.md` (task-63): extracts constant terms
  `P_{T-v}(0)` (independent-set counts) as a new invariant and proves class
  G (each branch one positive depth-2 child); full diameter 6 remains open.
  The two latest reports have not yet received a separate audit pass.
- `d1-diameter6d.md` (task-66): moves class G to `G^0` (allow leaf branches)
  for `r≥3`; leaves `r=2,e≥1` open; expands M1 finite check to n≤18.
- `d1-caterpillars4.md` (task-65): proves `L_2` and a conditional promotion
  `L_4 ⇒ D1 completeness for core length≤5`; `L_3,L_4` open.
- `d1-audit5.md` (task-64): audits the constant-term class G report and the
  caterpillar obstruction; main arguments pass, minor notation notes.
- `d1-diameter6e.md` (task-67): proves class H (every branch has exactly two
  positive depth-2 children) except `k=3` with some `z_i=0`; proves the
  two-factor `g`-product injectivity lemma.
- `d1-caterpillars5.md` (task-68): proves `L_3` for caterpillars of core
  length 3; `L_4` remains open.
- `d1-audit6.md` (task-69): audits task-65/66 reports; main results pass,
  with wording/boundary notes (e.g. n=2 `L_2`).
- `d1-diameter6f.md` (task-70): proves a p=3 subcase of the g-product
  injectivity (minimal element unique or all equal); leaves other windows
  open. `d1-caterpillars6.md` (task-71): explicit equal-(S,P(0),P(-1),
  [x^{n-3}]P) pair with different M, showing naive L3 invariants do not
  immediately prove L4.
- `d1-audit7.md` (task-72): audits H and L3; identifies a k=3 label-count
  correction in H (center (3,0) also has d-l=3), while the corrected
  class H theorem stands.
- `d1-diameter6g.md` (task-74): completes p=3 `g`-product injectivity and
  proves class `H_3` for `k≠4`; `k=4` and p≥4 remain open.
- `d1-caterpillars7.md` (task-75): proves the minimum core value and its
  multiplicity are determined by `P_T` for all-positive core; all-equal L4
  case solved.
- `d1-audit8.md` (task-73): audits task-70/71 reports; records type-I
  leading-bit correction for p=3, and verifies L4 obstruction numbers.
- `d1-audit9.md` (task-76): audits `d1-diameter6g` and `d1-caterpillars7`;
  P3 proof needs a corrected leading-bit lemma (fixed in audit), H3 then
  holds; minimum-value lemma verified.
- `d1-gproduct-general.md` (task-77): proves the arbitrary-p injectivity
  theorem via Bang–Zsigmondy and the unique relation `(2^1+1)^2=2^3+1`;
  consequence H_p (k≠p+1) and mixed class M (all p_i≥1,z_i≥1).
- `d1-diameter6h.md` (task-78): minimal-element peeling and class D_p,
  now largely subsumed by the general G theorem.
- `d1-caterpillars8.md` (task-79): second-lowest `u`-coefficient lemma;
  solves L4 subcase t=3 with a unique larger value `>2m`.
- `d1-audit10.md` (task-80): audits the general G theorem, class M and
  the second-coefficient lemma; all pass.

The integrated proof draft is `../D1_DECK_PROOF_ATTEMPT.md`.

No large-scale enumeration was used; small finite checks are exploratory
and are not proof. All new statements are class-relative: they do not yet
exclude a collision between different diameter classes.
