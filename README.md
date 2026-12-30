# The adaptivity gap for monotone DNF by term count

**Nicholas Beauchamp** · [ORCID](https://orcid.org/0009-0003-4940-3863) · Preprint v2 · 29 December 2026

[Read the paper](monotone-dnf.pdf) · [LaTeX](paper/main.tex) · [Lean guide](lean/README.md) · [Release files](https://github.com/OneMoreCupOfCoffee/monotone-dnf/releases/tag/v2) · [Hexagon record](https://hexagonmath.org/2612.11763)

## When must a testing strategy commit?

Consider $(x_1\land x_2)\lor(x_3\land x_4)$. When the first test gives $x_1=0$, an adaptive strategy can go straight to the second pair. A fixed order that charges every position must pay for $x_2$ if it is next. With independent fair bits and unit costs the optimal expected costs are $21/8$ and $25/8$. Skipping irrelevant tests closes the gap in this example.

For larger formulas an evaluator may choose the first $k$ tests adaptively, then commit to an order for the rest. How many adaptive tests suffice to guarantee a constant factor of the unrestricted optimum? Section 9 gives a worst-case answer. The maximum ratio over monotone DNF on at most $n$ variables has order

$$
\max\left\{1,\frac{n}{\log_2 n+k}\right\}.
$$

Even if irrelevant tests are free, a constant-factor guarantee requires a linear allowance of adaptive tests. This is a worst-case statement. It does not say that a particular instance will use the full allowance.

## The two comparisons

[Hellerstein, Kletenik, Liu and Witter, Section 5](https://arxiv.org/pdf/2208.03810#page=12) ask whether monotone DNF can match their lower bound for general DNF. Let $d=\log_2 n$. The denominator in each ratio is the expected number of tests in an optimal adaptive tree. The answer must be exact.

**Term count (Sections 2–5).** For fixed orders paying for every test up to determination and at most $M\ge n$ terms, the maximum ratio is

$$
\Theta\left(\frac{n}{d}\min\left\{1,\frac{\ln d+\ln(M/n)}{\sqrt d}\right\}\right).
$$

A linear term budget gives a strictly smaller order than the general DNF example. The full order is attainable when $\ln(M/n)=\Omega(\sqrt d)$.

**Choice of orders (Sections 6–8, new in v2).** Without a term cap, prepare $m$ orders and allow up to $g$ additional paid tests. Even if the cheapest order and exceptions can be chosen separately for each full input, the maximum ratio has order

$$
\max\left\{1,\frac{n}{d+\log_2 m+g}\right\}.
$$

This holds both for paid prefixes and for orders skipping irrelevant tests. The choice itself cannot certify a result. Only tested values count. An oracle choosing an order this way can beat a decision tree on some inputs and even in expectation. The commitment result above applies this lower bound to a procedure that only sees its test answers.

## What is checked?

| Result | Evidence |
| --- | --- |
| Single-order lower bound on an infinite family | [Family.lean](lean/Family.lean) compares an exact adaptive plan with every fixed order on the same monotone DNF |
| Lower bounds against many orders, with and without skips | [Separation.lean](lean/Separation.lean) gives uniform finite statements, including existence, DNF expansion, adaptive costs and order costs |
| Decision tree upper bounds | [Cutoff.lean](lean/Cutoff.lean) proves the finite cutoffs with no exceptions |
| Term-count theorem | Written proof with [selected Lean estimates](lean/README.md#selected-estimates-for-the-term-count-theorem) and [finite diagnostics](diagnostics.py) |
| Small cases | [Exact costs](exact.py) through five variables and [menus](menu.py) through four |

Parameter choices, asymptotic translations, the commitment corollary and the interpretation for decision diagrams remain written arguments. The full term-count theorem is not formalized.

## Reproduction

From a complete checkout use Python 3.11 or later and the standard library.

~~~sh
python -B verify.py
~~~

This checks the file digests and runs the finite tests and recorded proof inventory. To rebuild and replay the proofs or check the compressed export independently with Nanoda, follow the [Lean instructions](lean/README.md). The export includes library dependencies. Its declaration count is not a count of new theorems.

To build the paper, change to the paper directory and run the following twice with a recent TeX Live distribution.

~~~sh
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

[Version 1](https://github.com/OneMoreCupOfCoffee/monotone-dnf/releases/tag/v1) contains the original six-page term-count paper. Version 2 retains that result and adds the comparison among orders, the initial-test corollary, the finite formal construction and a small-instance checker for menus.

Nicholas Beauchamp directed the investigation. OpenAI Codex developed the mathematical arguments, exposition, code and formalizations. Anthropic Claude reviewed the original term-count argument and reported independent computations. The revised paper awaits specialist review. No human mathematical verification or priority determination is claimed.
