# The adaptivity gap for monotone DNF by term count

**Nicholas Beauchamp** · [ORCID](https://orcid.org/0009-0003-4940-3863) · Preprint v1 · 29 December 2026

[Read the six-page paper](monotone-dnf.pdf) · [LaTeX](paper/main.tex) · [Lean supplement](lean/README.md) · [Release files](https://github.com/OneMoreCupOfCoffee/monotone-dnf/releases/tag/v1)

## How much does choosing the next test help?

Consider $(x_1\land x_2)\lor(x_3\land x_4)$. If the first test reveals that $x_1=0$, an adaptive strategy can go straight to the second pair. A fixed permutation may stop once the answer is forced, but pays for every preceding position. On independent fair bits the two optimal expected costs in this example are $21/8$ and $25/8$, respectively.

Hellerstein, Kletenik, Liu and Witter [ask in Section 5](https://arxiv.org/pdf/2208.03810#page=12) whether monotone DNF can attain the lower bound they obtain using negations. For fair bits and unit test costs, the answer depends on how many terms are allowed.

Let $d=\log_2 n$. For nonconstant monotone DNF on at most $n$ variables with at most $M$ terms, $M\ge n$, the maximum ratio of optimal fixed-order cost to optimal adaptive cost satisfies

$$
\mathcal G(n,M)=\Theta\left(\frac{n}{d}
\min\left\{1,\frac{\ln d+\ln(M/n)}{\sqrt d}\right\}\right).
$$

With a linear number of terms the maximum is of order $n\ln d/d^{3/2}$. The general DNF order $n/d$ is attained precisely when $\ln(M/n)=\Omega(\sqrt d)$. The bounds describe worst cases asymptotically. They do not estimate savings on a given instance.

## Guide to the proof

| Sections | Argument | Supplement |
| --- | --- | --- |
| 2–3 | Perturb the unseen bits upward and downward. Use the resulting certificates to construct a short prefix of a single order. | [Noise](lean/Noise.lean), [Packing](lean/Packing.lean), [transcript tests](diagnostics.py) |
| 4 | In the linear example the answer is usually false on the relevant layers, but many terms survive a short prefix. | [Band](lean/Band.lean) and [selector checks](diagnostics.py) |
| 5 | With more terms, an overlapping construction makes a true answer hard to certify for every order at once. | Written proof and finite selector checks |
| 6 | Compare optimal costs on small inputs. | [Exact enumeration](exact.py) |

## Reproduce the checks

From a complete checkout, run the following with Python 3.11 or later. The checks need only the standard library and run offline.

~~~sh
python -B verify.py
~~~

This verifies the [file digests](SHA256SUMS), checks all 7,581 labelled monotone truth tables on five variables and all smaller cases by two methods, tests the perturbation laws on a five-variable example, checks selected selector parameters, and checks the Lean supplement inventory. The largest five-variable ratio is $53/43$. These finite checks do not prove the asymptotic theorem.

For source compilation, kernel replay, and separate Nanoda checking of the exported declarations, see the [Lean verification guide](lean/README.md). The formalized estimates cover selected steps. The transcript argument, random design analysis and assembly of the theorem remain written mathematics.

To build the paper, change into the paper directory and run the following twice with a recent TeX Live distribution. The references are included in the source.

~~~sh
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

## Contributions and status

Nicholas Beauchamp directed the investigation. OpenAI Codex developed the arguments, exposition, code and formalizations. Anthropic Claude reviewed the main proof and reported independent computations. The preprint awaits specialist review. No human mathematical verification or priority determination is claimed.
