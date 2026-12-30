# Finite separations for monotone DNF

The central comparison is [Address.single_order](Family.lean). For every integer r ≥ 16 it gives a nonconstant monotone DNF and an exact plan on the **same inputs**. The construction has 4r selector bits and 8r blocks of b = 2^r payload bits. The adaptive plan costs at most 20r in expectation. Every fixed order costs at least 8rb / 524288, even given all selectors and up to r extra payload probes free. The last inequality of the theorem compares the two totals directly.

Since n = 4r + 8r·2^r, the factor 2^r / 1310720 is of order n / log n. The theorem is finite and uniform in r. Converting it to asymptotic notation, allowing unused bits and interpolating between sizes are mathematical arguments outside Lean. Sections 7–8 give the more general construction.

## Reading the statements

* [Model](Model.lean) sums costs over two uniform finite cubes. Division by the common number of inputs converts each sum to an expected cost. A one is represented by membership of an index. [Common](Common.lean) specifies the row design and counts hits.
* [Separation](Separation.lean) combines the bounds. `represented` explicitly requires a nonconstant function and an expansion as a finite disjunction of positive terms. [Expansion](Expansion.lean) and [GuardExpansion](GuardExpansion.lean) bound both the number of terms and their width.
* [Adaptive](Adaptive.lean) gives a plan that queries all selectors, queries a payload set depending on the selectors, then returns a certified answer or reads the full payload. `Plan.Valid` checks the answer on every input where the plan stops early. The fallback charges even repeated tests and can evaluate the known function from all values. Unrolling the plan into a decision tree only reduces cost.
* [Rows](Rows.lean) bounds the fraction of rows exposed by a small set. [Design](Design.lean) proves existence of one assignment that works for all such sets before any order is chosen. [Selectors](Selectors.lean) counts selector inputs simultaneously escaping a menu of prefixes. [Payload](Payload.lean) controls failed rows.
* [Paid](Paid.lean) defines `certifies`. Each input can select a different order. All selectors are revealed for free. A prefix of payload probes and up to r further positions must determine the answer against every completion. The formal order is an infinite word, allowing repetitions. A permutation is covered by extending it arbitrarily past its end. [Charge](Charge.lean) sums the pointwise bounds.
* [Groups](Groups.lean) constructs a partition. [ShieldTail](ShieldTail.lean) bounds the probability that a group passes. [Pivotal](Pivotal.lean) shows relevance by two explicit completions. [Early](Early.lean) counts the charges. In [Skipping](Skipping.lean), `scans` requires payment for up to r/2 exceptional positions chosen on the input and every later pivotal test. Injectivity on the first 8rb steps makes the word a permutation there. The preceding positions are all revealed when testing relevance. This relaxes any restriction on the information used to choose the order.
* [Cutoff](Cutoff.lean) proves upper bounds for one prefix and a menu of at most 2^k prefixes by cutting a binary tree at depth k. It includes certification and the count of long inputs. The extension to g extra probes in Section 6 is written.

The two main finite results in [Separation](Separation.lean) quantify over all m satisfying 4m·8rb ≤ 2^(2r). The skipping result also requires r and b divisible by 16 and at least 16, with 65536 ≤ 8rb. Both assume b ≤ 2^r. The paper supplies the translations to the cost models, the parameter choices and asymptotics, and the consequences for initial adaptive tests and decision diagrams. There is no formal claim about prior work, actual projects or human verification.

## Selected estimates for the term-count theorem

[Noise.lean](Noise.lean) · One-sided perturbations. Start with a fair bit string, then independently change each zero to one with probability $2h$. Write $K$ for conditional expectation over these changes. For $0\le h\le 1/4$, $p=2-h$ and $f\ge0$, `RouteNoise.tensor` proves

$$
\mathbb E_{1/2}(Kf)^2 \le
\left(\mathbb E_{1/2+h} f^p\right)^{2/p}.
$$

`tensor_down` handles the reverse perturbation. The Lean proof divides by the mean in the one-bit argument and bounds the mixed term of a quadratic in the product step. For a collection of events with at most $T$ occurring at any input, each of tilted probability at most $b$, `light` and `light_down` bound the fair probability of any conditional probability above $\tau$ by $T b^{h/(2-h)}/\tau^2$. The Lean parameter `B` denotes $b$ here. Apply this on the unexposed bits at a fixed prefix, with $b=2^r\delta$.

[Packing.lean](Packing.lean) · Certificates. Fix the true-bit set $X$ of an input, a set $H$ of variables already included and a family of successful perturbed runs of total conditional mass $m$. Suppose the mass querying any one variable outside $H$ is at most $\tau$.

* `RoutePacking.true_terms` gives $m\le |P|\tau$ when downward runs each certify a term and $H$ alone does not certify truth. Here $P$ is the set of term labels selected by these runs. Each selected term is true on $X$.
* `sample_failure` bounds the failure mass by $(1-p)^{|P|}$ under the indicated joint inclusion probabilities for sampled labels. The variable sets may overlap.
* `false_bound` gives $m\le |R\setminus H|\tau$ for each term $R$ unrefuted by $H$ when the upward runs certify rejection.

[Band.lean](Band.lean) · Disjoint blocks. `RouteBand.fixed_order` gives a lower bound on expected payload tests for any fixed order, even with all selector values given for free. The first $s$ positions must be distinct, with $1024s\le Lk$ for $L$ labels and disjoint blocks of $k$ bits. For each selected layer of the selector cube let $\mu$ be the mean active count and let $g$ be the fraction of inputs with between $\mu/2$ and $2\mu$ active labels. The bound sums the layer probabilities times

$$
(g-1/8)_+\,s\,
\big(1-\exp(-(\mu/4)2^{-\lfloor k/32\rfloor})-2\mu\,2^{-k}\big)_+ .
$$

Here $x_+=\max(x,0)$. The formal exactness condition requires all completions at the actual stopping position to give the same answer. Correlations among the fixed selector sets are allowed.

**Scope.** The transcript comparison, the connection between tree runs and the finite hypotheses, the truncation and averaging steps, random design existence, adaptive costs, the larger-budget threshold construction and the asymptotic estimates remain written arguments. These three modules have no mutual dependencies. The [build record](kernel.txt) reports the axiom dependencies of 74 named results. These use only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the checks

Run the commands from this directory before changing the files. Python 3.11 or later uses only the standard library.

1. Run `python -B verify.py` for file integrity, source hashes and recorded axiom reports. This does no proof checking. The manifest detects changes relative to the distributed copy.
2. With Lean 4.34.0 and Lake installed, run the following commands to obtain the [pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/5ed2965256430c3649e86755f9576b54eca72435) and rebuild. Fetching dependencies may require network access.

~~~sh
lake update
lake exe cache get
lake env python -B verify.py --lean
~~~

For an existing local installation, use the following instead. The Mathlib checkout must already have the required modules and Lake dependencies built.

~~~sh
python -B verify.py --lean --bin /path/to/lean/bin --mathlib /path/to/mathlib
~~~

The script builds each source with warnings treated as errors, checks the printed axiom lists and invokes `leanchecker -v` on each newly compiled module in a temporary directory. The recorded run reused prebuilt Mathlib binaries.

## Separate proof-term replay

The [compressed export](proof.ndjson.xz) contains the dependency closure of the 26 printed statements. [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) checked 29,182 declarations, including library dependencies. To reproduce that check independently of an installed Lean environment, build the linked Nanoda revision with `cargo build --release` or supply a compatible executable.

~~~sh
python -B replay.py /path/to/nanoda_bin
~~~

The script inspects the target names and axiom inventory, decompresses the export into a temporary directory, runs Nanoda and compares all 74 printed statements with [readback.txt](readback.txt). It then replaces the proof of `Address.single_order` by the proposition itself. The test requires rejection of that modified file. Allow about 400 MB of free space for the temporary export.

To generate an export from a fresh source build, append `--exporter /path/to/lean4export` to either command using `--lean`. Use [lean4export at the recorded revision](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), built with Lean 4.34.0. This writes an uncompressed `rebuilt.ndjson`. Generated names may depend on the build environment. Nanoda checks the supplied declarations against one another. Correspondence to upstream Mathlib and to the mathematical interpretation requires separate inspection.

The export includes machine-readable declarations from Lean and Mathlib, with their dependencies, converted to NDJSON. The [Apache 2.0 license](Apache-2.0.txt) accompanies those upstream materials. No toolchain binaries are distributed here.
