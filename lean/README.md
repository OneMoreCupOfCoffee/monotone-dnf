# Finite estimates for monotone DNF evaluation

This supplement checks three parts of the analysis for independent fair bits and fixed permutations with a charge for every test before stopping. The asymptotic theorem relies on further arguments in the paper.

## Correspondence with the proof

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

**Scope.** The transcript comparison, the connection between tree runs and the finite hypotheses, the truncation and averaging steps, random design existence, adaptive costs, the larger-budget threshold construction and the asymptotic estimates remain written arguments. The three modules have no mutual dependencies. The [build record](kernel.txt) reports the axiom dependencies of 26 named results. These use only `propext`, `Classical.choice` and `Quot.sound`.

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

The [compressed export](proof.ndjson.xz) contains the dependency closure of the 26 printed statements. [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) checked 28,756 declarations, including library dependencies. To reproduce that check independently of an installed Lean environment, build the linked Nanoda revision with `cargo build --release` or supply a compatible executable.

~~~sh
python -B replay.py /path/to/nanoda_bin
~~~

The script inspects the target names and axiom inventory, decompresses the export into a temporary directory, runs Nanoda and compares all 26 printed statements with [readback.txt](readback.txt). It then replaces the proof of `RoutePacking.hit_bound` by the proposition itself. The test requires rejection of that modified file. Allow about 200 MB of free space for the temporary export.

To generate an export from a fresh source build, append `--exporter /path/to/lean4export` to either command using `--lean`. Use [lean4export at the recorded revision](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), built with Lean 4.34.0. This writes an uncompressed `rebuilt.ndjson`. Generated names may depend on the build environment. Nanoda checks the supplied declarations against one another. Correspondence to upstream Mathlib and to the mathematical interpretation requires separate inspection.

The export includes machine-readable declarations from Lean and Mathlib, with their dependencies, converted to NDJSON. The [Apache 2.0 license](Apache-2.0.txt) accompanies those upstream materials. No toolchain binaries are distributed here.
