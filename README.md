# Convex Hulls of Great Subspheres and Gaussian Minima

**cyclemath — Public Version 0.1 (September 2026)**

This repository contains the public source and PDF of the preliminary research manuscript

> **Convex Hulls of Great Subspheres and Gaussian Minima**

**Edited and released by cyclemath.**

## Overview

Let \(\nu_1,\ldots,\nu_n\in \mathbb S^{d-1}\) be unit normals and let

\[
K=\operatorname{conv}\!\left(\bigcup_{i=1}^n
(\mathbb S^{d-1}\cap \nu_i^\perp)\right).
\]

Thus \(K\) is the convex hull of finitely many great \((d-2)\)-spheres of the unit sphere. In dimension three, these generators are great circles.

For \(G\sim N(0,I_d)\), define the associated Gaussian minimum

\[
M=\min_i |\langle G,\nu_i\rangle|.
\]

The manuscript studies the ordinary Euclidean volume of \(K\) and its relation to this Gaussian minimum, intrinsic volumes, active strata, spherical zones, and Kunisky's Gaussian-minimum conjecture.

## Main results

The principal identity proved in the manuscript is

\[
\operatorname{Vol}_d(K)
=
\kappa_d\bigl(1-\mathbb E M^2\bigr)-R_{n,d},
\qquad
R_{n,d}\ge 0,
\]

where \(\kappa_d=\operatorname{Vol}_d(B^d)\).

The manuscript also establishes:

- the exact second-intrinsic-volume identity
  \[
  V_2(K)=\pi\bigl(d-1-\mathbb E M^2\bigr);
  \]
- an explicit nonnegative active-stratum representation of \(R_{n,d}\) under signed affine general position;
- continuous extension of the total correction to arbitrary configurations;
- exact reduction to the span of the normals, including \(R_{n,d}=0\) whenever the normals span a subspace of dimension at most two;
- in dimension three, an explicit formula valid without general position, including multiple ties: each antipodal pair of positive active polygons of area \(A\) contributes
  \[
  \frac{2A(1-r)^2}{3r},
  \]
  where \(r\) is the circumcircle radius of the active polygon;
- a conditional sharp volume bound from the \(p=2\) part of Kunisky's Gaussian-minimum conjecture.

The equally spaced planar normal configuration attains the corresponding candidate sharp value unconditionally.

## What is not proved

The manuscript does **not** prove:

- Kunisky's Gaussian-minimum conjecture;
- Kunisky's volumetric zone conjecture;
- uniqueness of the volume-maximizing configuration;
- an exhaustive priority or novelty classification of all equivalent formulations in the literature.

The cylindrical / sine-polar description of the polar body is prior work and is not claimed as a new contribution.

## Status and AI assistance

This is an **AI-assisted research manuscript**. Generative AI, principally OpenAI's ChatGPT, was used to carry out a substantial majority of the mathematical exploration, conjecture formation, proof development, proof revision, and reproducible diagnostic checking underlying the manuscript.

**cyclemath formulated and directed the investigation, selected and challenged intermediate claims, requested repeated audits and corrections, and prepared the manuscript for public release.** The designation **“Edited and released by cyclemath”** is intended to record that role without representing the mathematical content as solely or primarily the unaided work of cyclemath.

The mathematical arguments and novelty assessment have **not received independent verification by a subject-matter expert**, and the manuscript has **not undergone peer review**. The results should therefore be read as a public preliminary research record pending independent scrutiny. The accompanying Lean formalization provides machine-checked proofs of the formalized statements; it does not constitute independent expert review, establish novelty, or by itself certify the correspondence between the informal manuscript and the formal specifications.

## Lean 4 formalization

The accompanying formalization, version 0.1, covers the numbered results of the September 2026 manuscript and supplementary proof targets. It does not prove Kunisky’s conjectures.

`ConvexGaussianLean.Theorem11Binding.theorem_1_1` in the integrated proof checks Theorem 1.1 against the protected type `ConvexGaussianLean.Spec.Theorem_1_1`. `ConvexGaussianLean.CompletionBinding.completionContract` has the protected type `ConvexGaussianLean.Spec.CompletionContract`, which collects every numbered result of the paper and the supplementary identities used by the proof. The correspondence table covers all numbered results and the supplementary targets. [Integrated proof](ConvexGaussian.lean) · [Correspondence table](verification/PROOF_MAPPING.md)

### Reproduce the verification

Use Bash on Linux, macOS, or WSL. Install Git and Elan, ensure that `lake` is on your path, and run these commands from the repository root. Elan selects Lean **4.37.0-rc1** from `lean-toolchain` (Lean commit `0b77e12952ad39077d80d8bd6b66d601f225c321`). The Lake configuration and lockfile pin Mathlib **v4.37.0-rc1** to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Elan](https://github.com/leanprover/elan) · [Toolchain file](lean-toolchain) · [Lockfile](lake-manifest.json)

```sh
sha256sum -c SHA256SUMS.txt # GNU coreutils; on macOS use shasum -a 256 -c SHA256SUMS.txt
lean --version
lake exe cache get
git -C .lake/packages/mathlib rev-parse HEAD
lake build
bash scripts/audit_axioms.sh
```

`lake exe cache get` downloads compiled Mathlib artifacts to save build time. The default build checks the ConvexGaussianLean library and the full integrated proof. Use `import ConvexGaussian` to load the theorems in Lean. The integrated proof is a single file of about 67,000 lines, so allow about 12 GB of free memory for the build and for the audit. The audit re-elaborates the integrated source in a temporary file, checks its declarations transitively, and verifies that its theorem inhabits the protected proposition. The GitHub Actions workflow is configured to run the build and audit on pushes and pull requests. [Workflow](.github/workflows/lean_action_ci.yml)

According to the accompanying verification report, the original formalization package passed its build and audits. The major theorems and all integrated declarations depend only on the permitted standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The audit found no dependency on `sorryAx` or on any project-specific unproved axiom. The integrated proof was produced from the modular development by concatenating its modules and qualifying names; a declaration-by-declaration comparison found the same statements and definitions in both. [Verification report](verification/VERIFICATION_REPORT.md) · [Axiom audit](verification/AXIOM_AUDIT.md)

## Related formulations and search terms

The same geometry can appear under several related descriptions. Relevant entry points include:

- convex hulls of great circles in \(\mathbb R^3\);
- convex hulls of great subspheres in \(\mathbb R^d\);
- convex hulls of central hyperplane sections of the Euclidean unit ball;
- Gaussian minima and Gaussian minimum optimization;
- intrinsic volumes of convex hulls of central sections;
- active-stratum and Monge--Ampère descriptions of convex hull volume;
- spherical zones and zone-union measure;
- sine polarity and intersections of circular cylinders;
- cosine covariance and Kunisky's conjecture.

These phrases are included to make the mathematical content discoverable under different natural formulations of the same problem.

## Repository contents

- `convex_hulls_great_subspheres_gaussian_minima_v0.1.pdf` — public PDF of the manuscript.
- `convex_hulls_great_subspheres_gaussian_minima_v0.1.tex` — LaTeX source.
- `README.md` — overview, status, and discovery-oriented index.
- `LICENSE` — license information.

- `ConvexGaussian.lean` — integrated Lean proof.
- `ConvexGaussianLean.lean` and `ConvexGaussianLean/` — formal definitions and protected statements.
- `verification/` — correspondence table, verification report and axiom audit.
- `scripts/` — audit scripts.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` — pinned build environment.
- `.github/workflows/lean_action_ci.yml` — continuous verification configuration.
- `SHA256SUMS.txt` — file integrity manifest.
- `LICENSE-MIT` — Lean software license.

## Versioning

This repository uses a **public release version** independent of internal drafting numbers.

The first public release is:

> **Version 0.1 — September 2026**

Later substantive corrections can be released as Version 0.2, 0.3, and so on. Earlier public versions should remain archived rather than being silently replaced.

## Archived version and DOI

The original manuscript (version 0.1) is archived on Zenodo.

> **Zenodo DOI:** https://doi.org/10.5281/zenodo.22783390

The GitHub repository is the updateable research record; Zenodo provides fixed, citable snapshots. The DOI above identifies the original manuscript archive, not the newly added Lean files.

## Citation

The manuscript may be cited as:

> *Convex Hulls of Great Subspheres and Gaussian Minima* (2026). Edited and released by cyclemath. Version 0.1, preliminary AI-assisted research manuscript. https://doi.org/10.5281/zenodo.22783390.


## License

Unless otherwise stated, the manuscript source, text, and figures in this repository are licensed under the **Creative Commons Attribution 4.0 International License (CC BY 4.0)**.

Reuse is permitted subject to the attribution requirements of that license. The Lean code and accompanying software are distributed under the [MIT License](LICENSE-MIT). See [LICENSE](LICENSE) for the manuscript license.
