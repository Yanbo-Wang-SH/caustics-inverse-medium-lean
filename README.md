# caustics-inverse-medium-lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25629636.svg)](https://doi.org/10.5281/zenodo.25629636)

Lean 4 + Mathlib formalization accompanying the paper

> **Stability of the inverse medium problem at a single high frequency in the presence of caustics**
> Yanbo Wang, Dan Liao

The two theorems of the paper, Theorem 2.2 and Theorem 5.1 (far-field data), are proved here
**under the assumption of four published results**, which enter as explicit hypotheses (see
below). Apart from these hypotheses there is no `sorry` and no axiom other than the standard ones
of Lean and Mathlib (`propext`, `Classical.choice`, `Quot.sound`). Six auxiliary statements of the
paper and its numerical example are not formalized, because the formal proof takes a different
route in the high-frequency part.

The numbering below is that of the paper.

## Main results

```lean
theorem PaperVerify.IM3.cmain_of10 (hUV : UVSob 𝒩) (hSU : SU04D 𝒩) (hR : SUVRig 𝒩)
    (hU : UVInj 𝒩) : ThmCmain 𝒩      -- Theorem 2.2
theorem PaperVerify.IM3.far_of10 (hUV : UVSob 𝒩) (hSU : SU04D 𝒩) (hR : SUVRig 𝒩)
    (hU : UVInj 𝒩) : ThmFar 𝒩        -- Theorem 5.1
```

The statements `ThmCmain` and `ThmFar`, the class of media (`CausticClass`), the scattering Green
function and the data are defined in `PaperVerify/IM3Defs.lean`.

## The four hypotheses

| Hypothesis | File | Published result |
|---|---|---|
| `SUVRig` | `IM3Thr2.lean` | Lens rigidity: [SUV], Theorem 1.4 and Corollary 6.1 |
| `UVSob` | `IM3StripUV2.lean` | Local stability estimate for the geodesic X-ray transform: [UV], main theorem and the remarks after it on uniformity |
| `UVInj` | `IM3CmainA.lean` | Global injectivity of the geodesic X-ray transform: [UV], consequence of the main theorem |
| `SU04D` | `IM3StripSU4.lean` | Stability estimate for simple metrics: [SU04], Theorem 3 and the remark after it |

They are stated for the media of the paper, that is for the metrics `n² dx²` with `n` in the class,
and differ from the published formulations as follows.

* **`SUVRig`** says that two media of the class with the same scattering relation are equal.
* **`UVSob`** is the weighted Sobolev estimate of [UV], for smooth functions. The norm of the data
  is written on the unit sphere bundle (all derivatives of the ray integral as a function of a
  point and a direction, in `L²`) instead of the manifold of geodesics. **The comparison of the two
  norms is not formalized.** Uniformity in the metric is stated for a `C^N` neighbourhood.
* **`UVInj`** is injectivity on continuous functions supported in the closed ball `|x| ≤ r₀`.
* **`SU04D`** uses the kernel representation of the normal operator from Section 7 of [SU04]. The
  distance is the infimum of the lengths of `C¹` curves inside the closed ball, and `L²` and `H¹`
  are taken with Lebesgue measure, which only affects the constant.

## What is formalized

| Paper | Lean theorem(s) | File(s) | Hypotheses used |
|---|---|---|---|
| **Theorem 2.2** (thm:cmain) | `cmain_of10` | `IM3Main10.lean` | all four |
| **Theorem 5.1** (thm:far) | `far_of10`; `thmFar : ThmCmain 𝒩 → ThmFar 𝒩` | `IM3Main10.lean`, `IM3FarLem.lean` | all four (`thmFar`: none) |
| Lemma 3.1 (lem:res) | `lem_res`, `isRes_of_outgoing` | `IM3Res.lean` | none |
| Lemma 4.1 (lem:nt) | `lem_nt_i`, `lem_nt_ii` | `IM3Nt.lean` | none |
| Prop. 4.4 (prop:threshold) | `threshold2` | `IM3Near.lean` | `SUVRig` |
| Prop. 4.8 (prop:strip) | `strip_of10` | `IM3Main10.lean` | `UVSob`, `SU04D` |
| Cor. 4.9 (cor:stripunif) | `stripUnif_of` (from Prop. 4.8) | `IM3Thr2.lean` | `UVSob`, `SU04D` |
| Prop. 4.10 (prop:lin) | `lin_of` (from Cor. 4.9) | `IM3Lin.lean` | `UVSob`, `SU04D` |
| Lemma 5.3 (lem:far) | `lem_far`, `lemFar_class` | `IM3FarLem.lean` | none |
| Existence, uniqueness and reciprocity of the scattering Green function; existence of the far-field pattern | `exists_scatGreen`, `scatGreen_unique`, `scatGreen_symm`, `exists_farPattern` | `IM3Green.lean`, `IM3FarLem.lean` | none |

All names are in the namespace `PaperVerify.IM3`. Propositions 4.4, 4.8, 4.10 and Corollary 4.9 are
proved in the form needed for the two theorems (see "Differences from the paper").

### Not formalized

* Proposition 4.2 (prop:beam), Lemmas 4.3 (lem:packet), 4.5 (lem:phase), 4.6 (lem:coef),
  4.7 (lem:elip) and 4.11 (lem:exact). The formal proof does not use these statements, so it does
  not check them.
* Remarks 4.12, 5.4 and 5.5.
* The numerical example of Section 6.

## Differences from the paper

* **Route of the high-frequency part.** The paper uses Gaussian beams of high order and an exact
  formula for the pairing with wave packets. The formal proof uses only Gaussian beams of lowest
  order, together with a linearization of the data in the difference of the media. The ray
  estimates obtained in this way are in `IM3X1.lean`, `IM3X2.lean` and `IM3XrayN.lean`. The layer
  stripping argument follows the paper.
* **Norms.** `‖f‖_{C^j} ≤ M` is written as a bound for each derivative of order `≤ j`; this differs
  from the norm of the paper by a factor depending only on `j`, and `M` is always quantified.
* **Data.** The statements hold for every `δ ≥ 0` that bounds the difference of the two data
  operators as a bilinear form on `L²`. Since the conclusions are monotone in `δ`, this is
  equivalent to taking `δ` equal to the operator norm.
* **Green function.** `G = Φ_k(· − y) + G^s` for sources `|y| > r₀`, where `G^s` is a `C²` solution
  with a strong form of the radiation condition. Existence and uniqueness are proved.
* **Lemma 3.1** is proved for `n ∈ C¹`, with the weak gradient of the solution, and
  **Lemma 5.3** for `n ∈ C¹`; these assumptions are weaker than those of the paper.
* **Prop. 4.8, Cor. 4.9 and Prop. 4.10.** The norm of the ray data is a `C^N` norm on `S² × S²`
  (starting point and direction) instead of a Sobolev norm, `h` is smooth and the media are in the
  class. These versions are weaker than those of the paper and suffice for Theorem 2.2.

## Main theorems checked in `Axioms.lean`

`Axioms.lean` prints the axioms of 105 theorems: those listed above and the main
intermediate steps. The hypotheses of a theorem are not axioms; they are visible in its statement.

## Building and checking

Requirements: an internet connection (to fetch Mathlib and its precompiled cache, about 5 GB).

```bash
bash setup_and_build.sh        # installs elan if needed, fetches Mathlib, runs `lake build`
lake env lean Axioms.lean      # prints the axioms used by the main theorems
```

* Lean toolchain: `leanprover/lean4:v4.37.0-rc2` (file `lean-toolchain`).
* Mathlib: commit `8b238bd1bd610faa53265b8205effbfe1c7662e2` (pinned in `lake-manifest.json`).
* A successful build has no errors and no `declaration uses 'sorry'` warning.
* `Axioms.lean` should report `[propext, Classical.choice, Quot.sound]` for every theorem,
  i.e. only the standard axioms of Lean and Mathlib. No `sorryAx`, no custom axioms.

## Layout

* `PaperVerify.lean` — root file, imports `PaperVerify/IM3Main10.lean`.
* `PaperVerify/` — all Lean sources needed (the import closure; 163 files, 37064 lines).
  `IM3*.lean` are the files of this paper; the others are general parts of a larger library
  (ordinary differential equations, rays, the Helmholtz equation, integral operators, spherical
  harmonics and spherical Bessel functions).
* `Axioms.lean` — `#print axioms` for the main theorems.

`IM3Main.lean`, `IM3Main3.lean`, …, `IM3Main10.lean` are successive assemblies of the two theorems
with fewer or weaker hypotheses; the final one is `IM3Main10.lean`.

## References

* [SUV] P. Stefanov, G. Uhlmann, A. Vasy, *Boundary rigidity with partial data*, J. Amer. Math.
  Soc. 29 (2016), 299–332.
* [UV] G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent.
  Math. 205 (2016), 83–120.
* [SU04] P. Stefanov, G. Uhlmann, *Stability estimates for the X-ray transform of tensor fields and
  boundary rigidity*, Duke Math. J. 123 (2004), 445–467.

## Citation

If you use this code, please cite the paper (see `CITATION.cff`, or the "Cite this repository"
button on GitHub). The code is archived on Zenodo: DOI [10.5281/zenodo.25629636](https://doi.org/10.5281/zenodo.25629636) (all versions; v1.0.0: [10.5281/zenodo.25629637](https://doi.org/10.5281/zenodo.25629637)).

## License

Apache License 2.0 (the same as Mathlib). See `LICENSE`.
