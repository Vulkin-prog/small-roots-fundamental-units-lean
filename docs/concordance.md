# Source concordance

Brice Pouly, [Small roots of split quadratic congruences and fundamental units in a quartic family](https://doi.org/10.5281/zenodo.24443299). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 21 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `small-roots-and-fundamental-units.pdf`


### `small-roots-and-fundamental-units/small-roots-and-fundamental-units.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 3 | 209–217 | `Exceptional nonfundamental units` |

### `small-roots-and-fundamental-units/part_roots.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 2.1 | 5 | 17–30 | `roots:main` |
| Corollary 2.2 | 5 | 32–39 | `roots:gaussian` |
| Corollary 2.3 | 5 | 41–63 | `roots:shifted` |
| Lemma 2.4 | 6 | 92–110 | `roots:sieve` |
| Lemma 2.5 | 7 | 150–164 | `roots:weightedcount` |
| Lemma 2.6 | 8 | 225–231 | `roots:typical` |
| Lemma 2.7 | 9 | 303–313 | `roots:secondmoment` |

### `small-roots-and-fundamental-units/part_pell.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma 3.1 | 12 | 16–23 | `pell:elementary` |
| Lemma 3.2 | 13 | 63–85 | `pell:trace-reduction` |
| Proposition 3.3 | 13 | 102–104 | `pell:even-count` |
| Lemma 4.1 | 14 | 160–179 | `pell:polynomial-data` |
| Lemma 4.2 | 15 | 213–224 | `Alp\"oge's descent with the field degree retained` |
| Corollary 4.3 | 16 | 294–300 | `pell:adapted-count` |
| Proposition 4.4 | 16 | 314–316 | `pell:cubes` |
| Proposition 5.1 | 17 | 366–375 | `pell:sector-prop` |

### `small-roots-and-fundamental-units/part_regulators.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Proposition 6.1 | 18 | 29–35 | `A one-to-one parametrisation` |
| Theorem 6.2 | 19 | 75–88 | `Holomorphic comparison` |
| Corollary 6.3 | 19 | 119–123 | `Equivalent local continuations` |
| Theorem 6.4 | 20 | 148–162 | `A sufficient analytic condition` |
| Lemma 6.5 | 20 | 173–179 | `A bounded primitive from local analyticity` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
