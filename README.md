# Paper Hypercube Sieve

Nathan Myles Nichols

Replace the example with a precise statement of the result, its hypotheses
and the limits of the verification. Add a link to each public version in
[the changelog](CHANGELOG.md). Update `CITATION.cff` with the final contributor
list and a publication citation.

## Write and verify the paper

Edit [the manuscript](paper/main.tex) and [references](paper/references.tex)
directly. Keep [publication.toml](publication.toml) in sync with the source
files and claim list. If you change the title, also update the manuscript,
this README and `CITATION.cff`.

Use `make paper` to compile the declared sources. For a quick TeX-only build,
run `(cd paper && latexmk -pdf -outdir=../build main.tex)`.

For each `[[claim]]`, describe the result and the precise scope of the proof.
Use `prose` for a written argument or `computational` for an experiment.
Document computations in [the reproduction notes](verification/README.md).
If all results fall into these categories, remove the sample declaration
and leave [lean/Paper.lean](lean/Paper.lean) empty. Verification skips Lean.

For `checked` or `conditional` results, list the qualified Lean names in
`declarations`. Add `assumptions` for any conditional result. Install elan,
keep the toolchain and Lake manifest pinned, and run `(cd lean && lake build)`
to check Lean independently. The included example uses only Std. Inspect
the types and axioms reported by `make verify` against the manuscript.

For a generated manuscript, add the generator and its consistency check to
the Makefile. For example, a paper using `lean-to-latex-html` can generate
`paper/main.tex` from an annotated Lean source. Review and commit generated
sources before running a release. The packaging commands use the files
listed in `publication.toml`.

## Prepare a release

Install [math-publish](https://github.com/nate-math/math-publish/tree/50e8233d83cbbc036c02cfafa91309887499b0d9)
and pdfLaTeX. Run `make` to build the paper and check the declared claims.
Review the source list when adding sections, figures or bibliography inputs.

| Command | Local output |
| --- | --- |
| `make verify` | `build/coverage.json` |
| `make arxiv` | `build/arxiv.zip` |
| `make hexagon` | `build/hexagon.zip` |
| `make release` | Both archives and `build/release.json` at a clean commit |
| `make plan` | Local Hexagon metadata and fingerprint after reviewing declarations |

## Submit or revise

Review [the deposit terms](https://hexagonmath.org/about). Describe the
contributions in [provenance](provenance/README.md) and complete the text
origin, human understanding, rights, citations and license fields for
this version. Use the paper or per-version comments for a GitHub link to
a specific public proof commit. A link to a private checkout will not
help a reader. Record the commit containing the proof before linking it
from the final manuscript.

After local review, follow the [authenticated steps](https://github.com/nate-math/math-publish#hexagon)
from a trusted checkout. Use `math-publish hexagon preview` for a new work
and `math-publish hexagon revise` for a later version. Inspect the remote
preview and declarations with `math-publish hexagon review`. Only the
separate `submit` command sends a draft for moderation. Keep submission
credentials and private receipts out of Git. Tag the submitted commit
once the public version is known and record the correspondence in
`CHANGELOG.md`.
