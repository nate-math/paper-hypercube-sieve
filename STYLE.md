# Writing a mathematics paper

## Exposition and LaTeX

State the problem and the hypotheses clearly. Define notation before using
it and keep the argument self-contained for the intended audience. Punctuate
displayed formulas as part of the sentence.

Start with `\documentclass[11pt]{amsart}`, `amssymb`, `mathtools`, `microtype`
and `\usepackage[hidelinks]{hyperref}`. Add packages only as needed. Follow
the venue's instructions when preparing a submission.

Leave fonts, margins, headings, numbering and spacing to the class. Avoid
custom colors, decorative elements, boxed theorems and margin annotations.
Use manual spacing only when the mathematics calls for it.

Use `\newtheorem` with the standard theorem styles, the `proof` environment
and AMS displays such as `equation` and `align`. Refer to results and equations
with `\label`, `\ref` and `\eqref`.

## References

Cite the work you actually consulted. Read the relevant statement, check
its hypotheses and give a precise locator such as `\cite[Theorem~3.2]{key}`.
If the numbering changed between versions, identify the version you used.

Use BibTeX with `paper/references.bib` and `\bibliographystyle{amsplain}`.
Keep a single entry for each work. Check names and their order, title,
venue, year, volume, pages or article number, and identifiers against
the source. Protect capitalization such as `{SE}(3)` and proper names
with braces. Give enough information to find the work in print.

Link the DOI through `https://doi.org/` when available. Add a link to a
public preprint when it helps the reader. For example, the following
field links the published article of Lehrer and Zhang and its preprint.
The standard `amsplain` style prints `note` but omits standalone `doi`,
`eprint` and `url` fields.

```bibtex
note = {\href{https://doi.org/10.4171/LEM/63-1/2-6}{doi:10.4171/LEM/63-1/2-6}.
        Preprint \href{https://arxiv.org/abs/1612.03998}{arXiv:1612.03998}}
```

For slides, data and web pages, link a descriptive title or identifier
to the original source. Give the author or responsible organization,
date or version, and an access date for changing material.

## Checking and preserving links

Open each link directly and follow redirects. Check the title, version
and cited passage in the actual document. A search engine can show a
cached copy after the original has disappeared. Even a successful HTTP
response can lead to an error page or an unrelated document.

If the original link fails, take these steps.

1. Record the citation key, original URL, date checked and observed failure
   in the research notes. Distinguish a temporary outage or access restriction
   from a page known to be gone.
2. If a copy is still accessible, preserve it with its source and retrieval
   date where permitted. Keep private copies outside the publication archive.
   For public material, use [Save Page Now](https://web.archive.org/save/)
   when appropriate and verify the saved copy.
3. Look up the original URL in the [Wayback Machine](https://web.archive.org/).
   Open a dated capture and verify that it contains the cited material.
   For a PDF, check the PDF itself. Link the working capture directly and
   label it with the capture date. Retain the original URL in the record.
4. If no capture works, look for a verified author, publisher or institutional
   copy. If none is available, keep the full bibliographic citation and
   flag the missing link for review. Never invent a snapshot URL or present
   a cached search result as a verified source.

Before release, build the paper from clean sources. Inspect the PDF for
line breaks, long displays, citations and cross-references. Click the
bibliography links in the PDF to check the destinations readers will use.
