# Version history

## Unreleased

### Migration, 27 December 2026

- Imported the first-hit manuscript without mathematical edits. Standardized the author name.
- Brought in the earlier conditional range proof and separate sine estimates under Lean 4.36.0. The editable article and Lean sources are independent.
- Added the two original consistency checks and the numerical several-harmonic check. Distinguished their scope from the written and formal proofs.

### First review and comparison

- Centered the comparison at the periodic hit probability. The two signs now follow from one identity. A direct estimate with translated upper and lower interval weights removes the logarithm from the spacing cost. The free-cutoff estimate has leading term \(T^2 pF/X\).
- Checked the pointwise and centered identities and the finite two-sample inequality in Lean. Added a [mathematical review](verification/review.md) and the exact scope of the new proof.
- Made the cache step usable on CI runners without Make. Added the finite checks to the manuscript job.
