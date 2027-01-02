# Local validation candidate

`run.json` identifies S by its manifest digest and repeats the per-file map.
`source_commit` is null. The two earlier commit identifiers apply only to the
archived version. This is a local record assembled from checks of identical Lean
inputs. The portable driver was written after the source runs. It has not been
used for a complete rebuild of this candidate.

The reference build used Lean 4.33.1 on Linux aarch64. The 82 compilation and
kernel replay pairs, separate triangle compilation and replay, and four audit
invocations are recorded in `commands.json`. Each command includes its exit code.
The single exit 1 belongs to the expected negative control. The diagnostic may
display a recovery term. It is excluded from the proof graph. The separate
`audit/AdditionalTypes.log` comes from one later readback of 162 names against
the existing 82 objects. It is outside those 253 commands.

Machine-specific prefixes have been replaced by TOOL, PACKAGES, OBJECTS,
CHECKS and AUDIT. These are logical roots. The historical AUDIT scripts and
CHECKS scripts are supplied in S/checks. The final four commands ran in a
separate triangle directory. Timings are measurements of the original runs.
`origin.json` contains provenance digests only. `objects.tsv` records historical
object hashes without shipping binary objects. The external hashes refer to
the toolchain and packages, outside the two sealed trees. Use the strict option
documented in S to check them against supplied dependencies.

`logs/` contains every project dependency, compile and replay transcript.
`audit/G21HAudit.log` records actual module resolution, constant axioms and
project dependency edges for the first 82 modules. Duplicate equation names
are listed in `audit/repeated.tsv`. There are 2,085 distinct constant names.
`audit/triangle.log` covers the four additional declarations separately.
The prior 71-module comparison in `dependency-delta.json` distinguishes
direct imports from the transitive audit environment. Its two reference
manifest digests identify historical inputs. See S/README.md for commands.
