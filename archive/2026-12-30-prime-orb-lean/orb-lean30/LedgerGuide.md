# Statement index for the continuous edition

I use the numbers in [Statements.tsv](Statements.tsv), where paper_result equals 1. For your assigned numbers add a UTF-8 tab-delimited file named Ledger.tsv in your own folder. One row per number. Include all assigned numbers even if you have no checked proof.

The header is

number	scope	declarations	source	detail

* number is the printed number as a string, such as 21.1 or B.1.
* scope is one of Exact, Conditional, Partial, Unmatched. Exact requires every conclusion of the printed result under its stated hypotheses or weaker ones, with matching definitions and ranges. Theorems that are conditional in the paper can be Exact. Conditional means a checked derivation of all conclusions still needs extra hypotheses or identifications. Partial means a checked part, special case, model, or useful ingredient. Unmatched means no applicable formal result pinned in this review. A failed search gives no verdict about truth.
* declarations is a comma-separated list of fully qualified names. Prefer the main application or two. Use the printed names in accepted axiom logs. Use a dash if no declaration. For older evidence include the source and report location in your detailed notes.
* source is a comma-separated list of accepted .lean filenames within your own folder. Use the final merged files in place of earlier overlapping variants. Use a dash for an earlier public source only or no file.
* detail gives the conclusion checked and any additional inputs or missing parts in one sentence. Follow the printed quantifiers and name the underlying objects. No extra tabs or multiline values.

Keep the longer explanations in your existing notes. No duplicate builds for the index. The lead is responsible for reviewing statements against the edition, resolving conflicts and checking the final evidence.
