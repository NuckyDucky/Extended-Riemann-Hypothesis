# Historical OpenAI math modules on Lean 4.37

The [source inventory](../../../vendor/openai-math/README.md) identifies the original [OpenAI math revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) and its [license](../../../vendor/openai-math/lean/LICENSE). The historical finite-grid build selected 798 of the 1,009 upstream inputs. Declarations from 761 were reachable from the historical root.

The starting point for this port is the **prepared 4.35 source**, after selection and the original port edits. This is why the SHA-256 values in the middle column of [the index](sha256.tsv) can differ from raw upstream hashes. The last column records the 4.37 source. All hashes use UTF-8 with LF line endings. The [patch](lean437.patch) changes 53 files. The other 745 keep their prepared text.

Use the [pinned checkout](https://github.com/NuckyDucky/Extended-Riemann-Hypothesis/tree/6584c1cadce594c7926352edd0c0600e93ffeaf4/standalone#read-the-sources) to prepare a source-only directory once. Run the following from that checkout with `GRID` set to a fresh absolute path.

```sh
python -B -X utf8 standalone/sources.py --prepare "$GRID"
```

From the 4.37 repository root, verify the [64 root modules](roots.txt) and all dependencies with

```sh
python -I -B stable-ports/vendor/check.py openai-math --stage "$GRID/src" --plan
```

For fresh elaboration, joint imports and kernel replay, follow the [build instructions](../README.md). This group is part of the historical comparison. It supplies no input to the independent prime-cylinder estimates.
