# Comparing the Lean statements and proofs

[Challenge.lean](Challenge.lean) imports the modules that specify the statements. They import only Mathlib and each other. [comparator.json](comparator.json) lists the 30 declarations to compare with the proofs and the three permitted Lean axioms. The exterior area theorem and the normalized Loewner evolution are themselves compared statements. Some compared statements take one of them as an explicit argument; the forms without the arguments are compared too.

Use Linux with Git, elan and bubblewrap (`bwrap`) installed and working. From the root of a clean Git checkout, prepare a temporary copy. The tag pins the Lean toolchain and Mathlib dependencies.

```bash
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -x -C "$comparison_dir"
cp -R comparator/Challenge comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
```

Run the comparison:

```sh
lake --no-cache comparator --config=comparator.json
```

On acceptance, Lake prints `Lean default kernel accepts the solution` and `Your solution is okay!`. To include Lean's five additional proof checkers, append `--paranoid` to the same command.

To compare with the independent checker nanoda 0.4.32 as well ([nanoda_lib](https://github.com/ammkrn/nanoda_lib), built with `cargo build --release`), add this entry to `$comparison_dir/comparator.json` and run the same command without `--paranoid`:

```json
"external_kernels": { "nanoda": ["/absolute/path/to/nanoda_bin"] }
```

Lake then prints `nanoda kernel accepts the solution` too.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
