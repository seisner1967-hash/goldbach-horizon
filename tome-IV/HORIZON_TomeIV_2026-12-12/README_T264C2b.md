# HORIZON T264-C2b — candidate

Base: Horizon_T264C2a_compile.zip. New modules: HorizonSmoothWindow, HorizonCharacterEnvelope, HorizonCenteredCharacters. 27 candidate theorem declarations, no compilation in author environment. See NOTE_T264C2b.md for the distinction between candidate Lean statements and paper estimates. All previous sources and pinned upstream are retained, except lakefile.toml roots extension.

Run in the existing pinned Lean/Mathlib environment:

```sh
lake build
lake env lean T264C2bCheck.lean
python3 -I test_T264C2b.py
```

Audit the three new modules with leanchecker using the procedure of the previous cycle. Recheck source bytes and printed axioms. Do not treat the numerical tests as a kernel proof. The new proposed parameters are K0>A+5 and B>A+3K0+6. The uniform derivative budget, finite window specialization and arithmetic aggregation remain open in Lean.
