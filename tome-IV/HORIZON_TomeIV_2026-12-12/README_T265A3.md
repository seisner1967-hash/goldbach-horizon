# T265-A3 candidate

Base: Horizon_T265A2_compile. New modules: HorizonMainConversion, HorizonMainThreshold. The only altered base file is lakefile.toml, to add the new roots and T265A3Check.

Run from the project root:

```
lake build
lake env lean T265A3Check.lean
python3 -I test_T265A3.py
```

Replay leanchecker on both new modules using the established procedure. The check file lists all 15 theorem declarations. Candidate only: no Lean/lake executable in the delivery environment. See NOTE_T265A3.md and TEST_T265A3.txt.
