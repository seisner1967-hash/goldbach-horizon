# T265-B2 + D2 candidate
Base: Horizon_T265D1_compile.zip (551 audited declarations).
New: HorizonPublishedBSG, HorizonPublishedSanders, HorizonPracharRestricted.
16 candidate theorems; external interfaces are definitions of Prop.
Lean/lake absent in authoring environment; compile and audit:
```
lake build
lake env lean T265B2Check.lean
python3 -I test_T265B2.py
```
Inspect the elaborated final theorem and run leanchecker on all three modules.
See NOTE_T265B2.md and TEST_T265B2.txt.
