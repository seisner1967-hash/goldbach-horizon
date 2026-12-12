# Horizon T263-C — candidat

New: `HorizonAllStarts.lean`, `T263CCheck.lean`, `NOTE_T263C.md`, `test_T263C.py`, `TEST_T263C.txt`.

Base: archive T263-B compiled as supplied, original sources and manifest unchanged. Only lakefile.toml adds two roots. No compiler in the delivery environment: do not treat the candidate as certified.

```sh
lake exe cache get
lake build
lake env lean T263CCheck.lean
python test_T263C.py
```

Audit order: periodicity → completeStride energy → saturation → all-start identity → periodic coverage → generic prefix decomposition and energy bound. Preserve the existing certificate logs as historical logs (not evidence of T263-C compilation).
