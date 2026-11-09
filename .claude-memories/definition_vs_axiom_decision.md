---
name: definition-vs-axiom-decision
description: "Owner decision 2026-11-07 — lu-kb must separate definitional extensions from axioms more strictly (syntax + kernel); today axiom==assume, signature/const refinements add trusted facts, no theorem item"
metadata:
  type: project
---

Owner decision (2026-11-07): make the separation between **definitional extension** and **axiom** stricter, at both syntax and semantic level.

State found (2026-11-07): kernel `adsmt-ir` has `define` (Modality::Def, body checked, delta-unfolds, conservative) vs `postulate` (Modality::Open, opaque) and logs `AdmissionStep::{Define,Postulate}`. `adsmt-ir-lukb` maps `fn f = body`/`rec fn` to define/fix, body-less `fn`/`const`/`sort` to postulate, and `axiom` AND `assume` both to a hypothesis (no difference); refinements on consts/signatures add TRUSTED facts (a hidden axiom path); no `theorem` item.

**How to apply:** part of the lu-kb design workflow ([[theorem-package-decision]], [[nested-instance-decision]]): distinct items for definition/axiom/assume/theorem/goal; kernel classification of every admitted fact carried into certs so recheck and faith accounting see it; conservativity check for definitions (contracts/refinements become explicit axioms or obligations); an imported package may contain definitions and theorems only.
