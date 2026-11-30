# Caregiver-entered data can change the denominator of a PGHD benchmark

Construct two study records with the same health focus, patient population, reading type, proposer, intended clinician user, app workflow, and duration. In X, the patient enters their own readings. In Y, a caregiver enters the patient's readings through the same app workflow. In this two-study fixture, a rule requiring patient entry yields {X} and a denominator of 1. A rule allowing patient or caregiver entry yields {X, Y} and a denominator of 2. These are fixture counts, and the excerpt does not resolve how the full review classifies either study.

## Proposed acceptance rule

Record who enters the data, either under dimension (6) or in a separate field. Declare how caregiver entry affects study eligibility before scoring. Run the candidate and baseline on the same eligible study IDs and report those IDs and the study count.

[Publication](https://doi.org/10.1561/1100000080)

Run `python3 check.py` to reproduce the worked example.
