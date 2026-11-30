"""Apply two data-entry definitions to the same two synthetic studies."""
records = {"X": {"subject": "patient", "entry": "patient"},
           "Y": {"subject": "patient", "entry": "caregiver"}}

def eligible(allowed):
    return {key for key, record in records.items()
            if record["subject"] == "patient" and record["entry"] in allowed}

assert eligible({"patient"}) == {"X"}
assert eligible({"patient", "caregiver"}) == {"X", "Y"}
print("Eligible counts", len(eligible({"patient"})), len(eligible({"patient", "caregiver"})))
