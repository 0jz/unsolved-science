"""Split audit of the SPRSound paediatric respiratory sound database (BioCAS 2022-2025 challenges), from file
names only: <patientID>_<age>_<gender>_<location>_<recordingID>.wav. Standard library only, no audio downloaded.

  python3 -I chaloupemusic-sprsound-split-audit.py            # fetches the git tree of the pinned commit
  python3 -I chaloupemusic-sprsound-split-audit.py tree.json  # or reads a saved copy of that listing

Pinned: github.com/SJTU-YONGFU-RESEARCH-GRP/SPRSound, root tree bca1e51422a42a042441010081519610ef3845d0.
"""
import collections
import json
import sys
import urllib.request

TREE = ("https://api.github.com/repos/SJTU-YONGFU-RESEARCH-GRP/SPRSound/git/trees/"
        "bca1e51422a42a042441010081519610ef3845d0?recursive=1")
SPLITS = {
    "det_train": "Detection/train_detection_wav", "det_valid": "Detection/valid_detection_wav",
    "det_test2024": "Detection/test2024_detection_wav", "cmp_train": "Compression/train_compression_wav",
    "cmp_valid": "Compression/valid_compression_wav", "cmp_test2024": "Compression/test2024_compression_wav",
    "train2022": "BioCAS2022/train2022_wav", "test2022": "BioCAS2022/test2022_wav",
    "test2023": "BioCAS2023/test2023_wav", "test2025": "BioCAS2025/test2025_wav",
}


def load():
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8") as fh:
            return json.load(fh)
    req = urllib.request.Request(TREE, headers={"User-Agent": "split-audit/1.0"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def main():
    tree = load()
    assert not tree.get("truncated"), "listing truncated"
    files = collections.defaultdict(set)
    for x in tree["tree"]:
        if x["type"] == "blob" and x["path"].endswith(".wav"):
            d, name = x["path"].rsplit("/", 1)
            files[d].add(name)
    S = {k: files[v] for k, v in SPLITS.items()}

    def ids(names):
        return {n.split("_")[0] for n in names if not n.startswith("_")}

    out = {"splits": {}}
    for k, v in S.items():
        out["splits"][k] = {"recordings": len(v), "patients_with_id": len(ids(v)),
                            "recordings_without_patient_id": sum(n.startswith("_") for n in v)}
    earlier24 = S["train2022"] | S["test2022"] | S["test2023"] | S["det_train"] | S["det_valid"]
    earlier25 = earlier24 | S["det_test2024"]
    out["overlap"] = {
        "det_valid_patients_also_in_det_train": [len(ids(S["det_valid"]) & ids(S["det_train"])), len(ids(S["det_valid"]))],
        "cmp_valid_patients_also_in_cmp_train": [len(ids(S["cmp_valid"]) & ids(S["cmp_train"])), len(ids(S["cmp_valid"]))],
        "test2024_patients_in_earlier_releases": [len(ids(S["det_test2024"]) & ids(earlier24)), len(ids(S["det_test2024"]))],
        "test2025_patients_in_earlier_releases": [len(ids(S["test2025"]) & ids(earlier25)), len(ids(S["test2025"]))],
        "test2022_patients_in_train2022_by_design_intra": [len(ids(S["test2022"]) & ids(S["train2022"])), len(ids(S["test2022"]))],
        "shared_file_names_test2024_vs_det_train": len(S["det_test2024"] & S["det_train"]),
    }
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
