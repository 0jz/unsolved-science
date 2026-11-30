#!/usr/bin/env python3
"""Measure context lost by flattening public EAD finding aids."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
from statistics import mean
import unicodedata
from urllib.parse import quote
from urllib.request import Request, urlopen
from xml.etree import ElementTree as ET

# Entries give provider split, project, commit, repository path and file checksum.
SOURCES = (('yale_beinecke_development',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'brbl-ead/1000.xml',
  '40d7c96e45b69223d5840fa37e20c5fce3a2d0dc4840e5c97f11f1c22626aedb'),
 ('yale_beinecke_development',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'brbl-ead/1002.xml',
  '27695192d2fb07844dce44ac9d64b7de17d5e9147d082983a403e1711e8ee845'),
 ('yale_beinecke_development',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'brbl-ead/1003.xml',
  'e81079569dbdf64d428a5838ffcd057fa1d17be9ecbf8eeb37488028c5c3059b'),
 ('yale_beinecke_development',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'brbl-ead/1009.xml',
  'feb46bc4a5a1df1b9a2c1b67e759e50c77c57fd6dd74d00d6c39d63bd36331e8'),
 ('yale_mssa_holdout',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'mssa-ead/10407.xml',
  'fc0c112b96e66f45dd96cf49a88a7159280ac8bbcb416878bf1ba7566b4dd92a'),
 ('yale_mssa_holdout',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'mssa-ead/10658.xml',
  'f2becdc2a94416b95c8f0929c15d82b98d260ff128b0ff71cc7c8e2b49d6c7e3'),
 ('yale_mssa_holdout',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'mssa-ead/10660.xml',
  'a1e81966eaa8739d93a31dd62d66c7b4f9541b7c41fdda29f1d9e437538b4726'),
 ('yale_mssa_holdout',
  'YaleArchivesSpace/Archives-at-Yale-EAD3',
  '6f6011169acca48acd37054b34cdeecf684d2200',
  'mssa-ead/10668.xml',
  'a0e9a8db540d0b96b87dd4c4fd7c00f14afe0110d6f534dafba2e4d24bf13eab'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA006.xml',
  '00a03f2c47c9713b533434916954e6c826f7fd33b8f27dc4676b709d3ad60317'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA016.xml',
  'cc2a70c3b3548d1d37ff87007a8889e6d569fb18eae85efa02c53b5ed72ba370'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA020.xml',
  'e4b0be9ba0c210bae3af041bb870ed45d5965776bc6cc63fe7f81448f3279d96'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA028.xml',
  '7afd4026d500869fcce2306f129df53edf8c69a1be07aeaca729ee8dcf01df3b'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA029.xml',
  'a4abe929c451b51f881f625669e98f76d6007f15f77523b50df8ce61e002ca77'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA036.xml',
  '0c974188f7d4416f39dd66f4cda95f9550a73b97a9024e2472c6954f3003ed1d'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA037.xml',
  '3e4ae583233e99d75f5b6669177ca2f656f7d113a38e2056e4813b63b49bb1e3'),
 ('rockefeller_holdout',
  'RockefellerArchiveCenter/data',
  '2ca910667adec0f13dc47e8def825b0aa5ff8f59',
  'ead/FA038.xml',
  '3045cb2b0a865b014424491be6dad37cf19b07609f27249a5d8f92fe20c7dea6'))
COMPONENT = re.compile(r"c(?:0[1-9]|1[0-2])?")
POOLS = ("yale_beinecke_development", "yale_mssa_holdout", "rockefeller_holdout")
OUTPUT = Path(__file__).with_name("jakeybakeypants-baseline-results-hum-20023.json")


def name(element):
    return element.tag.rsplit("}", 1)[-1]


def child(parent, target):
    if parent is None:
        return None
    return next((element for element in parent if name(element) == target), None)


def content(element):
    return " ".join(" ".join(element.itertext()).split()) if element is not None else ""


def local_holders(did):
    if did is None:
        return ()
    return tuple(dict.fromkeys(
        text for element in did if name(element) == "repository" and (text := content(element))
    ))


def component_children(parent):
    for element in parent:
        if name(element) == "dsc":
            yield from component_children(element)
        elif COMPONENT.fullmatch(name(element)):
            yield element


def read_finding_aid(entry, input_dir):
    pool, project, commit, path, digest = entry
    url = f"https://raw.githubusercontent.com/{project}/{commit}/{quote(path, safe='/')}"
    if input_dir is None:
        request = Request(url, headers={"User-Agent": "UnsolvedScience-HUM-20023/1.0"})
        with urlopen(request, timeout=25) as response:
            raw = response.read()
    else:
        provider = "yale" if pool.startswith("yale") else "rockefeller"
        raw = (input_dir / (provider + "_" + path.replace("/", "_"))).read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"{path}: EAD SHA-256 differs from pinned input")
    root = ET.fromstring(raw)
    if name(root) != "ead":
        raise ValueError(f"{path}: source root is not EAD")
    id_element = child(child(root, "control"), "recordid")
    if id_element is None:
        id_element = child(child(root, "eadheader"), "eadid")
    record_id = content(id_element)
    archive = child(root, "archdesc")
    if archive is None:
        raise ValueError(f"{path}: EAD has no archdesc")
    collection_holders = local_holders(child(archive, "did"))
    components = []

    def visit(container, parent, inherited_holders):
        for ordinal, element in enumerate(component_children(container), start=1):
            # Number immediate component siblings in source order through transparent dsc wrappers.
            source_position = parent + (ordinal,)
            description = child(element, "did")
            local = local_holders(description)
            effective = local or inherited_holders
            components.append({
                "position": source_position,
                "title": content(child(description, "unittitle")),
                "level": element.get("level", ""),
                "local_holder": bool(local),
                "effective_holder": bool(effective),
            })
            visit(element, source_position, effective)

    visit(archive, (), collection_holders)
    if not components:
        raise ValueError(f"{path}: sampled finding aid has no component rows")
    positions = [row["position"] for row in components]
    if len(set(positions)) != len(positions):
        raise ValueError(f"{path}: nonunique ordinal paths in the source")
    return {
        "pool": pool,
        "project": project,
        "commit": commit,
        "path": path,
        "url": url,
        "sha256": digest,
        "record_id_present": bool(record_id),
        "root_holder_present": bool(collection_holders),
        "components": components,
    }


def fraction(numerator, denominator):
    return round(numerator / denominator, 8) if denominator else None


def describe(documents):
    component_count = correct_flat_edges = source_holder_count = direct_holder_count = 0
    exact_parent_rates = []
    seen_titles = defaultdict(list)
    levels = Counter()
    depth_counts = Counter()
    for source in documents:
        components = source["components"]
        component_count += len(components)
        root_edges = sum(len(row["position"]) == 1 for row in components)
        correct_flat_edges += root_edges
        exact_parent_rates.append(root_edges / len(components))
        for row in components:
            source_holder_count += row["effective_holder"] and source["record_id_present"]
            direct_holder_count += row["local_holder"] and source["record_id_present"]
            levels[row["level"] or "(absent)"] += 1
            depth_counts[len(row["position"])] += 1
            title = unicodedata.normalize("NFC", row["title"]).casefold()
            if title:
                seen_titles[row["level"], title].append(source["path"])
    return {
        "finding_aids": len(documents),
        "finding_aids_with_record_id": sum(doc["record_id_present"] for doc in documents),
        "finding_aids_with_root_holder": sum(doc["root_holder_present"] for doc in documents),
        "source_components": component_count,
        "source_component_counts_by_level": dict(levels),
        "source_component_counts_by_depth": dict(depth_counts),
        "flat_index_emitted_rows": component_count,
        "root_only_correct_parent_edges": correct_flat_edges,
        "root_only_exact_parent_micro_f1": fraction(correct_flat_edges, component_count),
        "root_only_exact_parent_macro_f1_by_finding_aid": round(mean(exact_parent_rates), 8),
        "root_only_wrong_parent_edges": component_count - correct_flat_edges,
        "source_components_with_effective_holder_and_record_id": source_holder_count,
        "row_local_index_components_with_holder_and_record_id": direct_holder_count,
        "row_local_retention_of_source_holder_identity_fraction": fraction(
            direct_holder_count, source_holder_count
        ),
        "title_and_level_collision_groups": sum(len(paths) > 1 for paths in seen_titles.values()),
        "title_and_level_groups_spanning_multiple_finding_aids": sum(
            len(set(paths)) > 1 for paths in seen_titles.values()
        ),
        "source_components_dropped_by_title_and_level_dedup": sum(
            len(paths) - 1 for paths in seen_titles.values()
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, help="Replay the pinned source XML files")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    sources = [read_finding_aid(entry, args.input_dir) for entry in SOURCES]
    data = [
        {key: value for key, value in document.items() if key != "components"}
        for document in sources
    ]
    report = {
        "problem_id": "HUM-20023",
        "sources": data,
        "key_numbers": {
            "pooled_diagnostic": describe(sources),
            "panels": {
                pool: describe([document for document in sources if document["pool"] == pool])
                for pool in POOLS
            },
        },
    }
    text = json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n"
    args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
