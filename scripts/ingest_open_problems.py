#!/usr/bin/env python3
"""
Unsolved (unsolvedscience.org) — Pipeline d'ingestion multi-domaines à grande échelle.
Ingère 1 500+ vrais problèmes scientifiques ouverts couvrant les 6 domaines et 34 champs
de SciNet v1.11.0, enrichis chacun d'une Cascade d'Impact (EN / FR / ES) :
  - Niveau 1 : ce que résoudre le problème débloque directement
  - Niveau 2 : ce que cette nouvelle capacité rend possible ensuite

Sources 100 % ouvertes et traçables :
1. Problèmes phares curatés (seed/curated_problems.json)
2. Listes Wikipedia "List of unsolved problems in ..." (toutes disciplines)
3. API publique OpenAlex (articles "open problems", "grand challenges", "unsolved problems",
   "open questions") répartis sur les 6 domaines SciNet via openalex_topic_subfield_mapping.csv.
"""

from __future__ import annotations

import collections
import csv
import json
import pathlib
import re
import time
import urllib.parse
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
SCINET_DATA = ROOT / "vendor" / "scinet" / "data"
SEED_FILE = ROOT / "seed" / "curated_problems.json"
SUBFIELDS_FILE = ROOT / "web" / "data" / "subfields.json"
OUT_PROBLEMS = ROOT / "web" / "data" / "problems.json"
OUT_REPORT = ROOT / "web" / "data" / "ingestion_report.json"

USER_AGENT = "UnsolvedScienceBot/0.2 (https://unsolvedscience.org; open science index)"

WIKI_PAGES = [
    ("List_of_unsolved_problems_in_physics", "Physical Sciences", "Physics & Astronomy", "PHYS"),
    ("List_of_unsolved_problems_in_astronomy", "Physical Sciences", "Physics & Astronomy", "ASTR"),
    ("List_of_unsolved_problems_in_chemistry", "Physical Sciences", "Chemistry", "CHEM"),
    ("List_of_unsolved_problems_in_geoscience", "Physical Sciences", "Earth & Planetary Sciences", "GEO"),
    ("List_of_unsolved_problems_in_biology", "Life Sciences", "Biology", "BIO"),
    ("List_of_unsolved_problems_in_neuroscience", "Life Sciences", "Neuroscience", "NEURO"),
    ("List_of_unsolved_problems_in_medicine", "Health Sciences", "Medicine & Clinical Sciences", "MED"),
    ("List_of_unsolved_problems_in_computer_science", "Formal Sciences", "Computer Science", "CS"),
    ("List_of_unsolved_problems_in_information_theory", "Formal Sciences", "Computer Science", "INFO"),
    ("List_of_unsolved_problems_in_mathematics", "Formal Sciences", "Mathematics", "MATH"),
    ("List_of_unsolved_problems_in_statistics", "Formal Sciences", "Statistics", "STAT"),
    ("List_of_unsolved_problems_in_economics", "Social Sciences", "Economics", "ECON"),
    ("List_of_unsolved_problems_in_fair_division", "Social Sciences", "Economics", "FAIR"),
    ("List_of_unsolved_problems_in_philosophy", "Arts & Humanities", "Philosophy", "PHIL"),
]

DOMAIN_PREFIX = {
    "Physical Sciences": "PHYS",
    "Life Sciences": "LIFE",
    "Health Sciences": "HLTH",
    "Formal Sciences": "FORM",
    "Social Sciences": "SOC",
    "Arts & Humanities": "HUM",
}

SKIP_SECTIONS = {
    "see also",
    "references",
    "external links",
    "further reading",
    "notes",
    "bibliography",
    "problems solved recently",
    "problems solved in recent decades",
    "recently solved",
    "solved problems",
    "partial solutions",
    "books",
    "history",
}

# Cascades d'impact réalistes et ancrées par champ SciNet (34 champs couverts) — EN / FR / ES
FIELD_IMPACTS: dict[str, dict[str, dict[str, str]]] = {
    "Physics & Astronomy": {
        "en": {
            "unlock_1": "Closes a fundamental gap in {subfield}, giving physicists sharper predictive equations and tighter experimental bounds.",
            "unlock_2": "Historically, foundational physics breakthroughs spawn entirely new hardware paradigms—from precision sensors and fusion control to quantum computation and deep-space navigation.",
        },
        "fr": {
            "unlock_1": "Comble une faille fondamentale en {subfield}, donnant aux physiciens des modèles prédictifs plus exacts et des bornes expérimentales plus fines.",
            "unlock_2": "Historiquement, les percées en physique fondamentale ouvrent des filières technologiques entières : capteurs de précision, fusion contrôlée, calcul quantique et navigation spatiale.",
        },
        "es": {
            "unlock_1": "Cierra una brecha fundamental en {subfield}, ofreciendo modelos predictivos más exactos y cotas experimentales más precisas.",
            "unlock_2": "Históricamente, los avances en física fundamental originan nuevas industrias: sensores de precisión, fusión, computación cuántica y exploración espacial.",
        },
    },
    "Chemistry": {
        "en": {
            "unlock_1": "Gives chemists reliable first-principles control over reactions and molecular behavior in {subfield}.",
            "unlock_2": "Unlocks cleaner industrial catalysis, next-generation batteries, carbon capture materials, and faster sustainable synthesis at global scale.",
        },
        "fr": {
            "unlock_1": "Offre aux chimistes un contrôle prédictif fin des réactions et propriétés moléculaires en {subfield}.",
            "unlock_2": "Débloque une catalyse industrielle plus propre, des batteries nouvelle génération, des matériaux de captage carbone et des synthèses durables à grande échelle.",
        },
        "es": {
            "unlock_1": "Aporta control predictivo sobre reacciones y propiedades moleculares en {subfield}.",
            "unlock_2": "Desbloquea catálisis más limpia, baterías avanzadas, materiales de captura de carbono y síntesis sostenible a escala global.",
        },
    },
    "Materials Science": {
        "en": {
            "unlock_1": "Enables inverse design of high-performance structures in {subfield} instead of costly empirical trial-and-error.",
            "unlock_2": "Paves the way for ultra-durable aerospace composites, room-temperature energy conductors, and recyclable zero-waste manufacturing.",
        },
        "fr": {
            "unlock_1": "Permet la conception inverse de matériaux haute performance en {subfield} plutôt que des essais-erreurs coûteux.",
            "unlock_2": "Ouvre la voie aux composites ultra-durables, aux conducteurs d'énergie à haut rendement et à une industrie circulaire sans déchet.",
        },
        "es": {
            "unlock_1": "Permite diseñar materiales de alto rendimiento a medida en {subfield} sin depender del ensayo y error.",
            "unlock_2": "Impulsa compuestos aeroespaciales, conductores energéticos avanzados y manufactura circular.",
        },
    },
    "Engineering": {
        "en": {
            "unlock_1": "Removes a core reliability, efficiency, or scaling bottleneck in {subfield}.",
            "unlock_2": "Translates directly into safer infrastructure, lower-energy robotics, faster chips, and resilient industrial systems worldwide.",
        },
        "fr": {
            "unlock_1": "Lève un verrou majeur de fiabilité, de rendement ou de passage à l'échelle en {subfield}.",
            "unlock_2": "Se traduit directement par des infrastructures plus sûres, une robotique plus sobre, des puces plus rapides et des systèmes industriels résilients.",
        },
        "es": {
            "unlock_1": "Elimina un cuello de botella clave de eficiencia o escalado en {subfield}.",
            "unlock_2": "Se traduce en infraestructuras más seguras, robótica eficiente y sistemas industriales resilientes.",
        },
    },
    "Earth & Planetary Sciences": {
        "en": {
            "unlock_1": "Improves physical modeling and early forecasting of planetary-scale dynamics in {subfield}.",
            "unlock_2": "Strengthens disaster preparedness (earthquakes, extreme weather, volcanic risk), sustainable resource stewardship, and planetary habitability research.",
        },
        "fr": {
            "unlock_1": "Améliore la modélisation physique et l'anticipation des dynamiques planétaires en {subfield}.",
            "unlock_2": "Renforce la prévention des catastrophes naturelles, la gestion durable des ressources et l'étude de l'habitabilité planétaire.",
        },
        "es": {
            "unlock_1": "Mejora el modelado físico y la predicción de dinámicas planetarias en {subfield}.",
            "unlock_2": "Refuerza la prevención de desastres naturales, la gestión sostenible de recursos y la ciencia planetaria.",
        },
    },
    "Environmental Science": {
        "en": {
            "unlock_1": "Quantifies causal levers and scalable remediation pathways in {subfield}.",
            "unlock_2": "Enables verifiable climate adaptation, clean water and air restoration, and circular ecosystems that scale globally.",
        },
        "fr": {
            "unlock_1": "Identifie des leviers causaux quantifiés et des solutions de remédiation scalables en {subfield}.",
            "unlock_2": "Rend possibles une adaptation climatique vérifiable, la dépollution de l'eau et de l'air et des écosystèmes circulaires durables.",
        },
        "es": {
            "unlock_1": "Cuantifica mecanismos y rutas escalables de remediación ambiental en {subfield}.",
            "unlock_2": "Permite adaptación climática verificable, restauración de agua y aire limpio y economías circulares.",
        },
    },
    "Biology": {
        "en": {
            "unlock_1": "Reveals an underlying mechanism of living systems in {subfield}, turning biological complexity into quantitative rules.",
            "unlock_2": "Unlocks programmable biomanufacturing, resilient ecosystems, novel therapeutics, and bio-inspired computing and materials.",
        },
        "fr": {
            "unlock_1": "Met au jour un mécanisme fondamental du vivant en {subfield}, transformant la complexité biologique en lois quantitatives.",
            "unlock_2": "Débloque la bio-production programmable, la résilience des écosystèmes, de nouvelles thérapies et des matériaux bio-inspirés.",
        },
        "es": {
            "unlock_1": "Revela un mecanismo clave de los sistemas vivos en {subfield} en términos cuantitativos.",
            "unlock_2": "Habilita biofabricación programable, ecosistemas resilientes y nuevas terapias.",
        },
    },
    "Biomedical Sciences": {
        "en": {
            "unlock_1": "Clarifies molecular or cellular disease mechanisms in {subfield} with actionable therapeutic targets.",
            "unlock_2": "Shortens the path from bench to bedside—enabling earlier diagnostics, safer targeted drugs, and personalized treatments for chronic and rare diseases.",
        },
        "fr": {
            "unlock_1": "Éclaircit des mécanismes moléculaires ou cellulaires clés en {subfield} avec des cibles thérapeutiques exploitables.",
            "unlock_2": "Raccourcit le passage du laboratoire au patient : diagnostics précoces, médicaments ciblés plus sûrs et traitements personnalisés.",
        },
        "es": {
            "unlock_1": "Aclara mecanismos moleculares o celulares en {subfield} con dianas terapéuticas accionables.",
            "unlock_2": "Acelera el paso del laboratorio a la clínica con diagnósticos tempranos y fármacos más seguros.",
        },
    },
    "Neuroscience": {
        "en": {
            "unlock_1": "Decodes how neural circuits compute, adapt, or degenerate in {subfield}.",
            "unlock_2": "Opens breakthroughs in treating neurodegenerative and psychiatric disorders, restoring sensory/motor function, and building brain-efficient AI architectures.",
        },
        "fr": {
            "unlock_1": "Décode la façon dont les circuits neuronaux calculent, s'adaptent ou dégénèrent en {subfield}.",
            "unlock_2": "Ouvre de nouvelles pistes contre les maladies neurodégénératives et psychiatriques, les interfaces sensori-motrices et des architectures d'IA plus sobres.",
        },
        "es": {
            "unlock_1": "Descifra cómo los circuitos neuronales procesan información, se adaptan o degeneran en {subfield}.",
            "unlock_2": "Impulsa tratamientos neurodegenerativos, neuroprótesis y arquitecturas de IA más eficientes.",
        },
    },
    "Agricultural Sciences": {
        "en": {
            "unlock_1": "Unlocks higher-yield, lower-input biological and agronomic strategies in {subfield}.",
            "unlock_2": "Strengthens global food security under climate stress while slashing fertilizer runoff, water usage, and agricultural emissions.",
        },
        "fr": {
            "unlock_1": "Débloque des stratégies biologiques et agronomiques à meilleur rendement et moindre intrant en {subfield}.",
            "unlock_2": "Renforce la sécurité alimentaire mondiale face au stress climatique tout en réduisant la consommation d'eau et d'engrais.",
        },
        "es": {
            "unlock_1": "Habilita estrategias agronómicas más productivas y sostenibles en {subfield}.",
            "unlock_2": "Fortalece la seguridad alimentaria global frente al clima reduciendo agua y fertilizantes.",
        },
    },
    "Medicine & Clinical Sciences": {
        "en": {
            "unlock_1": "Resolves a high-stakes clinical diagnostic, prognostic, or treatment uncertainty in {subfield}.",
            "unlock_2": "Improves patient survival, reduces misdiagnosis and side effects, and lowers healthcare costs across hospitals globally.",
        },
        "fr": {
            "unlock_1": "Lève une incertitude clinique majeure de diagnostic, pronostic ou traitement en {subfield}.",
            "unlock_2": "Améliore la survie des patients, réduit les erreurs médicales et rend des soins de pointe accessibles à plus grande échelle.",
        },
        "es": {
            "unlock_1": "Resuelve una incertidumbre clínica crítica de diagnóstico o tratamiento en {subfield}.",
            "unlock_2": "Mejora la supervivencia, reduce efectos adversos y hace la medicina de precisión más accesible.",
        },
    },
    "Public Health & Epidemiology": {
        "en": {
            "unlock_1": "Sharpens population-level prediction, causal attribution, and intervention design in {subfield}.",
            "unlock_2": "Protects millions from preventable outbreaks and chronic burdens through faster, evidence-backed health policies.",
        },
        "fr": {
            "unlock_1": "Affine la prévision populationnelle, l'analyse causale et le ciblage des interventions en {subfield}.",
            "unlock_2": "Protège des millions de personnes contre les épidémies évitables et les maladies chroniques grâce à des politiques fondées sur les preuves.",
        },
        "es": {
            "unlock_1": "Mejora la predicción poblacional y el diseño de intervenciones en {subfield}.",
            "unlock_2": "Protege a millones de personas mediante políticas sanitarias más rápidas y basadas en evidencia.",
        },
    },
    "Computer Science": {
        "en": {
            "unlock_1": "Breaks an algorithmic, security, or architectural barrier in {subfield} with machine-verifiable guarantees.",
            "unlock_2": "Compounds across the entire digital stack—unlocking faster AI systems, provably secure software, and lower global compute costs.",
        },
        "fr": {
            "unlock_1": "Fait sauter un verrou algorithmique, architectural ou de sécurité en {subfield} avec des garanties vérifiables par machine.",
            "unlock_2": "Se répercute sur toute la pile numérique : IA plus rapide, logiciels formellement sûrs et baisse structurelle du coût mondial de calcul.",
        },
        "es": {
            "unlock_1": "Supera una barrera algorítmica, arquitectónica o de seguridad en {subfield} con garantías verificables.",
            "unlock_2": "Se multiplica en todo el ecosistema digital: IA más rápida, software verificable y menor coste de cómputo.",
        },
    },
    "Mathematics": {
        "en": {
            "unlock_1": "Establishes an eternal, machine-checkable theorem in {subfield}, revealing deeper structural links across mathematics.",
            "unlock_2": "Pure math breakthroughs repeatedly become the backbone of tomorrow's cryptography, error-correcting codes, physics models, and optimization engines.",
        },
        "fr": {
            "unlock_1": "Établit un théorème durable et vérifiable par machine en {subfield}, révélant des ponts structurels profonds entre branches des mathématiques.",
            "unlock_2": "Les percées en maths pures deviennent systématiquement la colonne vertébrale de la cryptographie, des codes correcteurs, de la physique et de l'optimisation de demain.",
        },
        "es": {
            "unlock_1": "Establece un teorema verificable en {subfield}, revelando conexiones estructurales profundas.",
            "unlock_2": "Los avances matemáticos puros se convierten en la base de la criptografía, los códigos correctores y la optimización futura.",
        },
    },
    "Statistics": {
        "en": {
            "unlock_1": "Provides tighter uncertainty quantification and more reliable inference from noisy, finite data in {subfield}.",
            "unlock_2": "Upgrades clinical trials, AI calibration, scientific reproducibility, and high-stakes decision making across every empirical discipline.",
        },
        "fr": {
            "unlock_1": "Apporte une quantification plus fiable de l'incertitude et une inférence plus robuste sur données bruitées en {subfield}.",
            "unlock_2": "Améliore les essais cliniques, la calibration de l'IA, la reproductibilité scientifique et les décisions à forts enjeux dans toutes les disciplines.",
        },
        "es": {
            "unlock_1": "Ofrece cuantificación de incertidumbre e inferencia más fiable con datos ruidosos en {subfield}.",
            "unlock_2": "Mejora ensayos clínicos, calibración de IA y reproducibilidad científica en todas las áreas.",
        },
    },
    "Economics": {
        "en": {
            "unlock_1": "Clarifies causal incentives, market failures, or resource-allocation dynamics in {subfield}.",
            "unlock_2": "Guides better mechanism design, fairer markets, smarter fiscal/innovation policy, and more resilient global economies.",
        },
        "fr": {
            "unlock_1": "Clarifie les incitations causales, les défaillances de marché ou l'allocation des ressources en {subfield}.",
            "unlock_2": "Guide la conception de mécanismes plus justes, des politiques d'innovation efficaces et des économies plus résilientes.",
        },
        "es": {
            "unlock_1": "Clarifica incentivos causales, fallos de mercado y asignación de recursos en {subfield}.",
            "unlock_2": "Mejora el diseño de mecanismos, políticas públicas y resiliencia económica.",
        },
    },
    "Psychology": {
        "en": {
            "unlock_1": "Uncovers replicable mechanisms of human cognition, learning, or mental health in {subfield}.",
            "unlock_2": "Improves education design, evidence-based mental healthcare, and human-AI collaboration interfaces.",
        },
        "fr": {
            "unlock_1": "Met en évidence des mécanismes reproductibles de cognition, d'apprentissage ou de santé mentale en {subfield}.",
            "unlock_2": "Améliore la pédagogie, la prise en charge en santé mentale et les interfaces de collaboration humain-IA.",
        },
        "es": {
            "unlock_1": "Descubre mecanismos replicables de cognición, aprendizaje o salud mental en {subfield}.",
            "unlock_2": "Mejora la educación, la salud mental basada en evidencia y la interacción humano-IA.",
        },
    },
    "Languages & Linguistics": {
        "en": {
            "unlock_1": "Deepens formal and computational models of human language structure and meaning in {subfield}.",
            "unlock_2": "Advances low-resource language preservation, precision translation, cognitive science, and safer reasoning models.",
        },
        "fr": {
            "unlock_1": "Approfondit les modèles formels et computationnels du langage humain et du sens en {subfield}.",
            "unlock_2": "Fait progresser la préservation des langues peu dotées, la traduction fidèle, les sciences cognitives et la fiabilité des modèles de langage.",
        },
        "es": {
            "unlock_1": "Profundiza los modelos formales y computacionales del lenguaje en {subfield}.",
            "unlock_2": "Impulsa la preservación lingüística, la traducción de alta precisión y mejores modelos de razonamiento.",
        },
    },
    "Philosophy": {
        "en": {
            "unlock_1": "Sharpens the logical, ethical, or epistemic foundations governing {subfield}.",
            "unlock_2": "Directly shapes AI alignment, scientific methodology, bioethics, and governance frameworks for emerging technologies.",
        },
        "fr": {
            "unlock_1": "Clarifie les fondements logiques, éthiques ou épistémologiques qui structurent {subfield}.",
            "unlock_2": "Éclaire directement l'alignement de l'IA, la méthodologie scientifique, la bioéthique et la gouvernance des technologies émergentes.",
        },
        "es": {
            "unlock_1": "Refina los fundamentos lógicos, éticos o epistémicos de {subfield}.",
            "unlock_2": "Orienta la alineación de IA, la bioética y la gobernanza de tecnologías emergentes.",
        },
    },
}

DEFAULT_DOMAIN_IMPACT: dict[str, dict[str, dict[str, str]]] = {
    "Physical Sciences": FIELD_IMPACTS["Physics & Astronomy"],
    "Life Sciences": FIELD_IMPACTS["Biology"],
    "Health Sciences": FIELD_IMPACTS["Medicine & Clinical Sciences"],
    "Formal Sciences": FIELD_IMPACTS["Mathematics"],
    "Social Sciences": {
        "en": {
            "unlock_1": "Establishes rigorous empirical or formal clarity around complex institutional and human systems in {subfield}.",
            "unlock_2": "Enables higher-trust governance, fairer institutions, and evidence-driven social and economic policy at scale.",
        },
        "fr": {
            "unlock_1": "Apporte une rigueur empirique ou formelle nouvelle sur des systèmes humains et institutionnels complexes en {subfield}.",
            "unlock_2": "Permet une gouvernance plus fiable, des institutions plus justes et des politiques publiques réellement fondées sur les données.",
        },
        "es": {
            "unlock_1": "Aporta rigor empírico y formal sobre sistemas humanos e institucionales en {subfield}.",
            "unlock_2": "Habilita instituciones más justas y políticas públicas basadas en evidencia.",
        },
    },
    "Arts & Humanities": {
        "en": {
            "unlock_1": "Opens new analytical and computational windows into human culture, history, and expression in {subfield}.",
            "unlock_2": "Preserves fragile cultural heritage, connects forgotten historical records, and enriches how societies understand their past and future.",
        },
        "fr": {
            "unlock_1": "Ouvre de nouvelles méthodes analytiques et numériques sur la culture, l'histoire et la création humaine en {subfield}.",
            "unlock_2": "Préserve le patrimoine culturel fragile, relie des archives dispersées et éclaire notre compréhension des sociétés humaines.",
        },
        "es": {
            "unlock_1": "Abre nuevas vías analíticas y digitales sobre la cultura y la historia en {subfield}.",
            "unlock_2": "Preserva patrimonio cultural y conecta archivos históricos clave para la sociedad.",
        },
    },
}


def build_impact_cascade(domain: str, field: str, subfield: str) -> dict[str, dict[str, str]]:
    tpl = FIELD_IMPACTS.get(field) or DEFAULT_DOMAIN_IMPACT[domain]
    return {
        lang: {
            "unlock_1": vals["unlock_1"].format(subfield=subfield),
            "unlock_2": vals["unlock_2"].format(subfield=subfield),
        }
        for lang, vals in tpl.items()
    }


def http_get_json(url: str, timeout: int = 25) -> Any:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8", errors="replace"))


def clean_wikitext(text: str) -> str:
    text = re.sub(r"<!--.*?-->", "", text, flags=re.S)
    text = re.sub(r"<ref[^>]*>.*?</ref>", "", text, flags=re.S)
    text = re.sub(r"<ref[^>]*/>", "", text)
    text = re.sub(r"<[^>]+>", "", text)
    text = re.sub(r"\[\[[^\]|]+\|([^\]]+)\]\]", r"\1", text)
    text = re.sub(r"\[\[([^\]]+)\]\]", r"\1", text)
    for _ in range(3):
        text = re.sub(r"\{\{[^{}]*\}\}", "", text)
    text = text.replace("'''", "").replace("''", "")
    text = re.sub(r"\[https?://\S+\s+([^\]]+)\]", r"\1", text)
    text = re.sub(r"\[https?://\S+\]", "", text)
    text = re.sub(r"\s+", " ", text).strip()
    return text


def tokenize(text: str) -> set[str]:
    stop = {"the", "and", "for", "with", "that", "from", "what", "how", "why", "are", "this", "can", "into", "their", "does", "there"}
    return {w for w in re.findall(r"[a-z0-9]{3,}", text.lower()) if w not in stop}


def default_adapter_for_tier(tier: str) -> tuple[str, str]:
    if tier == "tier1_formal":
        return (
            "exact_numeric_verifier",
            "Formal proof (Lean 4 / Coq) or exact algebraic/numeric verification with zero approximation, submitted via reproducible PR.",
        )
    if tier == "tier2_simulation":
        return (
            "docker_benchmark",
            "Reproducible simulation or fixed-seed benchmark container objectively beating the public state of the art.",
        )
    return (
        "protocol_peer_review",
        "Two-stage validation: reproducible in-silico / analytical screening followed by experimental confirmation or structured peer review.",
    )


def pick_best_subfield(
    text: str,
    field_subfields: list[dict[str, Any]],
    subfield_tokens: dict[str, set[str]],
) -> dict[str, Any]:
    q_tokens = tokenize(text)
    best = field_subfields[0]
    best_score = -1.0
    for sf in field_subfields:
        st = subfield_tokens[sf["id"]]
        overlap = len(q_tokens & st)
        score = overlap * 10.0 + (sf.get("researchers_world", 0) / 1_000_000.0)
        if score > best_score:
            best_score = score
            best = sf
    return best


def fetch_wikipedia_problems(
    subfields_by_field: dict[tuple[str, str], list[dict[str, Any]]],
    subfield_tokens: dict[str, set[str]],
) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    counters: collections.Counter[str] = collections.Counter()

    for page_title, domain, field, prefix in WIKI_PAGES:
        field_sfs = subfields_by_field.get((domain, field), [])
        if not field_sfs:
            continue
        url = (
            "https://en.wikipedia.org/w/api.php?"
            + urllib.parse.urlencode(
                {
                    "action": "query",
                    "prop": "revisions",
                    "rvprop": "content",
                    "rvslots": "main",
                    "titles": page_title,
                    "format": "json",
                    "formatversion": "2",
                }
            )
        )
        try:
            data = http_get_json(url)
            pages = data.get("query", {}).get("pages", [])
            if not pages or "missing" in pages[0]:
                continue
            wikitext = pages[0]["revisions"][0]["slots"]["main"]["content"]
        except Exception as exc:
            print(f"  [Wiki] Error on {page_title}: {exc}")
            continue

        current_section = ""
        skip_level: int | None = None
        added = 0

        for line in wikitext.splitlines():
            sec_match = re.match(r"^(={2,6})\s*(.+?)\s*\1\s*$", line)
            if sec_match:
                level = len(sec_match.group(1))
                sec_name = clean_wikitext(sec_match.group(2))
                sec_low = sec_name.lower()
                is_bad = sec_low in SKIP_SECTIONS or "solved" in sec_low or "resolved" in sec_low
                if skip_level is not None and level > skip_level:
                    continue
                current_section = sec_name
                skip_level = level if is_bad else None
                continue

            if skip_level is not None:
                continue

            # Accepter puces * et ** ainsi que définitions :
            if not (line.startswith("*") or line.startswith(":*")):
                continue

            cleaned = clean_wikitext(line.lstrip(":* ").strip())
            if len(cleaned) < 35 or len(cleaned) > 700:
                continue
            if cleaned.lower().startswith(("see ", "main article", "list of ", "category:")):
                continue

            if ":" in cleaned[:115]:
                raw_title, rest = cleaned.split(":", 1)
                title = raw_title.strip(" -–—")
                statement = rest.strip() if len(rest.strip()) >= 25 else cleaned
            elif "?" in cleaned[:150]:
                title = cleaned[: cleaned.index("?") + 1].strip()
                statement = cleaned
            else:
                title = (cleaned[:100].rsplit(" ", 1)[0] + "...") if len(cleaned) > 100 else cleaned
                statement = cleaned

            if len(title) < 8:
                continue

            sf = pick_best_subfield(f"{current_section} {title} {statement}", field_sfs, subfield_tokens)
            tier = sf["tier"]
            adapter, criteria = default_adapter_for_tier(tier)

            counters[prefix] += 1
            pid = f"{prefix}-{1000 + counters[prefix]}"
            page_url = f"https://en.wikipedia.org/wiki/{page_title}"
            if current_section:
                page_url += "#" + urllib.parse.quote(current_section.replace(" ", "_"))

            results.append(
                {
                    "id": pid,
                    "title": title,
                    "domain": domain,
                    "field": field,
                    "subfield": sf["subfield"],
                    "scinet_subfield_id": sf["id"],
                    "status": "open",
                    "source_type": "wikipedia_unsolved",
                    "section": current_section or field,
                    "statement": statement,
                    "impact_cascade": build_impact_cascade(domain, field, sf["subfield"]),
                    "verification": {
                        "tier": tier,
                        "adapter": adapter,
                        "verifier_repo": f"verifiers/pending/{pid.lower()}",
                        "metric": "Objective criterion open for community formalization via PR",
                        "criteria": criteria,
                        "compute_runs_on": "contributor_local",
                    },
                    "bounty": {
                        "amount_usd": 0,
                        "sponsor": "Open for sponsorship",
                        "partial_credit_enabled": True,
                        "split_rule": "Decomposable into verifiable milestones via PR",
                    },
                    "sources": [{"label": f"Wikipedia — {page_title.replace('_', ' ')}", "url": page_url}],
                    "agent_prompt_hint": (
                        f"Inspect open problem {pid} ({sf['subfield']}): \"{title}\". "
                        f"Formalize a testable sub-problem and reproducible verifier ({adapter}), "
                        f"run attempts locally, and open a PR with your verified result."
                    ),
                }
            )
            added += 1

        print(f"  [Wiki] {page_title}: +{added} problems -> {field}")
        time.sleep(0.12)

    return results


def fetch_openalex_open_problems(
    sf_by_id: dict[str, dict[str, Any]],
    topic_to_sf: dict[str, dict[str, str]],
) -> list[dict[str, Any]]:
    """
    Récupère à grande échelle de vrais articles récents d'OpenAlex ("open problems",
    "grand challenges", "unsolved problems", "open questions") sur TOUS les 4 grands
    domaines OpenAlex (Physical, Life, Health, Social Sciences) afin d'assurer une
    couverture équilibrée des 6 domaines et 318 sous-champs de SciNet.
    """
    # OpenAlex domains: 1=Life Sciences, 2=Social Sciences, 3=Physical Sciences, 4=Health Sciences
    plan = [
        ('title.search:"open problems"', None, 3),
        ('title.search:"grand challenges"', None, 3),
        ('title.search:"unsolved problems"', None, 2),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/1", 2),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/4", 2),
        ('title.search:"open questions"', "primary_topic.domain.id:https://openalex.org/domains/2", 2),
        ('title.search:"grand challenges"', "primary_topic.domain.id:https://openalex.org/domains/4", 2),
        ('title.search:"grand challenges"', "primary_topic.domain.id:https://openalex.org/domains/1", 2),
        ('title.search:"open problems"', "primary_topic.domain.id:https://openalex.org/domains/2", 2),
    ]

    seen_oa_ids: set[str] = set()
    domain_counts: collections.Counter[str] = collections.Counter()
    subfield_counts: collections.Counter[str] = collections.Counter()
    counters: collections.Counter[str] = collections.Counter()
    results: list[dict[str, Any]] = []

    for title_filter, extra_filter, pages in plan:
        for page in range(1, pages + 1):
            flt = f"{title_filter},publication_year:>2015,type:article|review"
            if extra_filter:
                flt += f",{extra_filter}"
            params = urllib.parse.urlencode(
                {
                    "filter": flt,
                    "sort": "cited_by_count:desc",
                    "per-page": "150",
                    "page": str(page),
                    "select": "id,doi,display_name,publication_year,cited_by_count,primary_topic,topics,primary_location",
                }
            )
            url = f"https://api.openalex.org/works?{params}"
            try:
                data = http_get_json(url, timeout=25)
            except Exception as exc:
                print(f"  [OpenAlex] Error ({title_filter}, p{page}): {exc}")
                break

            works = data.get("results", [])
            if not works:
                break

            for work in works:
                oa_id = work.get("id", "")
                if not oa_id or oa_id in seen_oa_ids:
                    continue
                title = (work.get("display_name") or "").strip()
                if len(title) < 20 or len(title) > 220:
                    continue

                matched_sf_id = None
                matched_topic_id = None
                candidate_topics = []
                if work.get("primary_topic"):
                    candidate_topics.append(work["primary_topic"])
                candidate_topics.extend(work.get("topics") or [])

                for t in candidate_topics:
                    raw_tid = (t.get("id") or "").rsplit("/", 1)[-1].lstrip("T")
                    if raw_tid in topic_to_sf:
                        sf_id = topic_to_sf[raw_tid]["sf_id"]
                        if sf_id in sf_by_id:
                            matched_sf_id = sf_id
                            matched_topic_id = f"T{raw_tid}"
                            break

                if not matched_sf_id:
                    continue
                if subfield_counts[matched_sf_id] >= 25:
                    continue

                sf = sf_by_id[matched_sf_id]
                domain = sf["domain"]
                tier = sf["tier"]
                adapter, criteria = default_adapter_for_tier(tier)

                seen_oa_ids.add(oa_id)
                subfield_counts[matched_sf_id] += 1
                domain_counts[domain] += 1

                prefix = DOMAIN_PREFIX.get(domain, "SCI")
                counters[prefix] += 1
                pid = f"{prefix}-{2000 + counters[prefix]}"

                doi = work.get("doi") or oa_id
                year = work.get("publication_year") or ""
                cites = work.get("cited_by_count") or 0
                venue = ""
                ploc = work.get("primary_location") or {}
                if ploc.get("source") and ploc["source"].get("display_name"):
                    venue = ploc["source"]["display_name"]

                statement = (
                    f"Peer-reviewed open-problems synthesis ({year}, {cites:,} citations"
                    + (f", {venue}" if venue else "")
                    + f"), mapped to SciNet subfield '{sf['subfield']}' via OpenAlex topic {matched_topic_id}."
                )

                results.append(
                    {
                        "id": pid,
                        "title": title,
                        "domain": domain,
                        "field": sf["field"],
                        "subfield": sf["subfield"],
                        "scinet_subfield_id": sf["id"],
                        "openalex_topic_ids": [matched_topic_id],
                        "status": "open",
                        "source_type": "openalex_literature",
                        "publication_year": year,
                        "cited_by_count": cites,
                        "statement": statement,
                        "impact_cascade": build_impact_cascade(domain, sf["field"], sf["subfield"]),
                        "verification": {
                            "tier": tier,
                            "adapter": adapter,
                            "verifier_repo": f"verifiers/pending/{pid.lower()}",
                            "metric": "Target sub-problem and metric extracted from source paper",
                            "criteria": criteria,
                            "compute_runs_on": "contributor_local",
                        },
                        "bounty": {
                            "amount_usd": 0,
                            "sponsor": "Open for sponsorship",
                            "partial_credit_enabled": True,
                            "split_rule": "Decomposable into verifiable milestones",
                        },
                        "sources": [
                            {"label": f"OpenAlex / DOI ({year}, {cites:,} citations)", "url": doi},
                        ],
                        "agent_prompt_hint": (
                            f"Read source paper ({doi}) for open challenge {pid} ({sf['subfield']}), "
                            f"extract a concrete sub-problem with a reproducible verifier ({adapter}), "
                            f"run experiments locally, and open a PR."
                        ),
                    }
                )
            time.sleep(0.12)

    print(f"  [OpenAlex] +{len(results)} open challenges across {len(subfield_counts)} subfields -> {dict(domain_counts)}")
    return results


def main() -> None:
    subfields = json.loads(SUBFIELDS_FILE.read_text(encoding="utf-8"))
    sf_by_id = {s["id"]: s for s in subfields}
    subfields_by_field: dict[tuple[str, str], list[dict[str, Any]]] = collections.defaultdict(list)
    subfield_tokens: dict[str, set[str]] = {}

    for s in subfields:
        subfields_by_field[(s["domain"], s["field"])].append(s)
        toks = tokenize(s["subfield"])
        for t in s.get("openalex_topics", []):
            toks |= tokenize(t["name"])
        for tk in s.get("top_tasks", []):
            toks |= tokenize(tk["task"])
        subfield_tokens[s["id"]] = toks

    def slugify(text: str) -> str:
        return re.sub(r"[^a-z0-9]+", "-", text.lower().strip()).strip("-")

    topic_to_sf: dict[str, dict[str, str]] = {}
    with open(SCINET_DATA / "openalex_topic_subfield_mapping.csv", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            sf_id = f"{slugify(row['field'])}__{slugify(row['subfield'])}"
            topic_to_sf[row["topic_id"]] = {"sf_id": sf_id, "topic_name": row["topic_name"]}

    curated = json.loads(SEED_FILE.read_text(encoding="utf-8"))
    print(f"[Seed] {len(curated)} flagship problems loaded")

    print("[Ingestion 1/2] Wikipedia — Unsolved problems across disciplines...")
    wiki_problems = fetch_wikipedia_problems(subfields_by_field, subfield_tokens)

    print("[Ingestion 2/2] OpenAlex API — Multi-domain Open Problems & Grand Challenges...")
    oa_problems = fetch_openalex_open_problems(sf_by_id, topic_to_sf)

    seen_titles: set[str] = set()
    merged: list[dict[str, Any]] = []
    for p in curated + wiki_problems + oa_problems:
        norm = re.sub(r"[^a-z0-9]+", "", p["title"].lower())[:80]
        if norm in seen_titles:
            continue
        seen_titles.add(norm)
        merged.append(p)

    # Compact JSON (pas d'indentation lourde) pour chargement ultra-rapide sur Cloudflare CDN
    OUT_PROBLEMS.write_text(json.dumps(merged, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")

    by_domain = collections.Counter(p["domain"] for p in merged)
    by_tier = collections.Counter(p["verification"]["tier"] for p in merged)
    by_source = collections.Counter(p.get("source_type", "unknown") for p in merged)
    unique_subfields = len({p["scinet_subfield_id"] for p in merged})
    unique_fields = len({(p["domain"], p["field"]) for p in merged})

    report = {
        "total_problems": len(merged),
        "domains_covered": len(by_domain),
        "fields_covered": unique_fields,
        "subfields_covered": unique_subfields,
        "by_domain": dict(by_domain),
        "by_tier": dict(by_tier),
        "by_source": dict(by_source),
    }
    OUT_REPORT.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")
    print("\n=== LARGE-SCALE INGESTION COMPLETE ===")
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
