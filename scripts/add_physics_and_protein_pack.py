#!/usr/bin/env python3
"""
Ajoute :
1. Les 8 problèmes emblématiques de physique manquants de la grille virale (pour un 30/30 complet),
   avec équations exactes, récits 'Pour tous' et Cascades d'Impact en 6 langues.
2. Un pack de 6 problèmes phares en Protein Folding / Biologie Structurale (au-delà d'AlphaFold statique)
   + ingestion ciblée OpenAlex sur le repliement et design de protéines.
3. Met à jour flagship.json, les shards physical-sciences.json & life-sciences.json,
   et relance la classification Impact Rank + mise à jour du manifeste.
"""

from __future__ import annotations

import collections
import json
import pathlib
import re
import urllib.parse
import urllib.request
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
WEB_DIR = ROOT / "web"
SHARDS_DIR = WEB_DIR / "data" / "shards"
MANIFEST_PATH = WEB_DIR / "data" / "catalog_manifest.json"
SEED_PATH = ROOT / "seed" / "curated_problems.json"

NEW_CURATED: list[dict[str, Any]] = [
    # --- 8 MISSING VIRAL PHYSICS PROBLEMS (COMPLETING 30/30) ---
    {
        "id": "PHYS-0002",
        "title": "The Quantum Measurement Problem (P = |ψ|²)",
        "title_fr": "Le problème de la mesure quantique (P = |ψ|²)",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Quantum Physics & Quantum Information",
        "scinet_subfield_id": "physics-astronomy__quantum-physics-quantum-information",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Establish a falsifiable physical mechanism—or exact mathematical derivation from unitary evolution—explaining how and when a quantum superposition transitions into a single definite classical outcome obeying Born's rule P = |ψ|², distinguishing objective collapse, decoherence, and Everettian branching experimentally.",
        "statement_fr": "Établir un mécanisme physique falsifiable — ou une dérivation exacte depuis l'évolution unitaire — expliquant comment une superposition quantique devient un résultat classique unique obéissant à la règle de Born P = |ψ|².",
        "plain_hook": {
            "en": "Quantum physics says particles exist in many states at once—until you look, and suddenly only one reality appears. Nobody knows what actually triggers that snap from quantum waves to our solid everyday world.",
            "fr": "La physique quantique dit qu'une particule existe dans plusieurs états à la fois — jusqu'au moment où on la mesure et qu'une seule réalité apparaît. Personne ne sait encore ce qui déclenche vraiment ce basculement.",
            "es": "La física cuántica dice que una partícula existe en muchos estados a la vez hasta que se mide. Nadie sabe todavía qué dispara realmente el salto a una única realidad.",
            "zh": "量子力学表明粒子在观测前处于叠加态，一经测量便坍缩为单一结果——至今无人确知究竟是什么物理机制触发了从量子波到经典现实的跃迁。",
            "ar": "تقول فيزياء الكم إن الجسيم يوجد في حالات متعددة معاً حتى لحظة القياس، حين تظهر حقيقة واحدة فقط. ولا أحد يعرف بعد ما الذي يُطلق هذا الانتقال فعلياً.",
            "hi": "क्वांटम भौतिकी कहती है कि कण मापने से पहले कई अवस्थाओं में एक साथ रहते हैं, फिर अचानक एक ही वास्तविकता दिखती है। आज तक कोई नहीं जानता यह बदलाव वास्तव में कैसे होता है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Resolves the deepest conceptual crack in modern physics and designs decisive tabletop macroscopic-superposition experiments.",
                "unlock_2": "Reveals fundamental limits of quantum computing coherence, ultra-sensitive quantum metrology, and the true nature of physical reality.",
            },
            "fr": {
                "unlock_1": "Résout la faille conceptuelle la plus profonde de la physique moderne et permet des expériences décisives de superposition macroscopique.",
                "unlock_2": "Dévoile les limites ultimes de la cohérence des ordinateurs quantiques, des capteurs quantiques et de la nature du réel.",
            },
            "es": {
                "unlock_1": "Resuelve la mayor grieta conceptual de la física moderna con experimentos decisivos de superposición macroscópica.",
                "unlock_2": "Define los límites fundamentales de la computación cuántica y la naturaleza de la realidad física.",
            },
            "zh": {
                "unlock_1": "弥合现代物理学最深的概念裂痕，催生可检验的宏观量子叠加决定性实验。",
                "unlock_2": "揭示量子计算退相干的终极极限与精密量子测量的物理边界。",
            },
            "ar": {
                "unlock_1": "يحل أعمق أزمة مفاهيمية في الفيزياء الحديثة ويهيئ لتجارب حاسمة للتراكب الكمي العياني.",
                "unlock_2": "يكشف الحدود القصوى للحوسبة الكمية والقياسات فائقة الدقة وطبيعة الواقع الفيزيائي.",
            },
            "hi": {
                "unlock_1": "आधुनिक भौतिकी की सबसे गहरी वैचारिक दरार को सुलझाता है और निर्णायक प्रयोगों का रास्ता खोलता है।",
                "unlock_2": "क्वांटम कंप्यूटिंग की अंतिम सीमाओं और भौतिक वास्तविकता की प्रकृति को स्पष्ट करता है।",
            },
        },
        "verification": {
            "tier": "tier1_formal",
            "adapter": "exact_numeric_verifier",
            "verifier_repo": "verifiers/pending/phys-0002-measurement",
            "criteria": "Mathematically consistent dynamical law predicting a falsifiable deviation from standard QM or exact theorem deriving Born rule without circularity.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Foundational Physics sponsorship"},
        "sources": [{"label": "Stanford Encyclopedia — Quantum Measurement Problem", "url": "https://plato.stanford.edu/entries/qt-issues/"}],
        "agent_prompt_hint": "Analyze objective collapse bounds (CSL/GRW/Diósi-Penrose) vs unitary Born-rule derivations and propose a falsifiable experimental discriminator.",
    },
    {
        "id": "PHYS-0003",
        "title": "Boltzmann Brains & the Cosmological Measure Problem (P ∝ e^(-ΔS/k))",
        "title_fr": "Cerveaux de Boltzmann et problème de la mesure cosmologique (P ∝ e^(-ΔS/k))",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Astrophysics & Cosmology",
        "scinet_subfield_id": "physics-astronomy__astrophysics-cosmology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "paradigm",
        "statement": "Formulate a UV-complete, self-consistent cosmological measure in eternal inflation and de Sitter space that avoids domination by thermal vacuum fluctuations (Boltzmann brains, P ∝ e^(-ΔS/k)) over ordinary observers.",
        "statement_fr": "Formuler une mesure cosmologique cohérente en inflation éternelle et espace de Sitter évitant que les fluctuations thermiques du vide (cerveaux de Boltzmann, P ∝ e^(-ΔS/k)) ne dominent les observateurs ordinaires.",
        "plain_hook": {
            "en": "If the universe lasts forever in empty space, random quantum hiccups should theoretically pop out disembodied brains more often than real galaxies with people. Fixing this paradox tests whether our models of eternal cosmology are broken.",
            "fr": "Si l'univers dure éternellement dans le vide, des fluctuations aléatoires devraient statistiquement produire plus de « cerveaux isolés » que de vraies galaxies. Résoudre ce paradoxe teste la solidité même de notre cosmologie.",
            "es": "Si el universo dura para siempre, fluctuaciones aleatorias deberían producir más cerebros aislados que galaxias reales. Resolver esta paradoja pone a prueba toda nuestra cosmología.",
            "zh": "如果宇宙在空虚德西特空间中永恒存在，热涨落理论上会比正常星系更频繁地随机产生“玻尔兹曼大脑”。化解这一悖论将直接检验永恒暴胀与宇宙学模型是否自洽。",
            "ar": "إذا استمر الكون للأبد في فراغ، فتتوقع المعادلات نشوء أدمغة عشوائية أكثر من المجرات الحقيقية. حل هذه المفارقة يختبر صحة نماذجنا الكونية الكبرى.",
            "hi": "यदि ब्रह्मांड अनंत काल तक रहे, तो क्वांटम उतार-चढ़ाव से वास्तविक आकाशगंगाओं से अधिक यादृच्छिक मस्तिष्क बनने चाहिए। इस विरोधाभास का हल हमारे ब्रह्मांडीय सिद्धांतों की कसौटी है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Establishes a rigorous probability measure for eternal inflation and late-time de Sitter quantum thermodynamics.",
                "unlock_2": "Rules out inconsistent dark-energy and string-landscape models while pinning down the true long-term fate of our universe.",
            },
            "fr": {
                "unlock_1": "Établit une mesure probabiliste rigoureuse pour l'inflation éternelle et la thermodynamique quantique de Sitter.",
                "unlock_2": "Élimine les modèles cosmologiques incohérents et précise le véritable destin à long terme de notre univers.",
            },
            "es": {
                "unlock_1": "Define una medida probabilística rigurosa para la inflación eterna y el espacio de Sitter.",
                "unlock_2": "Descarta modelos inconsistentes de energía oscura y aclara el destino final del universo.",
            },
            "zh": {
                "unlock_1": "为永恒暴胀与德西特量子热力学建立自洽的概率测度。",
                "unlock_2": "排除不自洽的暗能量与弦景观模型，揭示宇宙的终极命运。",
            },
            "ar": {
                "unlock_1": "يضع مقياساً احتمالياً متماسكاً للتضخم الأبدي والديناميكا الحرارية الكمية.",
                "unlock_2": "يستبعد النماذج الكونية غير المتسقة ويحدد المصير النهائي للكون.",
            },
            "hi": {
                "unlock_1": "अनंत स्फीति और डी-सिटर स्पेस के लिए सुसंगत प्रायिकता माप स्थापित करता है।",
                "unlock_2": "असंगत डार्क एनर्जी मॉडलों को खारिज कर ब्रह्मांड के अंतिम भाग्य को स्पष्ट करता है।",
            },
        },
        "verification": {
            "tier": "tier1_formal",
            "adapter": "exact_numeric_verifier",
            "verifier_repo": "verifiers/pending/phys-0003-boltzmann",
            "criteria": "Consistent mathematical derivation bounding vacuum fluctuation rates vs decay rates in semi-classical gravity.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Cosmology sponsorship"},
        "sources": [{"label": "arXiv — Why Boltzmann Brains Are Bad (Sean Carroll)", "url": "https://arxiv.org/abs/1702.00850"}],
        "agent_prompt_hint": "Analyze de Sitter fluctuation suppression mechanisms and formalize consistency constraints between vacuum decay lifetimes and Boltzmann brain nucleation.",
    },
    {
        "id": "PHYS-0004",
        "title": "Electroweak Vacuum Decay & Higgs Metastability (λ(μ) < 0)",
        "title_fr": "Désintégration du vide électrofaible et métastabilité du Higgs (λ(μ) < 0)",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Particle & High-Energy Physics",
        "scinet_subfield_id": "physics-astronomy__particle-high-energy-physics",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Determine to high loop order—including quantum gravitational and beyond-Standard-Model corrections—whether the Higgs quartic coupling λ(μ) turning negative at high energy scales implies true electroweak vacuum metastability and compute exact bounce-action decay lifetimes.",
        "statement_fr": "Déterminer avec précision (incluant les corrections gravitationnelles et au-delà du Modèle Standard) si le passage en négatif du couplage quartique du Higgs λ(μ) rend le vide électrofaible métastable et calculer sa durée de vie exacte.",
        "plain_hook": {
            "en": "Our best measurements of the Higgs boson hint that 'empty space' itself may not be in its lowest energy state—meaning a bubble of true vacuum could theoretically rewrite the laws of physics at the speed of light.",
            "fr": "Nos mesures les plus précises du boson de Higgs suggèrent que le « vide » lui-même n'est peut-être pas totalement stable — et qu'une bulle de vrai vide pourrait théoriquement réécrire les lois physiques à la vitesse de la lumière.",
            "es": "Las mediciones del bosón de Higgs sugieren que el vacío podría ser metaestable y decaer a un estado de menor energía reescribiendo las leyes de la física.",
            "zh": "对希格斯玻色子的精密测量暗示：我们所处的“真空”可能并非最低能量状态——理论上量子隧穿可能引发以光速扩张的真空衰变泡。",
            "ar": "تشير أدق قياسات بوزون هيغز إلى أن الفراغ نفسه قد لا يكون في أدنى حالة طاقة مستقرة، مما يفتح احتمال تحوّل فيزيائي جذري في بنية الكون.",
            "hi": "हिग्स बोसोन के सटीक माप संकेत देते हैं कि हमारा 'शून्य स्थान' पूरी तरह स्थिर न होकर मेटास्टेबल हो सकता है—जो ब्रह्मांड के भौतिक नियमों के स्थायित्व पर बड़ा सवाल उठाता है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Tightens precision renormalization-group calculations of the Higgs potential and constrains new physics above the TeV scale.",
                "unlock_2": "Guides next-generation particle collider design (FCC / Muon Collider) and reveals why our universe survived primordial inflation.",
            },
            "fr": {
                "unlock_1": "Affine les calculs de groupe de renormalisation du potentiel de Higgs et contraint la nouvelle physique au-delà du TeV.",
                "unlock_2": "Guide la conception des futurs collisionneurs (FCC / collisionneur de muons) et explique la survie de l'univers pendant l'inflation.",
            },
            "es": {
                "unlock_1": "Refina el cálculo del potencial de Higgs y acota nueva física más allá de la escala TeV.",
                "unlock_2": "Orienta los próximos colisionadores y explica cómo sobrevivió el universo a la inflación primordial.",
            },
            "zh": {
                "unlock_1": "提升希格斯势高阶重整化群计算精度，强力约束 TeV 以上的新物理。",
                "unlock_2": "指导下一代对撞机设计，并揭示宇宙如何在原初暴胀期间保持稳定。",
            },
            "ar": {
                "unlock_1": "يدقّق حسابات جهد هيغز ويضع قيوداً صارمة على الفيزياء الجديدة فوق مقياس تيرا إلكترون فولت.",
                "unlock_2": "يوجه تصميم المسرّعات القادمة ويفسر صمود الكون خلال التضخم الأولي.",
            },
            "hi": {
                "unlock_1": "हिग्स विभव की उच्च-स्तरीय गणना को सटीक बनाता है और नए कण भौतिकी पर सीमाएँ तय करता है।",
                "unlock_2": "अगली पीढ़ी के कोलाइडर डिज़ाइन का मार्गदर्शन करता है और प्रारंभिक ब्रह्मांड के स्थायित्व को समझाता है।",
            },
        },
        "verification": {
            "tier": "tier1_formal",
            "adapter": "exact_numeric_verifier",
            "verifier_repo": "verifiers/pending/phys-0004-vacuum-decay",
            "criteria": "Reproducible multi-loop RGE and Coleman-De Luccia bounce action computation with explicit uncertainty bounds.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for High-Energy Physics sponsorship"},
        "sources": [{"label": "Review of Electroweak Vacuum Stability (arXiv)", "url": "https://arxiv.org/abs/1809.06923"}],
        "agent_prompt_hint": "Compute precision Higgs effective potential RGE running and Coleman-De Luccia gravitational bounce actions reproducibly in Python/SymPy.",
    },
    {
        "id": "PHYS-0005",
        "title": "Alcubierre Warp Metric & Positive-Energy Spacetime Bounds ((dx - v_s f dt)²)",
        "title_fr": "Métrique warp d'Alcubierre et bornes d'énergie positive ((dx - v_s f dt)²)",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Astrophysics & Cosmology",
        "scinet_subfield_id": "physics-astronomy__astrophysics-cosmology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Determine the strict lower bounds on exotic/negative energy density (or prove impossibility/feasibility under quantum energy inequalities) for subluminal and superluminal warp-drive spacetime metrics in General Relativity.",
        "statement_fr": "Déterminer les bornes minimales strictes d'énergie négative (ou prouver faisabilité/impossibilité sous inégalités d'énergie quantiques) pour les métriques warp en Relativité Générale.",
        "plain_hook": {
            "en": "Einstein's equations technically allow a bubble of warped space that carries a ship across the galaxy without breaking the local speed of light—but every version so far demands impossible negative energy. Can spacetime engineering work with normal energy?",
            "fr": "Les équations d'Einstein autorisent mathématiquement une bulle d'espace-temps contracté qui déplace un vaisseau sans dépasser localement la vitesse de la lumière — mais elles exigent une énergie négative irréaliste. Peut-on réduire ou éliminer cette contrainte ?",
            "es": "Las ecuaciones de Einstein permiten matemáticamente una burbuja warp, pero hoy exige energía negativa imposible. ¿Cuáles son los límites exactos en relatividad general?",
            "zh": "爱因斯坦方程在数学上允许曲速泡存在，但迄今所有方案都需要难以实现的负能量。在量子能量不等式下，时空度规工程的严格物理下界究竟在哪里？",
            "ar": "تسمح معادلات أينشتاين رياضياً بفقاعة انحناء زمكاني، لكن كل النماذج الحالية تتطلب طاقة سلبية مستحيلة. ما هي الحدود الفيزيائية الدقيقة في النسبية العامة؟",
            "hi": "आइंस्टीन के समीकरण सैद्धांतिक रूप से वार्प बबल की अनुमति देते हैं, पर अब तक हर मॉडल असंभव नकारात्मक ऊर्जा माँगता है। सामान्य सापेक्षता में इसकी सटीक ऊर्जा सीमाएँ क्या हैं?",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Maps the exact boundary between allowed and forbidden spacetime geometries under quantum energy inequalities.",
                "unlock_2": "Either establishes rigorous impossibility theorems for FTL travel or uncovers physically realizable subluminal gravitational-propulsion architectures.",
            },
            "fr": {
                "unlock_1": "Cartographie la frontière exacte entre géométries d'espace-temps autorisées et interdites par les inégalités d'énergie quantiques.",
                "unlock_2": "Établit soit des théorèmes d'impossibilité rigoureux, soit des pistes réalistes de manipulation gravitationnelle subluminique.",
            },
            "es": {
                "unlock_1": "Traza el límite exacto entre geometrías espaciotemporales permitidas y prohibidas por desigualdades cuánticas.",
                "unlock_2": "Establece teoremas rigurosos sobre propulsión gravitacional y límites físicos del viaje interestelar.",
            },
            "zh": {
                "unlock_1": "划定量子能量不等式下允许与禁止时空几何的精确物理边界。",
                "unlock_2": "要么给出超光速的严格不可能定理，要么揭示可物理实现的亚光速引力推进机制。",
            },
            "ar": {
                "unlock_1": "يحدد بدقة الفاصل بين هندسات الزمكان المسموحة والممنوعة وفق متباينات الطاقة الكمية.",
                "unlock_2": "يضع مبرهنات حاسمة حول حدود السفر بين النجوم أو الدفع الجاذبي.",
            },
            "hi": {
                "unlock_1": "क्वांटम ऊर्जा असमानताओं के तहत संभव और असंभव स्पेसटाइम ज्यामिति की सटीक सीमा तय करता है।",
                "unlock_2": "अंतरतारकीय यात्रा की भौतिक सीमाओं या गुरुत्वाकर्षण प्रणोदन के वास्तविक सिद्धांतों को स्पष्ट करता है।",
            },
        },
        "verification": {
            "tier": "tier1_formal",
            "adapter": "exact_numeric_verifier",
            "verifier_repo": "verifiers/pending/phys-0005-warp-metric",
            "criteria": "Symbolic Einstein tensor G_μν = 8πT_μν verification checking weak/null/dominant energy conditions across the full 4D manifold.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Gravitational Physics sponsorship"},
        "sources": [{"label": "Physical Warp Drives (Bobrick & Martire, CQG / arXiv)", "url": "https://arxiv.org/abs/2102.06824"}],
        "agent_prompt_hint": "Use symbolic tensor calculus (SymPy/EinsteinPy) to evaluate WEC/NEC/DEC stress-energy tensors on candidate warp metrics and minimize total energy-condition violations.",
    },
    {
        "id": "PHYS-0006",
        "title": "Black Hole Superradiance & Black Hole Bomb Instabilities (ω < m Ω_H)",
        "title_fr": "Superradiance des trous noirs et instabilité « bombe à trou noir » (ω < m Ω_H)",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Astrophysics & Cosmology",
        "scinet_subfield_id": "physics-astronomy__astrophysics-cosmology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "paradigm",
        "statement": "Characterize the nonlinear backreaction, gravitational-wave signatures, and saturation endpoints of rotational superradiant instabilities (ω < m Ω_H) around Kerr black holes coupled to ultralight bosonic fields (axions/dark photons).",
        "statement_fr": "Caractériser la rétroaction non linéaire, les signatures en ondes gravitationnelles et l'état final des instabilités superradiantes (ω < m Ω_H) autour des trous noirs de Kerr couplés aux champs bosoniques ultralégers.",
        "plain_hook": {
            "en": "Spinning black holes can amplify passing waves by draining their own rotational energy—turning astrophysical black holes into colossal natural particle detectors for elusive dark-matter axions.",
            "fr": "Un trou noir en rotation peut amplifier des ondes en cédant son énergie de rotation — transformant les trous noirs astrophysiques en détecteurs géants naturels de matière noire (axions).",
            "es": "Los agujeros negros en rotación pueden amplificar ondas extrayendo energía rotacional, convirtiéndose en detectores naturales gigantes de materia oscura.",
            "zh": "旋转黑洞可通过超辐射放大波场并释放自转能，从而把天体黑洞变成探测超轻暗物质轴子的巨型天然粒子探测器。",
            "ar": "يمكن للثقوب السوداء الدوّارة تضخيم الموجات عبر سحب طاقة دورانها، مما يحولها إلى كواشف كونية عملاقة لجسيمات المادة المظلمة الخفية.",
            "hi": "घूमते ब्लैक होल अपनी घूर्णन ऊर्जा से तरंगों को प्रवर्धित कर सकते हैं—जिससे वे डार्क मैटर एक्सियन खोजने के लिए विशाल प्राकृतिक डिटेक्टर बन जाते हैं।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Delivers exact nonlinear gravitational-wave templates for boson clouds around spinning black holes.",
                "unlock_2": "Turns LIGO/Virgo/LISA observatories into precision probes of ultralight dark matter across mass ranges unreachable by Earth-based colliders.",
            },
            "fr": {
                "unlock_1": "Fournit des gabarits exacts d'ondes gravitationnelles pour les nuages de bosons autour des trous noirs en rotation.",
                "unlock_2": "Transforme LIGO, Virgo et LISA en détecteurs de matière noire ultralégère dans des gammes inaccessibles aux collisionneurs terrestres.",
            },
            "es": {
                "unlock_1": "Genera plantillas precisas de ondas gravitacionales para nubes de bosones alrededor de agujeros negros.",
                "unlock_2": "Convierte a LIGO y LISA en detectores de materia oscura ultraligera inalcanzable en aceleradores.",
            },
            "zh": {
                "unlock_1": "给出旋转黑洞周围玻色子云非线性演化的精确引力波波形模板。",
                "unlock_2": "让 LIGO/LISA 引力波天文台能够探测地面加速器触及不到的超轻暗物质。",
            },
            "ar": {
                "unlock_1": "يوفر نماذج دقيقة لموجات الجاذبية الناتجة عن سحب البوزونات حول الثقوب السوداء.",
                "unlock_2": "يحول مراصد LIGO و LISA إلى مجسات دقيقة للمادة المظلمة فائقة الخفة.",
            },
            "hi": {
                "unlock_1": "घूमते ब्लैक होल के चारों ओर बोसॉन बादलों के सटीक गुरुत्वाकर्षण तरंग मॉडल देता है।",
                "unlock_2": "LIGO और LISA को डार्क मैटर खोजने के सटीक उपकरणों में बदल देता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "python_simulator",
            "verifier_repo": "verifiers/pending/phys-0006-superradiance",
            "criteria": "Reproducible numerical relativity / Teukolsky-equation solver matching energy-conservation bounds and benchmark Kerr growth rates.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Gravitational-Wave Astrophysics sponsorship"},
        "sources": [{"label": "Superradiance — Brito, Cardoso & Pani (arXiv)", "url": "https://arxiv.org/abs/1501.06570"}],
        "agent_prompt_hint": "Solve the coupled Kerr superradiant perturbation equations numerically, verify angular momentum conservation, and compute continuous GW strain spectra.",
    },
    {
        "id": "PHYS-0007",
        "title": "Overcoming the Tokamak Fusion Density Limit (Greenwald Limit: n_G = I_p / (π a²))",
        "title_fr": "Dépasser la limite de densité en fusion tokamak (Limite de Greenwald : n_G = I_p / (π a²))",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Plasma Physics",
        "scinet_subfield_id": "physics-astronomy__plasma-physics",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Develop a predictive first-principles magnetohydrodynamic + edge-turbulence control theory explaining and reliably surpassing the empirical Greenwald plasma density limit n_G = I_p / (π a²) without triggering disruptive radiative collapses.",
        "statement_fr": "Développer une théorie prédictive MHD + turbulence de bord permettant de comprendre et dépasser durablement la limite empirique de densité de Greenwald n_G = I_p / (π a²) sans provoquer de disruption du plasma.",
        "plain_hook": {
            "en": "Fusion reactors generate dramatically more power when you pack more fuel into the plasma—but push density past an empirical wall called the Greenwald limit and the plasma violently crashes. Cracking that wall shrinks fusion power plants.",
            "fr": "Plus on densifie le plasma d'un réacteur à fusion, plus il produit d'énergie — mais au-delà d'un mur empirique appelé limite de Greenwald, le plasma s'effondre brutalement. Faire sauter ce mur rend la fusion beaucoup plus compacte et rentable.",
            "es": "Si aumentas la densidad del plasma en un reactor de fusión, la potencia se dispara, pero al pasar el límite de Greenwald el plasma colapsa. Superarlo abarata la energía de fusión.",
            "zh": "聚变堆等离子体密度越高，输出功率越猛——但一旦突破经验性的格林沃尔德密度极限，等离子体就会剧烈破裂。攻破这堵墙将大幅缩小聚变电站体积与成本。",
            "ar": "تنتج مفاعلات الاندماج طاقة أكبر بكثير كلما زادت كثافة البلازما، لكن تجاوز حد غرينوالد يؤدي لانهيار البلازما. كسر هذا الحد يجعل طاقة الاندماج أصغر وأرخص.",
            "hi": "फ्यूज़न रिएक्टर में प्लाज़्मा घनत्व बढ़ाने से ऊर्जा उत्पादन तेजी से बढ़ता है—पर ग्रीनवाल्ड सीमा पार करते ही प्लाज़्मा अस्थिर होकर ढह जाता है। इस सीमा को पार करना स्वच्छ फ्यूज़न ऊर्जा को सस्ता और व्यावहारिक बनाएगा।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Enables stable high-density H-mode operation above n_G, multiplying fusion power output (which scales as n²) in compact tokamaks.",
                "unlock_2": "Cuts the capital cost and timeline of commercial zero-carbon fusion power plants—unlocking abundant clean electricity, desalination, and industrial heat.",
            },
            "fr": {
                "unlock_1": "Permet un fonctionnement stable haute densité au-delà de n_G, multipliant la puissance de fusion (proportionnelle à n²) dans des tokamaks compacts.",
                "unlock_2": "Réduit massivement le coût et les délais des centrales à fusion commerciales — débloquant une énergie propre abondante, le dessalement et la décarbonation industrielle.",
            },
            "es": {
                "unlock_1": "Permite operar de forma estable por encima de n_G, multiplicando la potencia de fusión en tokamaks compactos.",
                "unlock_2": "Acelera las centrales comerciales de fusión limpia y abarata drásticamente la energía global.",
            },
            "zh": {
                "unlock_1": "实现超越格林沃尔德极限的稳态高密度运行，让紧凑型托卡马克聚变功率成倍提升。",
                "unlock_2": "大幅缩短商用零碳核聚变电站的建设周期与造价，解锁充沛清洁电力与海水淡化。",
            },
            "ar": {
                "unlock_1": "يتيح تشغيل البلازما بثبات فوق حد غرينوالد، مما يضاعف إنتاج طاقة الاندماج في مفاعلات مدمجة.",
                "unlock_2": "يخفض تكلفة محطات الاندماج التجاري ويفتح عصراً من الكهرباء النظيفة الوفيرة.",
            },
            "hi": {
                "unlock_1": "कॉम्पैक्ट टोकामाक में n_G से ऊपर स्थिर उच्च-घनत्व संचालन संभव बनाकर फ्यूज़न ऊर्जा उत्पादन को कई गुना बढ़ाता है।",
                "unlock_2": "व्यावसायिक स्वच्छ फ्यूज़न बिजली घरों की लागत व समय घटाकर असीमित स्वच्छ ऊर्जा का मार्ग खोलता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "docker_benchmark",
            "verifier_repo": "verifiers/pending/phys-0007-greenwald",
            "criteria": "Reproducible edge-turbulence / MHD control simulation preventing radiative collapse above 1.2x n_G validated against DIII-D/JET open shots.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Fusion Energy R&D sponsorship"},
        "sources": [{"label": "First-Principles Theory of the Tokamak Density Limit (PRL / arXiv)", "url": "https://arxiv.org/abs/2202.07577"}],
        "agent_prompt_hint": "Model edge scrape-off-layer radiative instability and magnetic-shaping/pellet-fueling controllers to sustain stable confinement beyond 1.2x Greenwald density.",
    },
    {
        "id": "PHYS-0008",
        "title": "First-Principles Origin of the Fine-Structure Constant (α⁻¹ ≈ 137.035999)",
        "title_fr": "Origine fondamentale de la constante de structure fine (α⁻¹ ≈ 137,035999)",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Particle & High-Energy Physics",
        "scinet_subfield_id": "physics-astronomy__particle-high-energy-physics",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "nobel",
        "statement": "Derive the dimensionless electromagnetic coupling constant α = e²/(4πε₀ħc) ≈ 1/137.035999177 from an underlying fundamental unified theory—or establish precise astrophysical/atomic-clock bounds on whether α varies over cosmic spacetime.",
        "statement_fr": "Dériver la constante sans dimension de couplage électromagnétique α ≈ 1/137,035999177 depuis une théorie unifiée fondamentale — ou établir des bornes ultra-précises sur sa variation cosmique.",
        "plain_hook": {
            "en": "Richard Feynman called 1/137 'one of the greatest damn mysteries of physics.' This pure number controls how light interacts with atoms—if it were off by a few percent, stars couldn't forge carbon and chemistry wouldn't exist.",
            "fr": "Richard Feynman appelait 1/137 « l'un des plus grands mystères de la physique ». Ce nombre pur règle la force de la lumière sur les atomes : légèrement différent, les étoiles ne pourraient même pas fabriquer de carbone.",
            "es": "Feynman llamó a 1/137 uno de los mayores misterios de la física: este número puro gobierna la interacción de la luz con la materia y permite la química y las estrellas.",
            "zh": "费曼称 1/137 是“物理学最深奥的谜团之一”。这个纯无量纲数主宰光与原子的相互作用——哪怕偏差几个百分点，恒星都无法合成碳元素。",
            "ar": "وصف ريتشارد فاينمان العدد 1/137 بأنه أحد أعظم ألغاز الفيزياء؛ فهو الرقم الخالص الذي يضبط تفاعل الضوء مع الذرات ويجعل الكيمياء والحياة ممكنة.",
            "hi": "रिचर्ड फाइनमैन ने 1/137 को भौतिकी के सबसे बड़े रहस्यों में से एक कहा था। यह शुद्ध संख्या प्रकाश और परमाणुओं के बीच के बल को तय करती है जिससे तारे और रसायन संभव हैं।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Explains why the Standard Model's free parameters take their exact measured values instead of arbitrary numbers.",
                "unlock_2": "Points directly to the true unification framework connecting electromagnetism, the strong/weak forces, and gravity.",
            },
            "fr": {
                "unlock_1": "Explique pourquoi les paramètres libres du Modèle Standard prennent exactement ces valeurs précises.",
                "unlock_2": "Pointe directement vers la véritable théorie unifiant électromagnétisme, forces nucléaires et gravitation.",
            },
            "es": {
                "unlock_1": "Explica por qué los parámetros del Modelo Estándar tienen exactamente sus valores medidos.",
                "unlock_2": "Señala directamente hacia la teoría unificada que conecta todas las fuerzas fundamentales.",
            },
            "zh": {
                "unlock_1": "解释标准模型自由参数为何精确取到当前实测数值。",
                "unlock_2": "直指统一电磁力、核力与引力的更底层物理理论。",
            },
            "ar": {
                "unlock_1": "يفسر لماذا تأخذ ثوابت النموذج القياسي قيمها الدقيقة المقاسة.",
                "unlock_2": "يقود مباشرة إلى النظرية الموحدة التي تربط القوى الأساسية والجاذبية.",
            },
            "hi": {
                "unlock_1": "समझाता है कि स्टैंडर्ड मॉडल के स्थिरांकों के यही सटीक मान क्यों हैं।",
                "unlock_2": "विद्युत-चुंबकत्व, नाभिकीय बलों और गुरुत्वाकर्षण को जोड़ने वाले एकीकृत सिद्धांत की राह दिखाता है।",
            },
        },
        "verification": {
            "tier": "tier1_formal",
            "adapter": "exact_numeric_verifier",
            "verifier_repo": "verifiers/pending/phys-0008-fine-structure",
            "criteria": "Non-numerological physical derivation from a consistent QFT/unified theory matching CODATA α⁻¹ = 137.035999177(21) and running to M_Z.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Fundamental Physics sponsorship"},
        "sources": [{"label": "CODATA Fine-Structure Constant & QED Precision Tests", "url": "https://physics.nist.gov/cgi-bin/cuu/Value?alphinv"}],
        "agent_prompt_hint": "Evaluate gauge-coupling unification running (SM/GUT/asymptotic safety) and precision atomic-clock constraints on Δα/α without ad-hoc numerology.",
    },
    {
        "id": "PHYS-0009",
        "title": "Experimental Detection & Microstate Theory of Hawking Radiation (T_H = ħc³ / 8πGMk_B)",
        "title_fr": "Détection expérimentale et théorie microscopique du rayonnement de Hawking",
        "domain": "Physical Sciences",
        "field": "Physics & Astronomy",
        "subfield": "Astrophysics & Cosmology",
        "scinet_subfield_id": "physics-astronomy__astrophysics-cosmology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "nobel",
        "statement": "Develop a decisive observational protocol for detecting astrophysical Hawking radiation (e.g. primordial black hole evaporation bursts) or prove exact microstate unitarity of the Hawking spectrum beyond semi-classical approximations.",
        "statement_fr": "Concevoir un protocole d'observation décisif du rayonnement de Hawking astrophysique (ex. évaporation de trous noirs primordiaux) ou démontrer l'unitarité microscopique exacte du spectre de Hawking.",
        "plain_hook": {
            "en": "Stephen Hawking proved that black holes aren't totally black—they slowly glow and evaporate. Yet 50 years later, we still haven't directly observed a single astrophysical Hawking photon, and how information escapes remains a crown mystery.",
            "fr": "Stephen Hawking a prédit que les trous noirs ne sont pas totalement noirs : ils rayonnent et s'évaporent lentement. Cinquante ans plus tard, aucun photon de Hawking astrophysique n'a encore été détecté directement.",
            "es": "Hawking predijo que los agujeros negros brillan y se evaporan, pero 50 años después aún no hemos detectado directamente radiación de Hawking astrofísica.",
            "zh": "霍金预言黑洞并非全黑，而是会缓慢辐射并蒸发。然而五十年过去，人类仍未直接观测到天体霍金光子，其微观量子信息机制仍是悬案。",
            "ar": "تنبأ هوكينغ بأن الثقوب السوداء تشع وتتبخر ببطء، لكن بعد خمسين عاماً لم نرصد مباشرة فوتون هوكينغ فلكياً واحداً، ولا تزال آلية حفظ المعلومات غامضة.",
            "hi": "स्टीफन हॉकिंग ने बताया था कि ब्लैक होल धीरे-धीरे विकिरण छोड़कर वाष्पित होते हैं—पर 50 साल बाद भी खगोलीय हॉकिंग विकिरण का सीधा अवलोकन अभी बाकी है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Provides the first direct empirical bridge between General Relativity, Quantum Field Theory, and Thermodynamics.",
                "unlock_2": "Tests quantum gravity and primordial black hole dark-matter hypotheses directly with gamma-ray and neutrino observatories.",
            },
            "fr": {
                "unlock_1": "Offre le premier pont empirique direct entre Relativité Générale, Théorie Quantique des Champs et Thermodynamique.",
                "unlock_2": "Permet de tester directement la gravité quantique et les trous noirs primordiaux avec les observatoires gamma et neutrinos.",
            },
            "es": {
                "unlock_1": "Aporta el primer puente empírico directo entre relatividad general, teoría cuántica y termodinámica.",
                "unlock_2": "Permite probar la gravedad cuántica y los agujeros negros primordiales con observatorios de rayos gamma.",
            },
            "zh": {
                "unlock_1": "在广义相对论、量子场论与热力学之间架起首个直接实证桥梁。",
                "unlock_2": "借助伽马射线与中微子天文台直接检验量子引力与原初黑洞暗物质假说。",
            },
            "ar": {
                "unlock_1": "يقدم أول جسر تجريبي مباشر يربط النسبية العامة بنظرية المجال الكمي والديناميكا الحرارية.",
                "unlock_2": "يختبر الجاذبية الكمية وفرضيات الثقوب السوداء البدائية مباشرة عبر مراصد أشعة غاما.",
            },
            "hi": {
                "unlock_1": "सामान्य सापेक्षता, क्वांटम फील्ड थ्योरी और ऊष्मागतिकी के बीच पहला सीधा प्रायोगिक सेतु बनाता है।",
                "unlock_2": "गामा-रे और न्यूट्रिनो वेधशालाओं से क्वांटम ग्रेविटी के प्रत्यक्ष परीक्षण को संभव बनाता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "python_simulator",
            "verifier_repo": "verifiers/pending/phys-0009-hawking",
            "criteria": "Reproducible Page-curve / PBH gamma-ray burst spectral model validated against Fermi-LAT / HAWC open sensitivity limits.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Astrophysics sponsorship"},
        "sources": [{"label": "Primordial Black Hole Evaporation Constraints (arXiv)", "url": "https://arxiv.org/abs/2002.12778"}],
        "agent_prompt_hint": "Simulate primordial black hole final-second Hawking burst spectra (BlackHawk) and compute optimal detection filters against open Fermi-LAT / CTA sensitivity curves.",
    },
    # --- 6 POWERHOUSE PROTEIN FOLDING & STRUCTURAL BIOLOGY PROBLEMS ---
    {
        "id": "BIO-0002",
        "title": "De Novo Prediction of Protein–Ligand Binding Kinetics (k_on / k_off) & Induced Fit",
        "title_fr": "Prédiction de novo de la cinétique de liaison protéine-ligand (k_on / k_off)",
        "domain": "Life Sciences",
        "field": "Biology",
        "subfield": "Bioinformatics & Computational Biology",
        "scinet_subfield_id": "biology__bioinformatics-computational-biology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Predict both association/dissociation rates (k_on, k_off) and induced-fit pocket reorganization for unseen protein–small-molecule complexes within 1 order of magnitude of experimental residence times on open kinetic benchmarks.",
        "statement_fr": "Prédire les constantes cinétiques d'association/dissociation (k_on, k_off) et le réarrangement induit de la poche de liaison pour des complexes protéine-molécule inédits à moins d'un ordre de grandeur des temps de résidence expérimentaux.",
        "plain_hook": {
            "en": "Knowing a protein's shape isn't enough to make a great drug—what matters in the human body is how fast the drug locks in and how long it stays attached. Predicting that real-time molecular choreography is still unsolved.",
            "fr": "Connaître la forme 3D d'une protéine ne suffit pas pour créer un bon médicament : ce qui compte dans le corps, c'est la vitesse à laquelle la molécule s'accroche et combien de temps elle reste fixée.",
            "es": "Conocer la forma 3D de una proteína no basta: para un buen fármaco importa cuánto tarda en unirse y cuánto tiempo permanece acoplado.",
            "zh": "只知道蛋白质的静态三维结构还不够——决定药效的关键是药物分子结合得有多快、停留时间有多长。精准预测这种实时动态结合动力学仍未解决。",
            "ar": "معرفة شكل البروتين لا تكفي لصنع دواء ناجح؛ ما يهم داخل الجسم هو سرعة ارتباط الدواء ومدة بقائه ملتصقاً بالهدف.",
            "hi": "सिर्फ प्रोटीन का 3D आकार जानना काफी नहीं है—असली दवा की सफलता इस पर निर्भर करती है कि अणु कितनी तेजी से जुड़ता है और कितनी देर जुड़ा रहता है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Predicts real in-vivo drug durability and selectivity computationally before synthesizing a single vial.",
                "unlock_2": "Slashes the 90% clinical failure rate of drug discovery—making life-saving medicines 5x faster and dramatically cheaper to bring to patients.",
            },
            "fr": {
                "unlock_1": "Prédit la durée d'action et la sélectivité réelle d'un médicament par calcul avant même de synthétiser un seul flacon.",
                "unlock_2": "Réduit le taux d'échec de 90 % en découverte de médicaments — rendant les nouveaux traitements beaucoup plus rapides et accessibles.",
            },
            "es": {
                "unlock_1": "Predice la durabilidad y selectividad real de un fármaco antes de sintetizarlo en laboratorio.",
                "unlock_2": "Reduce drásticamente el 90% de fracaso en desarrollo farmacéutico, acelerando nuevos tratamientos.",
            },
            "zh": {
                "unlock_1": "在实验室合成之前即可通过计算精准预测药物在体内的滞留时间与选择性。",
                "unlock_2": "大幅降低新药研发高达90%的临床失败率，让救命药更快更便宜地惠及患者。",
            },
            "ar": {
                "unlock_1": "يتنبأ بمدة فاعلية الدواء وانتقائيته حاسوبياً قبل تصنيع عينة واحدة.",
                "unlock_2": "يخفض نسبة فشل اكتشاف الأدوية البالغة 90%، مما يسرّع وصول العلاجات للمرضى.",
            },
            "hi": {
                "unlock_1": "लैब संश्लेषण से पहले ही दवा की वास्तविक अवधि और सटीकता की भविष्यवाणी करता है।",
                "unlock_2": "दवा खोज की 90% विफलता दर को घटाकर जीवनरक्षक दवाओं को तेज और सस्ता बनाता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "docker_benchmark",
            "verifier_repo": "verifiers/pending/bio-0002-kinetics",
            "criteria": "Reproducible benchmark predicting log10(k_off) RMSE < 1.0 on held-out PDBbind / KineticDB complexes without scaffold leakage.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Structural Bio / Pharma sponsorship"},
        "sources": [{"label": "PDBbind & Binding Kinetics Open Datasets", "url": "https://www.pdbbind-plus.org.cn/"}],
        "agent_prompt_hint": "Train/evaluate a physics-informed residence-time predictor on time-split protein-ligand kinetic datasets and verify log10(k_off) RMSE without target leakage.",
    },
    {
        "id": "BIO-0003",
        "title": "Predicting Cryptic Druggable Pockets & Allosteric Pathways from Protein Sequence",
        "title_fr": "Prédiction des poches cryptiques et voies allostériques depuis la séquence protéique",
        "domain": "Life Sciences",
        "field": "Biology",
        "subfield": "Bioinformatics & Computational Biology",
        "scinet_subfield_id": "biology__bioinformatics-computational-biology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "paradigm",
        "statement": "Predict hidden 'cryptic' binding pockets that only open transiently during protein thermal motion, along with the long-range allosteric coupling paths linking them to active sites.",
        "statement_fr": "Prédire les poches de liaison « cryptiques » qui ne s'ouvrent que transitoirement lors de la dynamique thermique d'une protéine, ainsi que les voies allostériques qui les relient au site actif.",
        "plain_hook": {
            "en": "Many disease-causing proteins look completely smooth in static 3D pictures—like a locked vault with no keyhole. Yet as they breathe and vibrate, secret temporary pockets open up that drugs can grab onto.",
            "fr": "Beaucoup de protéines liées à des maladies paraissent lisses et impénétrables sur une image 3D figée. Pourtant, en vibrant, elles ouvrent brièvement des « poches secrètes » sur lesquelles un médicament peut s'accrocher.",
            "es": "Muchas proteínas parecen lisas en fotos estáticas, pero al vibrar abren bolsillos secretos temporales donde pueden acoplarse nuevos fármacos.",
            "zh": "许多致病蛋白在静态三维图中光滑得像没有锁孔的保险箱；但在热运动中会短暂张开隐藏的“隐匿口袋”，成为全新的成药切入点。",
            "ar": "تبدو بروتينات مرضية كثيرة ملساء تماماً في الصور الثابتة بلا موضع لارتباط الدواء، لكنها أثناء اهتزازها تفتح جيوباً مؤقتة سرية يمكن استهدافها علاجياً.",
            "hi": "कई रोगजनक प्रोटीन स्थिर 3D चित्र में बिल्कुल चिकने दिखते हैं, पर गति के दौरान उनमें छिपी हुई अस्थायी जेबें खुलती हैं जिन्हें नई दवाएँ निशाना बना सकती हैं।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Reveals hidden therapeutic entry points across thousands of previously 'undruggable' human proteins.",
                "unlock_2": "Opens entirely new classes of precision allosteric drugs with far fewer off-target side effects in oncology and autoimmune diseases.",
            },
            "fr": {
                "unlock_1": "Révèle des points d'entrée thérapeutiques cachés sur des milliers de protéines humaines jugées « inattaquables ».",
                "unlock_2": "Ouvre de nouvelles classes de médicaments allostériques ultra-sélectifs avec beaucoup moins d'effets secondaires en oncologie et maladies auto-immunes.",
            },
            "es": {
                "unlock_1": "Descubre puntos de entrada ocultos en miles de proteínas antes consideradas inabordables.",
                "unlock_2": "Impulsa fármacos alostéricos de alta precisión con muchos menos efectos secundarios.",
            },
            "zh": {
                "unlock_1": "在数千个曾被视为“不可成药”的人类蛋白上定位隐藏的变构药物靶点。",
                "unlock_2": "开启副作用更低、选择性更高的新一代变构精准药物。",
            },
            "ar": {
                "unlock_1": "يكشف نقاط ارتباط علاجية مخفية في آلاف البروتينات التي عُدّت غير قابلة للاستهداف.",
                "unlock_2": "يفتح جيلاً جديداً من الأدوية الدقيقة بآثار جانبية أقل بكثير.",
            },
            "hi": {
                "unlock_1": "हजारों 'अनड्रगेबल' मानव प्रोटीनों में छिपे हुए औषधीय लक्ष्य उजागर करता है।",
                "unlock_2": "कैंसर व ऑटोइम्यून रोगों में कम दुष्प्रभाव वाली सटीक दवाओं की नई श्रेणी खोलता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "docker_benchmark",
            "verifier_repo": "verifiers/pending/bio-0003-cryptic-pockets",
            "criteria": "ROC-AUC > 0.90 on held-out CryptoBench apo-to-holo cryptic pocket opening benchmark.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Computational Biology sponsorship"},
        "sources": [{"label": "CryptoBench — Cryptic Binding Site Benchmark", "url": "https://academic.oup.com/bioinformatics"}],
        "agent_prompt_hint": "Evaluate cryptic-pocket opening predictors on apo-structure test splits and submit reproducible ROC-AUC and residue-level F1 metrics.",
    },
    {
        "id": "BIO-0004",
        "title": "Atomic-Accuracy 3D RNA Tertiary Structure & Riboswitch Folding Prediction (< 2 Å RMSD)",
        "title_fr": "Prédiction atomique 3D du repliement de l'ARN et des riboswitchs (< 2 Å RMSD)",
        "domain": "Life Sciences",
        "field": "Biology",
        "subfield": "Bioinformatics & Computational Biology",
        "scinet_subfield_id": "biology__bioinformatics-computational-biology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "paradigm",
        "statement": "Achieve AlphaFold-level (< 2.0 Å all-atom RMSD) blind prediction of complex 3D RNA folds, pseudoknots, and ligand-triggered riboswitches despite orders of magnitude fewer experimental crystal structures than proteins.",
        "statement_fr": "Atteindre une précision atomique niveau AlphaFold (< 2,0 Å RMSD) sur la prédiction 3D à l'aveugle des ARN complexes, pseudo-nœuds et riboswitchs malgré beaucoup moins de structures expérimentales que pour les protéines.",
        "plain_hook": {
            "en": "We cracked protein folding with AlphaFold—but RNA (the molecule behind mRNA vaccines and gene regulation) is still an unsolved 3D origami puzzle because it's far more flexible and we have 100x less training data.",
            "fr": "On a craqué le repliement des protéines avec AlphaFold — mais l'ARN (au cœur des vaccins ARNm et de la régulation génétique) reste un origami 3D non résolu, bien plus souple et avec 100 fois moins de données.",
            "es": "AlphaFold resolvió proteínas, pero el ARN —clave en vacunas y regulación génica— sigue siendo un origami 3D sin resolver a precisión atómica.",
            "zh": "AlphaFold 攻克了蛋白质折叠，但主导基因调控与 mRNA 疫苗的 RNA 更加柔韧且实验结构数据少百倍，仍是未解的三维折纸难题。",
            "ar": "نجح AlphaFold مع البروتينات، لكن الحمض النووي الريبي RNA أكثر مرونة وبياناته أقل بمئة مرة، ولا يزال لغزاً ثلاثي الأبعاد مفتوحاً.",
            "hi": "AlphaFold ने प्रोटीन फोल्डिंग सुलझा ली, लेकिन mRNA वैक्सीन और जीन नियंत्रण के केंद्र में मौजूद RNA का 3D फोल्डिंग आज भी अनसुलझी पहेली है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Unlocks AlphaFold-grade 3D structural design for RNA therapeutics, ribozymes, and CRISPR guide architectures.",
                "unlock_2": "Enables small-molecule drugs that directly target viral and disease-driving RNAs—expanding medicine beyond proteins to the entire transcriptome.",
            },
            "fr": {
                "unlock_1": "Débloque la conception structurale 3D de précision pour les thérapies à ARN, ribozymes et guides CRISPR.",
                "unlock_2": "Permet de concevoir des médicaments ciblant directement les ARN viraux et pathologiques, élargissant la médecine au-delà des seules protéines.",
            },
            "es": {
                "unlock_1": "Habilita el diseño 3D de precisión para terapias de ARN y guías CRISPR.",
                "unlock_2": "Permite fármacos dirigidos directamente a ARN virales y patológicos.",
            },
            "zh": {
                "unlock_1": "为 RNA 药物、核酶与 CRISPR 引导架构解锁 AlphaFold 级的三维结构设计能力。",
                "unlock_2": "让小分子药物直接靶向病毒与致病 RNA，将医学版图从蛋白质扩展至整个转录组。",
            },
            "ar": {
                "unlock_1": "يمكّن التصميم البنيوي ثلاثي الأبعاد بدقة ذرية لعلاجات RNA وأنظمة CRISPR.",
                "unlock_2": "يسمح بتطوير أدوية تستهدف مباشرة RNA الفيروسات والأمراض.",
            },
            "hi": {
                "unlock_1": "RNA थेरेपी और CRISPR डिज़ाइन के लिए परमाणु-स्तर की 3D भविष्यवाणी खोलता है।",
                "unlock_2": "वायरल और रोगजनक RNA को सीधे निशाना बनाने वाली नई दवाओं को संभव बनाता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "docker_benchmark",
            "verifier_repo": "verifiers/pending/bio-0004-rna-3d",
            "criteria": "Median all-atom RMSD < 2.0 Å and lDDT > 0.85 on blind CASP-RNA / RNA-Puzzles targets.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for RNA Therapeutics sponsorship"},
        "sources": [{"label": "CASP16 / RNA-Puzzles Open Structural Benchmarks", "url": "https://www.rnapuzzles.org/"}],
        "agent_prompt_hint": "Benchmark physics-informed RNA 3D folding models on blind RNA-Puzzles targets and report all-atom RMSD and lDDT reproducibly.",
    },
    {
        "id": "BIO-0005",
        "title": "De Novo Design of Artificial Enzymes Matching Natural Catalytic Efficiency (k_cat / K_M)",
        "title_fr": "Conception de novo d'enzymes artificielles égalant la vitesse catalytique naturelle",
        "domain": "Life Sciences",
        "field": "Biomedical Sciences",
        "subfield": "Biochemistry",
        "scinet_subfield_id": "biomedical-sciences__biochemistry",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Design novel protein catalysts completely from scratch for non-natural industrial reactions (e.g. plastic depolymerization, CO₂ reduction) achieving natural enzyme turnover efficiencies (k_cat/K_M >= 10^6 M^-1 s^-1) without extensive directed evolution.",
        "statement_fr": "Concevoir entièrement de novo des enzymes catalytiques pour des réactions industrielles non naturelles (recyclage des plastiques, réduction du CO₂) atteignant l'efficacité naturelle (k_cat/K_M >= 10^6 M^-1 s^-1) sans longue évolution dirigée.",
        "plain_hook": {
            "en": "Nature's enzymes run chemical reactions millions of times faster at room temperature without toxic solvents. AI can now design pretty protein shapes—but making brand-new artificial enzymes that actually match nature's raw speed is still unsolved.",
            "fr": "Les enzymes naturelles réalisent des réactions chimiques des millions de fois plus vite à température ambiante, sans solvants toxiques. L'IA sait déjà dessiner de belles protéines, mais concevoir de zéro des enzymes aussi rapides que la nature reste un défi ouvert.",
            "es": "Las enzimas naturales aceleran reacciones millones de veces a temperatura ambiente. Diseñar enzimas artificiales desde cero con esa misma velocidad sigue sin resolverse.",
            "zh": "自然界的酶能在常温下无毒高效地把化学反应提速数百万倍。AI 已能设计出漂亮的蛋白质骨架，但从零设计出催化速率匹敌天然酶的人工酶仍未攻克。",
            "ar": "تُسرّع الإنزيمات الطبيعية التفاعلات ملايين المرات في حرارة الغرفة بلا مذيبات سامة. تصميم إنزيمات صناعية من الصفر بنفس هذه الكفاءة لا يزال تحدياً مفتوحاً.",
            "hi": "प्राकृतिक एंजाइम कमरे के तापमान पर रासायनिक प्रतिक्रियाओं को लाखों गुना तेज करते हैं। शून्य से उसी गति वाले कृत्रिम एंजाइम डिज़ाइन करना अभी भी अनसुलझा है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Turns biological catalysis into programmable precision manufacturing for arbitrary chemical reactions.",
                "unlock_2": "Enables closed-loop plastic recycling, room-temperature carbon capture, and green synthesis of medicines and fuels with near-zero pollution.",
            },
            "fr": {
                "unlock_1": "Transforme la catalyse biologique en outil de fabrication programmable pour n'importe quelle réaction chimique.",
                "unlock_2": "Débloque le recyclage infini des plastiques, la capture enzymatique du CO₂ et une chimie verte sans pollution.",
            },
            "es": {
                "unlock_1": "Convierte la catálisis biológica en manufactura programable para reacciones arbitrarias.",
                "unlock_2": "Habilita reciclaje enzimático total de plásticos, captura de CO₂ y síntesis verde de medicinas.",
            },
            "zh": {
                "unlock_1": "将生物催化升级为面向任意化学反应的可编程精准制造平台。",
                "unlock_2": "解锁闭环塑料降解回收、常温酶法固碳以及近零污染的绿色制药与燃料合成。",
            },
            "ar": {
                "unlock_1": "يحول التحفيز الحيوي إلى تصنيع مبرمج دقيق لأي تفاعل كيميائي.",
                "unlock_2": "يمكّن إعادة تدوير البلاستيك بالكامل والتقاط الكربون وتصنيع الأدوية بلا تلوث.",
            },
            "hi": {
                "unlock_1": "किसी भी रासायनिक अभिक्रिया के लिए जैविक उत्प्रेरण को प्रोग्रामेबल बनाता है।",
                "unlock_2": "प्लास्टिक रीसाइक्लिंग, कार्बन कैप्चर और प्रदूषण-मुक्त हरित दवा निर्माण को संभव बनाता है।",
            },
        },
        "verification": {
            "tier": "tier3_hybrid_lab",
            "adapter": "protocol_peer_review",
            "verifier_repo": "verifiers/pending/bio-0005-denovo-enzymes",
            "criteria": "Stage 1: QM/MM transition-state stabilization + folding stability; Stage 2: Experimental kinetic assay confirming k_cat/K_M.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Synthetic Biology & Climate sponsorship"},
        "sources": [{"label": "De Novo Enzyme Design Frontiers (Nature / Baker Lab)", "url": "https://www.nature.com/"}],
        "agent_prompt_hint": "Couple generative backbone design with QM/MM transition-state pre-organization scoring to propose high-k_cat enzyme candidates and assay protocols.",
    },
    {
        "id": "BIO-0006",
        "title": "Predicting Amyloid Fibril Polymorphism & Misfolding Cascades in Neurodegeneration",
        "title_fr": "Prédiction du polymorphisme des fibrilles amyloïdes et cascades de mauvais repliement",
        "domain": "Life Sciences",
        "field": "Biomedical Sciences",
        "subfield": "Biochemistry",
        "scinet_subfield_id": "biomedical-sciences__biochemistry",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "civilization",
        "statement": "Predict which specific toxic amyloid fibril polymorph (tau, α-synuclein, Aβ42) forms under cellular conditions and model seeding/aggregation kinetics accurately enough to design polymorph-selective aggregation blockers.",
        "statement_fr": "Prédire quel polymorphe précis de fibrille amyloïde (tau, α-synucléine, Aβ42) se forme en contexte cellulaire et modéliser la cinétique d'agrégation pour concevoir des bloqueurs sélectifs.",
        "plain_hook": {
            "en": "Alzheimer's, Parkinson's, and ALS all happen when normal brain proteins fold into the wrong shape and trigger a domino chain reaction of toxic clumps. Predicting exactly how that misfolding cascade begins is key to stopping it early.",
            "fr": "Alzheimer, Parkinson et Charcot surviennent quand des protéines cérébrales normales se replient mal et déclenchent une réaction en chaîne toxique. Prédire ce basculement exact est la clé pour le stopper avant les lésions.",
            "es": "El Alzheimer y el Parkinson ocurren cuando proteínas cerebrales se pliegan mal en cadena. Predecir el polimorfo exacto es clave para detener la cascada.",
            "zh": "阿尔茨海默病与帕金森病均源于大脑蛋白发生错误折叠并引发多米诺骨牌式有毒聚集。精准预测不同纤维多态性与成核路径，是及早阻断神经退行性疾病的关键。",
            "ar": "تحدث أمراض ألزهايمر وباركنسون عندما تنطوي بروتينات الدماغ بشكل خاطئ وتطلق تفاعلاً متسلسلاً ساماً. التنبؤ الدقيق بهذا الانطواء الخاطئ مفتاح لإيقافه مبكراً.",
            "hi": "अल्ज़ाइमर और पार्किंसंस तब होते हैं जब मस्तिष्क के सामान्य प्रोटीन गलत तरीके से मुड़कर विषैले गुच्छे बनाते हैं। इस श्रृंखला की सटीक भविष्यवाणी इसे शुरुआती चरण में रोकने की कुंजी है।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Explains why the same protein causes different neurodegenerative diseases depending on its exact misfolded fibril strain.",
                "unlock_2": "Enables early preventive therapeutics and diagnostic biomarkers capable of halting Alzheimer's and Parkinson's before irreversible neuron loss.",
            },
            "fr": {
                "unlock_1": "Explique pourquoi une même protéine déclenche différentes maladies neurodégénératives selon la souche exacte de fibrille.",
                "unlock_2": "Permet des traitements préventifs précoces et biomarqueurs capables de stopper Alzheimer et Parkinson avant la perte irréversible de neurones.",
            },
            "es": {
                "unlock_1": "Explica cómo una misma proteína origina distintas enfermedades según su cepa fibrilar.",
                "unlock_2": "Habilita terapias preventivas capaces de frenar Alzheimer y Parkinson antes del daño neuronal.",
            },
            "zh": {
                "unlock_1": "阐明同一种蛋白如何因不同纤维构象株系诱发截然不同的神经退行性疾病。",
                "unlock_2": "催生能在神经元不可逆受损前阻断阿尔茨海默病与帕金森病的早期疗法与诊断标志物。",
            },
            "ar": {
                "unlock_1": "يفسر كيف يسبب البروتين نفسه أمراضاً عصبية مختلفة حسب شكل اللييفة المختلة.",
                "unlock_2": "يمكّن علاجات وقائية مبكرة توقف ألزهايمر وباركنسون قبل تلف الخلايا العصبية.",
            },
            "hi": {
                "unlock_1": "समझाता है कि एक ही प्रोटीन अलग-अलग गलत संरचनाओं से अलग न्यूरोडीजेनेरेटिव रोग क्यों पैदा करता है।",
                "unlock_2": "स्थायी न्यूरॉन क्षति से पहले ही अल्ज़ाइमर और पार्किंसंस को रोकने वाली दवाएँ संभव बनाता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "docker_benchmark",
            "verifier_repo": "verifiers/pending/bio-0006-amyloid",
            "criteria": "Reproducible polymorph structure & aggregation-rate prediction benchmarked against Amyloid Atlas cryo-EM structures.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Neurodegeneration Research sponsorship"},
        "sources": [{"label": "Amyloid Atlas — Cryo-EM Fibril Structure Database", "url": "https://people.mbi.ucla.edu/sawaya/amyloidatlas/"}],
        "agent_prompt_hint": "Benchmark misfolding/polymorph classifiers against Amyloid Atlas cryo-EM folds and quantify strain-discrimination accuracy.",
    },
    {
        "id": "BIO-0007",
        "title": "Transmembrane Multi-Protein Complex Folding & Conformational Gating in Lipid Bilayers",
        "title_fr": "Repliement des complexes transmembranaires et ouverture de canaux dans les bicouches lipidiques",
        "domain": "Life Sciences",
        "field": "Biology",
        "subfield": "Bioinformatics & Computational Biology",
        "scinet_subfield_id": "biology__bioinformatics-computational-biology",
        "status": "open",
        "spec_audit": "verified_spec",
        "source_type": "curated_flagship",
        "impact_rank": "paradigm",
        "statement": "Predict open, closed, and inactivated conformational states of large transmembrane ion channels and GPCR complexes inside realistic heterogeneous lipid membranes under physiological voltage gradients.",
        "statement_fr": "Prédire les états ouverts, fermés et inactivés des grands canaux ioniques transmembranaires et complexes GPCR dans une membrane lipidique hétérogène réaliste sous gradient de potentiel physiologique.",
        "plain_hook": {
            "en": "Over 60% of all modern medicines target microscopic molecular gates embedded in cell walls—yet current folding AI largely ignores the oily membrane and electrical voltage that actually flip those gates open and shut.",
            "fr": "Plus de 60 % des médicaments actuels ciblent des « portes moléculaires » logées dans la membrane des cellules — mais les IA de repliement actuelles ignorent encore largement la membrane lipidique et la tension électrique qui commandent leur ouverture.",
            "es": "Más del 60% de los medicamentos actúan sobre canales en la membrana celular, pero las IA actuales ignoran la membrana y el voltaje que los abre y cierra.",
            "zh": "超过60%的现代药物靶向镶嵌在细胞膜上的分子门控通道——但现有折叠AI大多忽略了真正驱动开关的脂质膜环境与跨膜电压。",
            "ar": "يستهدف أكثر من 60% من الأدوية الحديثة بوابات جزيئية داخل غشاء الخلية، لكن نماذج الذكاء الاصطناعي الحالية تتجاهل إلى حد كبير الغشاء والجهد الكهربائي الذي يفتحها ويغلقها.",
            "hi": "60% से अधिक आधुनिक दवाएँ कोशिका झिल्ली में लगे सूक्ष्म आणविक द्वारों को निशाना बनाती हैं—पर आज के AI मॉडल उस झिल्ली और वोल्टेज को नजरअंदाज करते हैं जो इन्हें खोलते-बंद करते हैं।",
        },
        "impact_cascade": {
            "en": {
                "unlock_1": "Predicts exact state-dependent drug binding across ion channels and GPCRs—the backbone of cardiology, neurology, and pain medicine.",
                "unlock_2": "Enables non-addictive precision painkillers, safer heart-rhythm drugs, and next-generation neurological therapeutics.",
            },
            "fr": {
                "unlock_1": "Prédit la liaison état-dépendante des médicaments sur les canaux ioniques et GPCR, piliers de la cardiologie, neurologie et antidouleur.",
                "unlock_2": "Ouvre la voie à des antidouleurs précis non addictifs et à des médicaments cardiaques et neurologiques beaucoup plus sûrs.",
            },
            "es": {
                "unlock_1": "Predice con precisión cómo se unen fármacos a canales iónicos y GPCR según su estado.",
                "unlock_2": "Habilita analgésicos no adictivos y tratamientos cardíacos y neurológicos mucho más seguros.",
            },
            "zh": {
                "unlock_1": "精准预测离子通道与 GPCR 在不同开关状态下的药物结合机制。",
                "unlock_2": "推动非成瘾精准镇痛药、更安全的心律失常药与下一代神经药物研发。",
            },
            "ar": {
                "unlock_1": "يتنبأ بدقة بارتباط الأدوية بالقنوات الأيونية ومستقبلات GPCR وفق حالتها المفتوحة أو المغلقة.",
                "unlock_2": "يمكّن مسكنات ألم غير مسببة للإدمان وأدوية قلبية وعصبية أكثر أماناً.",
            },
            "hi": {
                "unlock_1": "आयन चैनलों और GPCR की खुली-बंद अवस्थाओं में दवा जुड़ाव की सटीक भविष्यवाणी करता है।",
                "unlock_2": "नशा-मुक्त दर्द निवारक और अधिक सुरक्षित हृदय व न्यूरोलॉजी दवाओं का विकास संभव बनाता है।",
            },
        },
        "verification": {
            "tier": "tier2_simulation",
            "adapter": "docker_benchmark",
            "verifier_repo": "verifiers/pending/bio-0007-membrane-gating",
            "criteria": "State-specific TM-score > 0.90 across paired open/closed cryo-EM structures from OPM / MemProtMD.",
            "compute_runs_on": "contributor_local",
        },
        "bounty": {"amount_usd": 0, "sponsor": "Open for Membrane Biology & Pharma sponsorship"},
        "sources": [{"label": "MemProtMD & OPM Membrane Protein Databases", "url": "https://memprotmd.bioch.ox.ac.uk/"}],
        "agent_prompt_hint": "Evaluate membrane-aware multi-state folding models on paired open/closed GPCR and ion-channel structures from MemProtMD.",
    },
]


def fetch_protein_openalex(existing_titles: set[str]) -> list[dict[str, Any]]:
    url = (
        "https://api.openalex.org/works?"
        + urllib.parse.urlencode(
            {
                "filter": 'title.search:"protein folding"|"protein structure prediction"|"protein design",publication_year:>2018,type:article|review',
                "sort": "cited_by_count:desc",
                "per-page": "60",
                "page": "1",
                "select": "id,doi,display_name,publication_year,cited_by_count",
            }
        )
    )
    req = urllib.request.Request(url, headers={"User-Agent": "UnsolvedScienceBot/0.4"})
    out: list[dict[str, Any]] = []
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            data = json.loads(r.read().decode("utf-8"))
        idx = 0
        for w in data.get("results", []):
            title = (w.get("display_name") or "").strip()
            norm = re.sub(r"[^a-z0-9]+", "", title.lower())[:85]
            if len(title) < 20 or norm in existing_titles:
                continue
            existing_titles.add(norm)
            idx += 1
            year = w.get("publication_year") or ""
            cites = w.get("cited_by_count") or 0
            doi = w.get("doi") or w.get("id")
            pid = f"PROT-{40000 + idx}"
            out.append(
                {
                    "id": pid,
                    "title": title,
                    "domain": "Life Sciences",
                    "field": "Biology",
                    "subfield": "Bioinformatics & Computational Biology",
                    "scinet_subfield_id": "biology__bioinformatics-computational-biology",
                    "status": "open",
                    "spec_audit": "community_audit_needed",
                    "source_type": "openalex_literature",
                    "publication_year": year,
                    "cited_by_count": cites,
                    "statement": (
                        f"Protein folding & structural biology frontier ({year}, {cites:,} citations) in "
                        f"Biology › Bioinformatics & Computational Biology. Ready for reproducible benchmarking on PDB/CASP/PED."
                    ),
                    "verification": {
                        "tier": "tier2_simulation",
                        "adapter": "docker_benchmark",
                        "verifier_repo": f"verifiers/pending/{pid.lower()}",
                        "criteria": "Reproducible structural accuracy or ensemble benchmark (RMSD/lDDT/NMR) outperforming baseline on blind PDB/CASP split.",
                        "compute_runs_on": "contributor_local",
                    },
                    "bounty": {"amount_usd": 0, "sponsor": "Open for Structural Biology sponsorship"},
                    "sources": [{"label": f"OpenAlex / DOI ({year}, {cites:,} citations)", "url": doi}],
                    "agent_prompt_hint": f"Read source paper ({doi}) for {pid} (Protein Folding), formalize a blind structural benchmark test, run locally, and open a PR.",
                }
            )
    except Exception as exc:
        print("OpenAlex protein fetch note:", exc)
    print(f"Fetched +{len(out)} real Protein Folding / Structural Biology challenges from OpenAlex")
    return out


def main() -> None:
    # 1. Mettre à jour seed/curated_problems.json et flagship.json
    seed = json.loads(SEED_PATH.read_text(encoding="utf-8"))
    flagship_path = SHARDS_DIR / "flagship.json"
    flagship = json.loads(flagship_path.read_text(encoding="utf-8"))

    existing_seed_ids = {p["id"] for p in seed}
    for p in NEW_CURATED:
        if p["id"] not in existing_seed_ids:
            seed.append(p)
            flagship.append(p)

    SEED_PATH.write_text(json.dumps(seed, indent=2, ensure_ascii=False), encoding="utf-8")
    flagship_path.write_text(json.dumps(flagship, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")

    # 2. Mettre à jour les shards physical-sciences.json & life-sciences.json
    phys_path = SHARDS_DIR / "physical-sciences.json"
    life_path = SHARDS_DIR / "life-sciences.json"
    phys = json.loads(phys_path.read_text(encoding="utf-8"))
    life = json.loads(life_path.read_text(encoding="utf-8"))

    existing_ids = {p["id"] for p in phys} | {p["id"] for p in life}
    existing_titles = {re.sub(r"[^a-z0-9]+", "", p["title"].lower())[:85] for p in phys + life}

    for p in NEW_CURATED:
        if p["id"] in existing_ids:
            continue
        if p["domain"] == "Physical Sciences":
            phys.append(p)
        elif p["domain"] == "Life Sciences":
            life.append(p)
        existing_ids.add(p["id"])
        existing_titles.add(re.sub(r"[^a-z0-9]+", "", p["title"].lower())[:85])

    oa_prot = fetch_protein_openalex(existing_titles)
    life.extend(oa_prot)

    phys_path.write_text(json.dumps(phys, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
    life_path.write_text(json.dumps(life, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")

    # 3. Recalculer le manifeste global
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    total = 0
    by_domain: dict[str, int] = {}
    by_tier: collections.Counter[str] = collections.Counter()
    by_source: collections.Counter[str] = collections.Counter()
    subfields_set = set()
    fields_set = set()
    for shard in manifest["shards"]:
        spath = WEB_DIR / shard["path"].lstrip("./")
        items = json.loads(spath.read_text(encoding="utf-8"))
        shard["count"] = len(items)
        shard["bytes"] = spath.stat().st_size
        by_domain[shard["domain"]] = len(items)
        total += len(items)
        for p in items:
            by_tier[p["verification"]["tier"]] += 1
            by_source[p.get("source_type", "unknown")] += 1
            subfields_set.add(p["scinet_subfield_id"])
            fields_set.add((p["domain"], p["field"]))

    manifest["total_problems"] = total
    manifest["fields_covered"] = len(fields_set)
    manifest["subfields_covered"] = len(subfields_set)
    manifest["by_domain"] = by_domain
    manifest["by_tier"] = dict(by_tier)
    manifest["by_source"] = dict(by_source)
    MANIFEST_PATH.write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"Updated catalog: {total:,} total problems (flagship={len(flagship)}, phys={len(phys)}, life={len(life)})")


if __name__ == "__main__":
    main()
