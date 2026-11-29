#!/usr/bin/env python3
"""
Enrichit le catalogue Unsolved avec :
1. Une double lecture sur les 2 772 problèmes :
   - "Simple / Pour tous" : explication vivante, accessible et excitante pour le grand public
   - "Technique / Chercheurs & Agents" : énoncé rigoureux + métriques + vérificateur
2. Support complet des 6 langues les plus parlées : EN, FR, ES, ZH, AR, HI
   (stocké de manière compacte dans web/data/field_narratives.json pour garder un chargement instantané).
3. Enrichissement sur mesure des 9 problèmes phares en 6 langues dans problems.json.
"""

from __future__ import annotations

import json
import pathlib
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROBLEMS_PATH = ROOT / "web" / "data" / "problems.json"
SEED_PATH = ROOT / "seed" / "curated_problems.json"
NARRATIVES_PATH = ROOT / "web" / "data" / "field_narratives.json"

# Récits "Pour tous" + Cascades d'Impact (6 langues : en, fr, es, zh, ar, hi) par grand domaine & champs clés
DOMAIN_TEMPLATES: dict[str, dict[str, dict[str, str]]] = {
    "Physical Sciences": {
        "en": {
            "plain_hook": "Think of {subfield} as the rulebook of matter and energy. Right now, a critical page of that rulebook is still blank—solving this mystery turns guesswork into precision engineering.",
            "unlock_1": "Gives physicists, chemists, and engineers exact predictive control over matter, energy, and materials in {subfield}.",
            "unlock_2": "Sparks entire new hardware eras—from ultra-fast quantum machines and clean fusion energy to next-generation batteries and deep-space propulsion.",
        },
        "fr": {
            "plain_hook": "Imagine {subfield} comme le mode d'emploi secret de la matière et de l'énergie. Aujourd'hui, une page entière manque encore — résoudre cette énigme transforme le tâtonnement en ingénierie de précision.",
            "unlock_1": "Donne aux physiciens, chimistes et ingénieurs un contrôle prédictif exact sur la matière, l'énergie et les matériaux en {subfield}.",
            "unlock_2": "Déclenche des révolutions matérielles entières : processeurs quantiques, énergie propre, batteries nouvelle génération et technologies spatiales.",
        },
        "es": {
            "plain_hook": "Piensa en {subfield} como el manual secreto de la materia y la energía. Hoy falta una página clave: resolver este misterio convierte el ensayo y error en ingeniería de precisión.",
            "unlock_1": "Otorga control predictivo exacto sobre la materia, la energía y los materiales en {subfield}.",
            "unlock_2": "Impulsa nuevas eras tecnológicas: computación cuántica, energía limpia, baterías avanzadas y exploración espacial.",
        },
        "zh": {
            "plain_hook": "把{subfield}想象成物质与能量的底层说明书。现在其中最关键的一页仍是空白——解开这个谜题，将把试错变成精确工程。",
            "unlock_1": "让物理学家、化学家与工程师在{subfield}中获得对物质、能量与材料的精确预测与控制能力。",
            "unlock_2": "催生全新硬件时代——从容错量子计算、清洁聚变能源到新一代固态电池与深空推进技术。",
        },
        "ar": {
            "plain_hook": "تخيّل أن {subfield} هو دليل التشغيل الخفي للمادة والطاقة. اليوم لا تزال صفحة أساسية منه فارغة — وحل هذا اللغز يحوّل التخمين إلى هندسة دقيقة.",
            "unlock_1": "يمنح الفيزيائيين والكيميائيين والمهندسين قدرة تنبؤ وتحكم دقيقة بالمادة والطاقة والمواد في {subfield}.",
            "unlock_2": "يفتح عصوراً تقنية جديدة بالكامل: من الحوسبة الكمية والطاقة النظيفة إلى بطاريات الجيل القادم واستكشاف الفضاء.",
        },
        "hi": {
            "plain_hook": "{subfield} को पदार्थ और ऊर्जा की मूल नियमावली समझिए। आज इसका एक अहम पन्ना खाली है—इस रहस्य को सुलझाना अनुमान को सटीक इंजीनियरिंग में बदल देता है।",
            "unlock_1": "भौतिकविदों, रसायनज्ञों और इंजीनियरों को {subfield} में पदार्थ, ऊर्जा और सामग्री पर सटीक नियंत्रण देता है।",
            "unlock_2": "क्वांटम कंप्यूटर, स्वच्छ ऊर्जा, अगली पीढ़ी की बैटरी और अंतरिक्ष तकनीक जैसे नए युग की शुरुआत करता है।",
        },
    },
    "Life Sciences": {
        "en": {
            "plain_hook": "Living cells run software billions of years older than our computers—and in {subfield}, we still can't read a crucial part of the code. Cracking it lets us work with biology instead of fighting blind.",
            "unlock_1": "Turns biological complexity in {subfield} into clear, quantitative rules that scientists and AI can reliably design with.",
            "unlock_2": "Unlocks targeted cures for untreatable diseases, programmable bio-manufacturing, climate-resilient crops, and longer healthy human lifespans.",
        },
        "fr": {
            "plain_hook": "Nos cellules exécutent un programme vieux de milliards d'années — et en {subfield}, une partie clé du code nous échappe encore. Le décrypter, c'est enfin collaborer avec le vivant au lieu d'avancer à l'aveugle.",
            "unlock_1": "Transforme la complexité du vivant en {subfield} en lois quantitatives claires avec lesquelles chercheurs et IA peuvent concevoir.",
            "unlock_2": "Ouvre la voie à des thérapies ciblées contre des maladies incurables, à la bio-fabrication programmable, à des cultures résilientes et à une vie plus longue en bonne santé.",
        },
        "es": {
            "plain_hook": "Las células vivas ejecutan un código de miles de millones de años, y en {subfield} aún hay una parte clave sin descifrar. Resolverlo nos permite diseñar con la biología en lugar de avanzar a ciegas.",
            "unlock_1": "Convierte la complejidad biológica en {subfield} en reglas cuantitativas claras para científicos e IA.",
            "unlock_2": "Desbloquea terapias contra enfermedades hoy incurables, biofabricación programable y cultivos resistentes al clima.",
        },
        "zh": {
            "plain_hook": "生命细胞运行着比计算机古老数十亿年的代码，而在{subfield}中，关键一段仍未读懂。破解它，意味着我们不再盲目试错，而是真正与生命系统协同设计。",
            "unlock_1": "将{subfield}中高度复杂的生命现象转化为可量化、可预测、可设计的科学规律。",
            "unlock_2": "解锁攻克疑难疾病的新疗法、可编程生物制造、抗逆作物以及更长久的人类健康寿命。",
        },
        "ar": {
            "plain_hook": "تُشغّل الخلايا الحية شيفرة أقدم بمليارات السنين من حواسيبنا، وفي {subfield} لا يزال جزء حاسم منها غامضاً. فك هذا اللغز يجعلنا نصمم مع الطبيعة بدل التقدم في الظلام.",
            "unlock_1": "يحوّل التعقيد البيولوجي في {subfield} إلى قواعد كمية واضحة يمكن للعلماء والذكاء الاصطناعي التصميم انطلاقاً منها.",
            "unlock_2": "يفتح الباب لعلاجات دقيقة لأمراض مستعصية، وتصنيع حيوي مبرمج، ومحاصيل مقاومة للمناخ، وحياة صحية أطول.",
        },
        "hi": {
            "plain_hook": "जीवित कोशिकाएँ अरबों साल पुराना कोड चलाती हैं, और {subfield} में इसका एक बड़ा हिस्सा अभी भी अनसुलझा है। इसे समझना हमें अंधेरे में तीर चलाने के बजाय जीवविज्ञान के साथ सटीक निर्माण करने देता है।",
            "unlock_1": "{subfield} की जैविक जटिलता को स्पष्ट, मात्रात्मक नियमों में बदलता है जिन पर वैज्ञानिक और AI काम कर सकें।",
            "unlock_2": "लाइलाज बीमारियों की सटीक दवाओं, प्रोग्रामेबल बायो-निर्माण और जलवायु-सहिष्णु फसलों का रास्ता खोलता है।",
        },
    },
    "Health Sciences": {
        "en": {
            "plain_hook": "Every day, doctors make life-or-death calls with incomplete signals. This open frontier in {subfield} is one of the blind spots standing between today's medicine and truly predictive, personalized care.",
            "unlock_1": "Gives clinicians and health systems earlier warnings, sharper diagnostics, and higher-confidence treatment decisions in {subfield}.",
            "unlock_2": "Saves millions of lives, cuts hospital errors and side effects, and brings world-class preventive medicine to communities everywhere.",
        },
        "fr": {
            "plain_hook": "Chaque jour, les médecins prennent des décisions vitales avec des signaux incomplets. Ce problème ouvert en {subfield} est l'un des angles morts qui séparent la médecine actuelle de soins vraiment prédictifs et personnalisés.",
            "unlock_1": "Donne aux médecins et systèmes de santé des alertes plus précoces, des diagnostics plus fiables et des traitements mieux ciblés en {subfield}.",
            "unlock_2": "Sauve des millions de vies, réduit les erreurs médicales et rend la médecine préventive de pointe accessible partout dans le monde.",
        },
        "es": {
            "plain_hook": "Cada día los médicos toman decisiones vitales con información incompleta. Este reto en {subfield} es uno de los puntos ciegos entre la medicina actual y una atención realmente predictiva y personalizada.",
            "unlock_1": "Ofrece alertas tempranas, diagnósticos más precisos y tratamientos más seguros en {subfield}.",
            "unlock_2": "Salva millones de vidas, reduce efectos adversos y acerca la medicina de precisión a todo el mundo.",
        },
        "zh": {
            "plain_hook": "每天医生都在信息不完整的情况下做出关乎生死的决定。{subfield}中的这一未解难题，正是阻挡现代医学迈向精准预测与个性化治疗的关键盲区之一。",
            "unlock_1": "为临床医生与公共卫生系统在{subfield}中提供更早预警、更准诊断与更可靠的治疗决策。",
            "unlock_2": "挽救数百万生命、减少误诊与副作用，让世界级预防医学惠及全球更多人群。",
        },
        "ar": {
            "plain_hook": "كل يوم يتخذ الأطباء قرارات مصيرية بمعلومات ناقصة. هذا التحدي المفتوح في {subfield} هو إحدى النقاط العمياء بين طب اليوم والطب التنبؤي الشخصي الحقيقي.",
            "unlock_1": "يمنح الأطباء والأنظمة الصحية إنذاراً مبكراً وتشخيصاً أدق وخيارات علاج أكثر أماناً في {subfield}.",
            "unlock_2": "ينقذ ملايين الأرواح ويقلل الأخطاء الطبية ويجعل الطب الوقائي المتقدم متاحاً للجميع.",
        },
        "hi": {
            "plain_hook": "हर दिन डॉक्टर अधूरी जानकारी के साथ जीवन-मरण के फैसले लेते हैं। {subfield} की यह खुली चुनौती आज की चिकित्सा और सटीक, व्यक्तिगत देखभाल के बीच की बड़ी बाधा है।",
            "unlock_1": "{subfield} में डॉक्टरों और स्वास्थ्य प्रणालियों को तेज चेतावनी, सटीक निदान और सुरक्षित उपचार निर्णय देता है।",
            "unlock_2": "लाखों जानें बचाता है, दुष्प्रभाव घटाता है और विश्वस्तरीय निवारक स्वास्थ्य सेवा को हर समुदाय तक पहुँचाता है।",
        },
    },
    "Formal Sciences": {
        "en": {
            "plain_hook": "This is pure logic at its sharpest edge: a question in {subfield} with a 100% objective right-or-wrong answer that no human or machine has cracked yet.",
            "unlock_1": "Establishes an eternal, machine-verified theorem or algorithmic breakthrough in {subfield} that can never be undone.",
            "unlock_2": "Compounds across every computer on Earth—powering faster AI, unbreakable cryptography, error-free software, and deeper laws of physics.",
        },
        "fr": {
            "plain_hook": "C'est de la logique pure à son plus haut niveau : une question en {subfield} dont la réponse est objectivement vérifiable à 100 %, mais qu'aucun humain ni aucune machine n'a encore craquée.",
            "unlock_1": "Établit un théorème définitif vérifié par machine ou une percée algorithmique majeure en {subfield}.",
            "unlock_2": "Se multiplie sur tous les ordinateurs de la planète : IA plus rapide, cryptographie incassable, logiciels sans faille et nouveaux outils pour la physique.",
        },
        "es": {
            "plain_hook": "Lógica pura en su frontera más exigente: una pregunta en {subfield} con verificación objetiva al 100% que ni humanos ni máquinas han resuelto todavía.",
            "unlock_1": "Establece un teorema eterno verificable por máquina o un salto algorítmico en {subfield}.",
            "unlock_2": "Se multiplica en cada computadora del planeta: IA más veloz, criptografía sólida y software sin fallos.",
        },
        "zh": {
            "plain_hook": "这是纯粹逻辑最锋利的前沿：{subfield}中一个存在100%客观对错答案的难题，至今尚未被任何人类或机器攻破。",
            "unlock_1": "在{subfield}中确立一条永恒且可由机器验证的定理或核心算法突破。",
            "unlock_2": "其收益会叠加到全球每一台计算机——推动更快的AI、更强的密码学、零缺陷软件与更深层的物理理论。",
        },
        "ar": {
            "plain_hook": "هنا المنطق الخالص في أقصى حدوده: مسألة في {subfield} لها إجابة موضوعية قابلة للتحقق 100%، لم ينجح أي إنسان أو آلة في حلها بعد.",
            "unlock_1": "يثبت مبرهنة دائمة قابلة للتحقق الآلي أو اختراقاً خوارزمياً حاسماً في {subfield}.",
            "unlock_2": "يتضاعف أثره في كل حاسوب على وجه الأرض: ذكاء اصطناعي أسرع، تشفير أقوى، وبرمجيات خالية من الأخطاء.",
        },
        "hi": {
            "plain_hook": "यह शुद्ध तर्क की सबसे तीखी सीमा है: {subfield} का एक ऐसा सवाल जिसका 100% सटीक उत्तर संभव है, लेकिन अब तक न कोई इंसान न कोई मशीन इसे हल कर पाई है।",
            "unlock_1": "{subfield} में मशीन-सत्यापित स्थायी प्रमेय या क्रांतिकारी एल्गोरिदम स्थापित करता है।",
            "unlock_2": "दुनिया के हर कंप्यूटर पर असर डालता है—तेज़ AI, अभेद्य क्रिप्टोग्राफी और त्रुटि-रहित सॉफ्टवेयर को शक्ति देता है।",
        },
    },
    "Social Sciences": {
        "en": {
            "plain_hook": "Why do markets crash, cities thrive, or policies backfire? This open question in {subfield} sits at the hidden mechanics of how millions of people actually behave together.",
            "unlock_1": "Replaces political guesswork with rigorous causal evidence and clearer incentive models in {subfield}.",
            "unlock_2": "Unlocks fairer markets, smarter public spending, stronger education, and institutions that adapt faster to AI and global shocks.",
        },
        "fr": {
            "plain_hook": "Pourquoi un marché s'effondre, une ville décolle ou une politique rate sa cible ? Cette question ouverte en {subfield} touche aux rouages invisibles de la façon dont des millions d'humains agissent ensemble.",
            "unlock_1": "Remplace les intuitions approximatives par des preuves causales solides et des mécanismes clairs en {subfield}.",
            "unlock_2": "Débloque des marchés plus justes, des budgets publics mieux investis, une meilleure éducation et des institutions prêtes pour l'ère de l'IA.",
        },
        "es": {
            "plain_hook": "¿Por qué colapsan los mercados o fallan las políticas públicas? Esta pregunta abierta en {subfield} apunta a la mecánica oculta de cómo deciden millones de personas juntas.",
            "unlock_1": "Sustituye la improvisación por evidencia causal rigurosa y mejores modelos de incentivos en {subfield}.",
            "unlock_2": "Impulsa mercados más justos, mejor inversión pública, mejor educación e instituciones más resilientes.",
        },
        "zh": {
            "plain_hook": "为什么市场会崩盘、城市会崛起、政策会适得其反？{subfield}中的这一开放问题直指千万人协同行为背后的隐藏机制。",
            "unlock_1": "用严谨的因果证据与激励模型取代拍脑袋决策，厘清{subfield}中的核心规律。",
            "unlock_2": "促成更公平的市场、更高效的公共资源配置、更优质的教育以及更稳健的社会制度。",
        },
        "ar": {
            "plain_hook": "لماذا تنهار الأسواق أو تزدهر المدن أو تفشل بعض السياسات؟ هذا السؤال المفتوح في {subfield} يكشف الآليات الخفية لسلوك ملايين البشر معاً.",
            "unlock_1": "يستبدل التخمين بأدلة سببية دقيقة ونماذج حوافز واضحة في {subfield}.",
            "unlock_2": "يمكّن أسواقاً أكثر عدالة، وإنفاقاً عاماً أذكى، وتعليماً أقوى، ومؤسسات أكثر مرونة أمام التحولات العالمية.",
        },
        "hi": {
            "plain_hook": "बाज़ार क्यों गिरते हैं, शहर कैसे फलते-फूलते हैं या नीतियाँ क्यों विफल होती हैं? {subfield} का यह खुला सवाल करोड़ों लोगों के सामूहिक व्यवहार के छिपे नियमों को समझने से जुड़ा है।",
            "unlock_1": "{subfield} में अनुमान की जगह ठोस कारण-परिणाम प्रमाण और स्पष्ट मॉडल देता है।",
            "unlock_2": "न्यायसंगत बाज़ार, बेहतर सार्वजनिक नीति, मजबूत शिक्षा और भविष्य के लिए तैयार संस्थाओं का निर्माण करता है।",
        },
    },
    "Arts & Humanities": {
        "en": {
            "plain_hook": "Human language, history, and thought hold clues to who we are and how civilizations rise or vanish. Solving this puzzle in {subfield} recovers knowledge that time nearly erased.",
            "unlock_1": "Opens rigorous new analytical and computational lenses on language, ethics, and cultural records in {subfield}.",
            "unlock_2": "Preserves endangered heritage, decodes lost voices from history, and guides how humanity aligns technology with human values.",
        },
        "fr": {
            "plain_hook": "Le langage, l'histoire et la pensée humaine renferment les clés de ce que nous sommes et de l'essor des civilisations. Résoudre cette énigme en {subfield}, c'est sauver des savoirs que le temps a failli effacer.",
            "unlock_1": "Ouvre de nouveaux outils analytiques et numériques rigoureux sur le langage, l'éthique et les archives en {subfield}.",
            "unlock_2": "Préserve le patrimoine menacé, redonne voix aux civilisations oubliées et éclaire la façon d'aligner la technologie avec nos valeurs.",
        },
        "es": {
            "plain_hook": "El lenguaje, la historia y el pensamiento guardan claves de quiénes somos. Resolver este enigma en {subfield} recupera conocimiento que el tiempo casi borró.",
            "unlock_1": "Abre nuevas herramientas analíticas y computacionales sobre el lenguaje, la ética y la cultura en {subfield}.",
            "unlock_2": "Preserva el patrimonio, descifra voces perdidas de la historia y orienta la ética tecnológica.",
        },
        "zh": {
            "plain_hook": "语言、历史与思想记录着人类文明兴衰的密码。解开{subfield}中的这一难题，相当于从时间长河中找回几乎湮灭的知识。",
            "unlock_1": "为{subfield}中的语言、伦理与文化遗产研究提供严谨的新分析与计算工具。",
            "unlock_2": "保护濒危人类遗产、破译失落的历史文本，并指引人工智能与人类价值观的对齐。",
        },
        "ar": {
            "plain_hook": "تحمل اللغة والتاريخ والفكر البشري مفاتيح فهم من نحن وكيف تنهض الحضارات. حل هذا اللغز في {subfield} يستعيد معرفة كاد الزمن يمحوها.",
            "unlock_1": "يفتح أدوات تحليلية وحسابية جديدة ودقيقة للغة والأخلاق والأرشيف الثقافي في {subfield}.",
            "unlock_2": "يحفظ التراث الإنساني، ويفك رموز نصوص تاريخية ضائعة، ويوجه مواءمة التكنولوجيا مع القيم الإنسانية.",
        },
        "hi": {
            "plain_hook": "भाषा, इतिहास और मानव विचार हमारी सभ्यता की कुंजी हैं। {subfield} की इस पहेली को सुलझाना उस ज्ञान को वापस लाता है जिसे समय लगभग मिटा चुका था।",
            "unlock_1": "{subfield} में भाषा, नैतिकता और सांस्कृतिक अभिलेखों के लिए नए वैज्ञानिक व कम्प्यूटेशनल दृष्टिकोण खोलता है।",
            "unlock_2": "विरासत की रक्षा करता है, लुप्त इतिहास को पढ़ता है और तकनीक को मानवीय मूल्यों से जोड़ता है।",
        },
    },
}

# Descriptions "Pour tous" + Cascades d'impact sur mesure en 6 langues pour les 9 problèmes phares
# Fallback only. The canonical flagship copy (plain_hook + impact_cascade, 6 languages)
# lives in seed/curated_problems.json; these entries never overwrite seed values.
FLAGSHIP_ENRICHMENTS: dict[str, dict[str, Any]] = {
    "PHYS-0001": {
        "plain_hook": {
            "en": "Quantum computers are wildly powerful—but today they're so fragile that a single tiny vibration ruins the calculation. We need a smarter error-correcting armor that doesn't require millions of backup qubits.",
            "fr": "Les ordinateurs quantiques sont surpuissants, mais aujourd'hui la moindre vibration détruit leur calcul. Il nous faut un bouclier anti-erreurs beaucoup plus malin qui n'exige pas des millions de qubits de secours.",
            "es": "Los ordenadores cuánticos son potentísimos, pero hoy la menor vibración arruina el cálculo. Necesitamos un escudo corrector de errores sin millones de qubits extra.",
            "zh": "量子计算机威力惊人，但极其脆弱——微小噪声就会毁掉整个计算。我们需要更聪明的纠错“护甲”，不必动辄消耗数百万物理量子比特。",
            "ar": "الحواسيب الكمية فائقة القوة لكنها هشة للغاية؛ أقل ضوضاء تفسد الحساب. نحتاج درع تصحيح أخطاء أذكى لا يتطلب ملايين الكيوبتات الإضافية.",
            "hi": "क्वांटम कंप्यूटर बेहद शक्तिशाली हैं, लेकिन हल्का-सा शोर भी गणना बिगाड़ देता है। हमें लाखों अतिरिक्त क्यूबिट के बिना काम करने वाला स्मार्ट एरर-करेक्शन कवच चाहिए।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "将物理量子比特与逻辑量子比特的开销降低10到100倍，让数千量子比特就能运行容错计算。",
                "unlock_2": "解锁固氮催化剂、室温超导体与新型电池化学的精确量子模拟，突破经典超算极限。",
            },
            "ar": {
                "unlock_1": "يقلّص عدد الكيوبتات الفيزيائية المطلوبة بمقدار 10 إلى 100 ضعف، مما يجعل الحوسبة الكمية العملية ممكنة بآلاف الكيوبتات فقط.",
                "unlock_2": "يمكّن المحاكاة الكمية الدقيقة لمحفزات الأسمدة والموصلات الفائقة وكيمياء البطاريات المستحيلة على الحواسيب التقليدية.",
            },
            "hi": {
                "unlock_1": "फिजिकल से लॉजिकल क्यूबिट का खर्च 10x–100x घटाता है, जिससे हजारों क्यूबिट पर ही उपयोगी क्वांटम कंप्यूटर चल सकें।",
                "unlock_2": "नए सुपरकंडक्टर, उर्वरक उत्प्रेरक और अगली पीढ़ी की बैटरी के सटीक क्वांटम सिमुलेशन को संभव बनाता है।",
            },
        },
    },
    "CHEM-0001": {
        "plain_hook": {
            "en": "Before building a new battery or green-fuel catalyst in a real lab, chemists try to simulate it on a computer—but today's equations still miss the mark on key metals. Fixing that turns chemistry into CAD software.",
            "fr": "Avant de fabriquer un catalyseur ou une batterie en labo, les chimistes tentent de le simuler sur ordinateur — mais les équations actuelles restent imprécises sur les métaux clés. Corriger ça, c'est transformer la chimie en logiciel de CAO exact.",
            "es": "Antes de fabricar un catalizador en laboratorio, los químicos lo simulan por ordenador, pero las ecuaciones fallan en metales clave. Arreglarlo convierte la química en diseño exacto.",
            "zh": "在实验室合成新电池或绿色燃料催化剂前，化学家会先用电脑模拟——但现有方程在过渡金属上误差仍太大。修好它，化学研发就能像CAD一样精准。",
            "ar": "قبل تصنيع بطارية أو محفز جديد في المختبر، يحاكيه الكيميائيون حاسوبياً، لكن المعادلات الحالية لا تزال تخطئ مع المعادن الانتقالية. إصلاح ذلك يحوّل الكيمياء إلى تصميم دقيق.",
            "hi": "लैब में नई बैटरी या हरित ईंधन उत्प्रेरक बनाने से पहले रसायनज्ञ कंप्यूटर सिमुलेशन करते हैं—पर प्रमुख धातुओं पर आज के समीकरण चूक जाते हैं। इसे सुधारना रसायन विज्ञान को सटीक डिज़ाइन टूल बना देगा।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "让计算机预测催化反应能垒达到与湿实验量热相当的化学精度，省去数月试错。",
                "unlock_2": "全面加速绿氢电解、碳捕集催化剂与低能耗化工制造。",
            },
            "ar": {
                "unlock_1": "يجعل التنبؤ الحاسوبي بحواجز التفاعل بدقة المختبر التجريبي نفسه، موفّراً شهوراً من التجربة والخطأ.",
                "unlock_2": "يسرّع إنتاج الهيدروجين الأخضر ومحفزات التقاط الكربون والصناعة الكيميائية النظيفة.",
            },
            "hi": {
                "unlock_1": "कंप्यूटर सिमुलेशन को लैब जितनी रासायनिक सटीकता देता है, जिससे महीनों का ट्रायल-एंड-एरर बचता है।",
                "unlock_2": "हरित हाइड्रोजन, कार्बन कैप्चर और स्वच्छ औद्योगिक रसायन निर्माण को तेज करता है।",
            },
        },
    },
    "MAT-0001": {
        "plain_hook": {
            "en": "Today's batteries rely on flammable liquids and scarce, expensive minerals. Finding an abundant solid crystal that lets ions sprint through at room temperature is the holy grail of clean energy.",
            "fr": "Les batteries actuelles utilisent des liquides inflammables et des métaux rares coûteux. Trouver un cristal solide abondant où les ions circulent à toute vitesse à température ambiante est le Graal de l'énergie propre.",
            "es": "Las baterías actuales usan líquidos inflamables y minerales escasos. Encontrar un cristal sólido abundante que conduzca iones a temperatura ambiente es el santo grial energético.",
            "zh": "如今的电池依赖易燃电解液和稀缺昂贵金属。找到一种储量丰富、常温下离子高速穿行的固态晶体，正是清洁能源的圣杯。",
            "ar": "تعتمد بطاريات اليوم على سوائل قابلة للاشتعال ومعادن نادرة باهظة. اكتشاف بلورة صلبة وفيرة تسمح بمرور الأيونات بسرعة في حرارة الغرفة هو الكأس المقدسة للطاقة النظيفة.",
            "hi": "आज की बैटरियाँ ज्वलनशील तरल और दुर्लभ महंगे खनिजों पर निर्भर हैं। कमरे के तापमान पर आयनों को तेज़ी से प्रवाहित करने वाला प्रचुर ठोस क्रिस्टल खोजना स्वच्छ ऊर्जा की सबसे बड़ी छलांग है।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "用安全、低成本固态电池取代易燃液态电池，实现10分钟快充与双倍能量密度。",
                "unlock_2": "推动电动航空、超长续航电动车以及摆脱稀缺矿产瓶颈的电网级储能。",
            },
            "ar": {
                "unlock_1": "يستبدل البطاريات السائلة القابلة للاشتعال بخلايا صلبة آمنة تشحن في 10 دقائق وبضعف كثافة الطاقة.",
                "unlock_2": "يفتح الباب للطيران الكهربائي والمركبات بعيدة المدى وتخزين الطاقة المتجددة دون اختناقات المعادن النادرة.",
            },
            "hi": {
                "unlock_1": "ज्वलनशील लिक्विड बैटरी की जगह 10 मिनट में चार्ज होने वाली सुरक्षित और दोगुनी क्षमता वाली सॉलिड-स्टेट बैटरी लाता है।",
                "unlock_2": "इलेक्ट्रिक विमानन, लंबी रेंज के EV और ग्रिड-स्केल नवीकरणीय ऊर्जा भंडारण को गति देता है।",
            },
        },
    },
    "BIO-0001": {
        "plain_hook": {
            "en": "AlphaFold solved rigid proteins—like photographing statues. But nearly 40% of human proteins are shape-shifters constantly wriggling in motion, and they drive Alzheimer's, Parkinson's, and cancer.",
            "fr": "AlphaFold a résolu les protéines rigides — comme photographier des statues. Mais près de 40 % de nos protéines changent de forme en permanence, et ce sont elles qui pilotent Alzheimer, Parkinson et de nombreux cancers.",
            "es": "AlphaFold resolvió proteínas rígidas, pero casi el 40% de las proteínas humanas cambian de forma sin parar y están detrás del Alzheimer, el Parkinson y el cáncer.",
            "zh": "AlphaFold攻克了结构固定的蛋白质，就像给雕像拍照。但近40%的人类蛋白质一直在不断变形，而它们恰恰与阿尔茨海默病、帕金森病和癌症密切相关。",
            "ar": "نجح AlphaFold في البروتينات الصلبة، لكن نحو 40% من بروتينات الإنسان متغيرة الشكل باستمرار، وهي المحرك الرئيسي لألزهايمر وباركنسون والسرطان.",
            "hi": "AlphaFold ने स्थिर प्रोटीन सुलझा लिए, लेकिन मानव शरीर के लगभग 40% प्रोटीन लगातार आकार बदलते रहते हैं—और यही अल्ज़ाइमर, पार्किंसंस व कैंसर में बड़ी भूमिका निभाते हैं।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "打开占人类蛋白质组约40%、目前静态结构预测工具看不见的“无序蛋白”世界。",
                "unlock_2": "使针对阿尔茨海默病、帕金森病与难治癌症的“不可成药”靶点实现理性药物设计。",
            },
            "ar": {
                "unlock_1": "يكشف نحو 40% من البروتيوم البشري غير المرئي لأدوات التنبؤ بالبنية الثابتة.",
                "unlock_2": "يمكّن تصميم أدوية عقلانية ضد أهداف كانت تُعد مستحيلة العلاج في ألزهايمر وباركنسون والسرطان.",
            },
            "hi": {
                "unlock_1": "मानव प्रोटीओम के ~40% हिस्से को खोलता है जो आज के स्थिर मॉडल के लिए अदृश्य है।",
                "unlock_2": "अल्ज़ाइमर, पार्किंसंस और जटिल कैंसर के लिए नई सटीक दवाओं के निर्माण को संभव बनाता है।",
            },
        },
    },
    "PHARM-0001": {
        "plain_hook": {
            "en": "Superbugs are evolving faster than our antibiotics, threatening to make simple infections deadly again. We need safe, easy-to-make molecules that disarm bacterial defenses without harming the human heart.",
            "fr": "Les bactéries résistantes évoluent plus vite que nos antibiotiques, menaçant de rendre mortelles des infections banales. Il faut des molécules sûres et simples à fabriquer qui désarment ces bactéries sans danger pour le cœur.",
            "es": "Las superbacterias evolucionan más rápido que los antibióticos. Necesitamos moléculas seguras y fáciles de sintetizar que desarmen sus defensas sin toxicidad cardíaca.",
            "zh": "耐药超级细菌的进化速度快过人类研发抗生素的速度，可能让普通感染重新致命。我们需要安全、易合成、能瓦解耐药酶又不伤心脏的新分子。",
            "ar": "تتطور البكتيريا المقاومة أسرع من مضاداتنا الحيوية، مما يهدد بعودة العدوى البسيطة قاتلة. نحتاج جزيئات آمنة سهلة التصنيع تعطل دفاعات البكتيريا دون الإضرار بالقلب.",
            "hi": "सुपरबग हमारे एंटीबायोटिक्स से तेज विकसित हो रहे हैं। हमें ऐसे सुरक्षित और आसानी से बनने वाले अणु चाहिए जो हृदय को नुकसान पहुँचाए बिना बैक्टीरिया की ढाल तोड़ दें।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "以极低研发成本恢复现有救命抗生素对多重耐药医院超级细菌的临床效力。",
                "unlock_2": "避免未来数十年数以百万计的耐药性死亡，守住常规手术、化疗与重症监护的安全底线。",
            },
            "ar": {
                "unlock_1": "يعيد الفاعلية السريرية للمضادات الحيوية المنقذة للحياة ضد البكتيريا المقاومة بتكلفة أقل بكثير.",
                "unlock_2": "يمنع ملايين الوفيات الناتجة عن مقاومة المضادات ويبقي الجراحة والعناية المركزة آمنة عالمياً.",
            },
            "hi": {
                "unlock_1": "बहुत कम लागत में मौजूदा जीवनरक्षक एंटीबायोटिक्स को सुपरबग्स के खिलाफ फिर असरदार बनाता है।",
                "unlock_2": "लाखों मौतों को रोकता है और नियमित सर्जरी व ICU देखभाल को सुरक्षित रखता है।",
            },
        },
    },
    "HLTH-0001": {
        "plain_hook": {
            "en": "When an outbreak starts, official case numbers always lag behind reality by days or weeks—like driving while staring in the rearview mirror. Better real-time estimation spots surges while they're still small.",
            "fr": "Quand une épidémie démarre, les chiffres officiels ont toujours plusieurs jours ou semaines de retard — comme conduire en regardant le rétroviseur. Mieux estimer le présent permet de repérer une vague tant qu'elle est encore minuscule.",
            "es": "Cuando empieza un brote, los datos oficiales llegan con días o semanas de retraso. Estimar el presente con precisión permite detectar olas cuando aún son pequeñas.",
            "zh": "疫情暴发初期，官方病例数总比真实情况滞后数天甚至数周，就像盯着后视镜开车。更精准的实时估算能在波峰很小的时候提前拉响警报。",
            "ar": "عند بدء أي تفشٍّ وبائي، تتأخر الأرقام الرسمية أياماً أو أسابيع عن الواقع، كالقيادة عبر المرآة الخلفية. التقدير الفوري الأدق يرصد الموجات وهي لا تزال صغيرة.",
            "hi": "महामारी की शुरुआत में आधिकारिक आंकड़े हमेशा दिनों या हफ्तों पीछे रहते हैं। बेहतर रीयल-टाइम अनुमान छोटे स्तर पर ही प्रकोप की पहचान कर लेता है।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "在重症监护室饱和前，为医院和公共卫生机构赢得1到2周宝贵的可靠预警时间。",
                "unlock_2": "实现精准局部干预，在挽救生命的同时避免对全社会经济造成粗放停摆。",
            },
            "ar": {
                "unlock_1": "يمنح المستشفيات والسلطات الصحية أسبوعاً إلى أسبوعين من الإنذار المبكر الموثوق قبل امتلاء العناية المركزة.",
                "unlock_2": "يمكّن تدخلات محلية دقيقة توقف التفشي مبكراً وتنقذ الأرواح دون شلّ الاقتصاد.",
            },
            "hi": {
                "unlock_1": "ICU भरने से पहले अस्पतालों और स्वास्थ्य एजेंसियों को 1–2 सप्ताह की विश्वसनीय पूर्व चेतावनी देता है।",
                "unlock_2": "सटीक स्थानीय कदमों से प्रकोप को जल्दी रोकता है—जान बचाता है और अर्थव्यवस्था को बड़े झटकों से बचाता है।",
            },
        },
    },
    "CS-0001": {
        "plain_hook": {
            "en": "Multiplying grids of numbers is the heartbeat of AI, video games, and scientific simulation. Shaving even a single step off how we multiply tiny 5×5 grids speeds up almost every computer on Earth forever.",
            "fr": "Multiplier des tableaux de nombres est le cœur battant de l'IA, des jeux 3D et de la science. Économiser ne serait-ce qu'une seule multiplication sur une petite grille 5×5 accélère définitivement presque tous les ordinateurs sur Terre.",
            "es": "Multiplicar matrices es el corazón de la IA y la simulación científica. Ahorrar una sola operación en matrices pequeñas acelera para siempre casi todos los ordenadores del mundo.",
            "zh": "矩阵乘法是人工智能、3D图形与科学计算的心跳。哪怕只是把小小5×5矩阵的乘法步骤减少一步，也会永久加速地球上几乎所有计算机。",
            "ar": "ضرب المصفوفات هو القلب النابض للذكاء الاصطناعي والرسوميات والمحاكاة العلمية. توفير عملية ضرب واحدة فقط في مصفوفات صغيرة يسرّع معظم حواسيب الأرض إلى الأبد.",
            "hi": "मैट्रिक्स गुणा AI, 3D ग्राफिक्स और वैज्ञानिक सिमुलेशन की धड़कन है। 5×5 जैसी छोटी ग्रिड में एक भी चरण कम करना दुनिया के लगभग हर कंप्यूटर को हमेशा के लिए तेज़ कर देता है।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "直接加速AI训练、3D图形、密码学与大规模科学仿真最底层的数学原语。",
                "unlock_2": "永久降低全球数据中心的算力与电力消耗——每1%的提速都会在每秒万亿次运算中成倍放大。",
            },
            "ar": {
                "unlock_1": "يسرّع مباشرة العملية الرياضية الأساسية لتدريب الذكاء الاصطناعي والرسوميات والتشفير والمحاكاة.",
                "unlock_2": "يخفض بشكل دائم استهلاك الحوسبة والكهرباء في مراكز البيانات عالمياً عبر تريليونات العمليات في الثانية.",
            },
            "hi": {
                "unlock_1": "AI ट्रेनिंग, 3D ग्राफिक्स, क्रिप्टोग्राफी और वैज्ञानिक सिमुलेशन के मूल गणित को सीधे तेज़ करता है।",
                "unlock_2": "दुनिया भर के डेटा सेंटर्स की कंप्यूट और बिजली खपत को स्थायी रूप से घटाता है।",
            },
        },
    },
    "ECON-0001": {
        "plain_hook": {
            "en": "When you help one person—with a vaccine, a grant, or a new tool—their friends and neighbors feel the ripple too. Measuring that true effect without spying on everyone's entire social network is still unsolved.",
            "fr": "Quand on aide une personne — via un vaccin, une bourse ou un outil — ses proches et voisins ressentent aussi l'effet. Mesurer ce vrai impact sans espionner tout le réseau social reste un casse-tête ouvert.",
            "es": "Cuando ayudas a una persona con una vacuna o subsidio, sus vecinos también sienten el efecto. Medirlo con precisión sin observar toda la red social sigue sin resolverse.",
            "zh": "当你通过疫苗、补贴或新工具帮助一个人时，他的朋友和邻居也会受到连锁影响。如何在不监控全部社交关系的前提下准确衡量这种真实因果效应，至今尚未解决。",
            "ar": "عندما تساعد شخصاً بلقاح أو منحة أو أداة جديدة، يمتد الأثر إلى جيرانه وأصدقائه أيضاً. قياس هذا الأثر الحقيقي دون مراقبة كامل الشبكة الاجتماعية لا يزال تحدياً مفتوحاً.",
            "hi": "जब किसी एक व्यक्ति को वैक्सीन, अनुदान या नए साधन से मदद मिलती है, तो उसके आसपास के लोगों पर भी असर पड़ता है। पूरे सोशल नेटवर्क की निगरानी किए बिना इस असली प्रभाव को मापना अभी भी अनसुलझा है।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "无需掌握完整社交图谱，也能准确评估疫苗、补贴、小额信贷与数字平台的真实溢出效应。",
                "unlock_2": "让数以百亿计的公共政策、医疗与发展预算流向被证明真正有效的干预措施。",
            },
            "ar": {
                "unlock_1": "يتيح قياس الأثر الحقيقي الممتد للقاحات والدعم والمنصات الرقمية دون الحاجة لمراقبة الشبكة الاجتماعية كاملة.",
                "unlock_2": "يوجّه مليارات الميزانيات العامة والتنموية نحو السياسات التي تثبت فعاليتها الفعلية.",
            },
            "hi": {
                "unlock_1": "पूरे सोशल ग्राफ के बिना भी वैक्सीन, सब्सिडी और नीतियों के वास्तविक प्रभाव को सटीक रूप से मापने देता है।",
                "unlock_2": "सार्वजनिक स्वास्थ्य और विकास के अरबों डॉलर के बजट को वास्तव में कारगर कदमों की ओर मोड़ता है।",
            },
        },
    },
    "HUM-0001": {
        "plain_hook": {
            "en": "Thousands of ancient clay tablets from Minoan Crete and the Indus Valley sit in museums completely unread. If we build an AI that proves it can crack known lost scripts blind, it could finally let ancient civilizations speak again.",
            "fr": "Des milliers de tablettes antiques de Crète minoenne et de la vallée de l'Indus dorment dans les musées sans que personne sache les lire. Si une IA prouve qu'elle sait déchiffrer à l'aveugle des écritures connues, elle pourrait enfin redonner la parole à ces civilisations.",
            "es": "Miles de tablillas antiguas de Creta y el Valle del Indo siguen sin leerse. Una IA probada a ciegas con escrituras conocidas podría devolver la voz a civilizaciones perdidas.",
            "zh": "数千块来自克里特岛与印度河流域的古老泥板至今无人能读。如果我们造出能在盲测中破译已知古文字的AI，就有望让失落的古文明重新发声。",
            "ar": "آلاف الألواح الطينية القديمة من كريت ووادي السند لا تزال غير مقروءة في المتاحف. بناء ذكاء اصطناعي يثبت قدرته على فك كتابات قديمة معروفة بشكل أعمى قد يعيد الصوت لتلك الحضارات.",
            "hi": "मिनोअन क्रीट और सिंधु घाटी की हजारों प्राचीन पट्टिकाएँ आज भी अपठित हैं। यदि AI ज्ञात प्राचीन लिपियों को अंधे परीक्षण में पढ़कर दिखा दे, तो लुप्त सभ्यताएँ फिर बोल उठेंगी।",
        },
        "impact_extra": {
            "zh": {
                "unlock_1": "建立客观、可证伪的计算引擎，从稀疏铭文中重建失落的古代语言。",
                "unlock_2": "有望解锁数千块米诺斯文明与印度河文明泥板，改写我们对人类早期历史、贸易与法律的认知。",
            },
            "ar": {
                "unlock_1": "يبني محركاً حسابياً موضوعياً قابلاً للاختبار لإعادة بناء اللغات المندثرة من نقوش قليلة.",
                "unlock_2": "قد يفتح آلاف الألواح غير المقروءة ويعيد كتابة فهمنا للتاريخ والتجارة والقانون في الحضارات الأولى.",
            },
            "hi": {
                "unlock_1": "कम शिलालेखों से भी लुप्त भाषाओं को पुनर्निर्मित करने वाला वस्तुनिष्ठ कम्प्यूटेशनल इंजन तैयार करता है।",
                "unlock_2": "सिंधु घाटी और प्राचीन क्रीट की हजारों पट्टिकाओं को पढ़कर प्रारंभिक मानव इतिहास की नई समझ खोल सकता है।",
            },
        },
    },
}


def main() -> None:
    problems = json.loads(PROBLEMS_PATH.read_text(encoding="utf-8"))

    # Écrire le fichier compact des récits 6 langues par domaine
    NARRATIVES_PATH.write_text(
        json.dumps(DOMAIN_TEMPLATES, separators=(",", ":"), ensure_ascii=False),
        encoding="utf-8",
    )

    updated = []
    for p in problems:
        pid = p["id"]
        if pid in FLAGSHIP_ENRICHMENTS:
            # Seed wins: only fill languages missing from seed/curated_problems.json
            fe = FLAGSHIP_ENRICHMENTS[pid]
            ph = p.get("plain_hook") or {}
            for lang, txt in fe["plain_hook"].items():
                ph.setdefault(lang, txt)
            p["plain_hook"] = ph
            ic = p.get("impact_cascade") or {}
            for lang, val in fe["impact_extra"].items():
                ic.setdefault(lang, val)
            p["impact_cascade"] = ic
        else:
            # Alléger le JSON (les récits 6 langues sont servis dynamiquement depuis field_narratives.json)
            p.pop("impact_cascade", None)
            # Rendre les énoncés OpenAlex plus clairs et lisibles côté technique
            if p.get("source_type") == "openalex_literature":
                year = p.get("publication_year", "")
                cites = p.get("cited_by_count", 0)
                p["statement"] = (
                    f"Active research frontier identified in peer-reviewed literature ({year}, {cites:,} citations) "
                    f"within {p['field']} › {p['subfield']}. Open for formalization, reproducible benchmarking, or verifiable breakthroughs."
                )
        updated.append(p)

    PROBLEMS_PATH.write_text(
        json.dumps(updated, separators=(",", ":"), ensure_ascii=False),
        encoding="utf-8",
    )

    print(f"Narratives 6 langues générées : {NARRATIVES_PATH} ({NARRATIVES_PATH.stat().st_size:,} bytes)")
    print(f"Catalogue compacté & enrichi : {PROBLEMS_PATH} ({PROBLEMS_PATH.stat().st_size:,} bytes, {len(updated)} problèmes)")


if __name__ == "__main__":
    main()
