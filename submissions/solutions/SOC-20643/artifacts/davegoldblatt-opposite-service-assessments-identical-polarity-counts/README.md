# Opposite service assessments can have identical polarity counts

The paper describes removing stop words, reducing words to their roots, and indexing them in Lucene. It says the tendency of an answer depends on the number of positive and negative words it contains. The authors describe creating a Spanish stop-word list. The supplied extracts give no entries from that list.

Use the constructed survey question «¿Cómo valora el servicio?». Answer A is «El servicio fue bueno. El servicio no fue malo.» Answer B is «El servicio fue malo. El servicio no fue bueno.» The two answers contain exactly the same words with the same frequencies, including one occurrence each of «bueno», «malo» and «no». Fixed word-level stop-word removal and stemming preserve equality of the resulting token counts. A decision based only on positive and negative word counts must therefore treat both answers alike. The intended decision is to include A in the positive-feedback count and exclude B. If the shared classification is positive, B is wrongly included. If the shared classification is anything else, A is wrongly excluded.

The answers are constructed. The counterexample applies to the article’s stated word-count decision rule and depends on how negation changes the meaning of the answers, regardless of whether «no» survives filtering. It establishes a failure on this pair. The source supplies no basis for estimating how often that failure occurs.

### Evidence locations

- Article search phrase “Lucene es una herramienta que permite tanto la indexación”.
- Article search phrase “transformación de palabras a sus raíces”.

[Catalog source](https://doi.org/10.15446/dyna.v81n188.40144) · [Full text](https://revistas.unal.edu.co/index.php/dyna/article/download/40144/pdf_75)
