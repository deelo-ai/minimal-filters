Literature notes (gap-lc, round 3)

* CLN = Chalermsook, Laekhanukit, Nanongkai, "Pre-reduction graph products: hardnesses of properly
  learning DFAs and approximating EDP on DAGs", arXiv:1408.0828 (FOCS 2014). PDF fetched: cln.pdf / cln.txt (third-party, not kept).
  - Sec 5.1 reduction R[G]: P = {<u>1<u>^R}, N = {<u>1<v>^R : uv in E}. Lemma 5.2 / Cor 5.3:
    any consistent NFA has >= chi(G) states, via the sets delta*(q0,<u>) (a prefix-colouring argument).
  - Sec 5.2 R_k[G^k] (lexicographic power), Lemma 5.7: chi(H) <= OPT_DFA <= chi(G)^{2k}|V(G)|^4.
    Lower bound Lemma 5.8: C_q = {u : delta*(q0,<u>) = q} is a colour class (again a single cut).
  - Hardness source: Zuckerman-type chromatic number hardness (NO side: small independence number).
  - CLN report Pitt-Warmuth [PW93] as n^{1/14-eps} and Gold [Gol78] NP-hardness.
* Pitt & Warmuth, JACM 1993: not obtained (publisher blocked; Semantic Scholar API returned 429 twice).
  Only CLN's description is used.
* arXiv searches (arxiv_search.txt): no paper on succinct/NFA-presented minimum consistent DFA
  approximation found. Related applied work: DFAMiner arXiv:2405.18871 (minimal separating DFAs from
  labelled samples), L# for separating automata arXiv:2605.15294 -- algorithmic, not hardness.
