# The rows of Grassroots Contracts Calculus

The paper: `EShapiro2/GCC-Grassroots-Contracts-Calculus` at `568615b4ad0d224be47e68ca2c63593b654215d9`.  The formalisation: `EShapiro2/Lean-Grassroots` at `63b5e47eaf50166c6f0c1565dee12e2daa6bb742` with changes not committed.

- Rows: 194.
- Definitions and theorems of the paper: 53, of them not formalised: 4.
- Quotations not in the paper: 0.
- Sentences of a formalised definition or theorem in no row: 0.
- Rows with no sentence of the paper: 0.
- Declarations with a quotation and no difference, which are not rows: 100.
- Rows with a difference of no kind: 0.
- Sentences, with their formulas, not yet compared: 0.

## Not formalised

- `def:contract-language`: the grammar of a contract, of Section 2.2: not yet in Lean
- `def:canonical`: the canonical text is given, by decision 48
- `def:full-contract`: the canonical text is given, by decision 48
- `def:translation`: the canonical text is given, by decision 48

## Sentences not formalised

- sections/01a-english.tex:11: `Jointly' is left out if $P$ has one name, `$P$ may jointly' if it has none, and `, provided $K$' if $K$ is empty.  (The words of an act are not in Lean (decision 45).)
- sections/01b-contract-object.tex:90: Let $h$ and $b$ be the head and the body of a ground instance with participants in $P$, and $c$ a configuration over $P$.  (It names the arguments of the definitions that follow.)
- sections/01a-english.tex:66: Let $T$ be a contract in the grassroots language, with each defined phrase replaced by its definition.  (It names the argument of the definition.)
- sections/01d-grassroots.tex:2: Let $\mathcal{G}$ be as in Definition~\ref{def:sets}, and $P$ and $P'$ disjoint.  (It names the arguments of the definition.)
- sections/01d-grassroots.tex:3: Let $r$ be a run of $\mathcal{G}$ over $P$ and $r'$ a run of $\mathcal{G}$ over $P'$.  (It names the arguments of the definition.)
- sections/01d-grassroots.tex:3: A state of $\mathcal{G}$ over $P$ and a state of $\mathcal{G}$ over $P'$ together are a state of $\mathcal{G}$ over $P \cup P'$.  (Lean takes the interleaving of the transitions (decision 16).)
- sections/01b2-realising.tex:4: Let $T$ be a contract in the grassroots language.  (It names the argument of the definition.)
- sections/01d-grassroots.tex:2: Let $\mathcal{G}$ be as in Definition~\ref{def:sets}, and $P$ and $P'$ disjoint.  (It names the arguments of the definition.)
- sections/01b-contract-object.tex:83: The algorithm then determines this $v$, or that there is none.  (Computability is not in Lean: `World.compTrue` is a relation.)
- sections/01a-english.tex:66: Let $T$ be a contract in the grassroots language, with each defined phrase replaced by its definition.  (It names the argument of the definition.)
- sections/01a-english.tex:86: A name $w$ in $T$ has the type that the names line of $T$ declares for $w$, or else the type of $w$ in the first of $T_1, \ldots, T_k$ that has $w$.  (The names line is not in Lean: an act has the type of each of its names (decision 45).)
- sections/01a-english.tex:87: A word in a place of a fact of $T$ is a constant if none of these names lines declares it.  (The names line is not in Lean: a filler of a place is a name or a constant (decision 44).)
- sections/01a-english.tex:77: The name $w$ is the first name of the names line of $T$ that is of that type and is new to the act.  (The names line is not in Lean: `w` is any name that is of the type and new to the act (`Lang.Wf.names`, `Lang.Wf.fresh`).)
