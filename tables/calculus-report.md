# The rows of Grassroots Contracts Calculus

The paper: `EShapiro2/GCC-Grassroots-Contracts-Calculus` at `edf61ff5ef456a8ffe499e749b949bf3ae1f7a17`.  The formalisation: `EShapiro2/Lean-Grassroots` at `c595ce3788cc90bd8b91b63dfe21896621e3bfe2` with changes not committed.

- Rows: 87.
- Definitions and theorems of the paper: 29, of them not formalised: 8.
- Quotations not in the paper: 0.
- Sentences of a formalised definition or theorem in no row: 39.
- Rows with no sentence of the paper: 0.
- Declarations with a quotation and no difference, which are not rows: 155.
- Rows with a difference of no kind: 0.

## Not formalised

- `def:english-sentences`: Section 2.2: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `def:full-text`: Section 2.2: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `def:algebra`: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `prop:keep`: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `def:inheritance`: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `def:graph`: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `def:english-operations`: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23
- `prop:commute`: waits on the paper's owner: the fault of Definition (Operations on well-formed contracts), mailed 2026-12-23

## Sentences in no row

### Definition (Operational semantics), `def:semantics`, sections/01b-contract-object.tex:77

- sections/01b-contract-object.tex:81: Let $h$ and $b$ be the head and the body of a ground instance with participants in $P$, and $c$ a configuration over $P$.
### Observation (Consent), `obs:consent`, sections/01b-contract-object.tex:111

- sections/01b-contract-object.tex:111: If $p$ is a person, it guards the act or has undertaken its contract when the act is taken.
### Observation (First act), `obs:first-act`, sections/01b-contract-object.tex:118

- sections/01b-contract-object.tex:118: The first act of the run with the participant $p$ is guarded by $p$ if $p$ is a person, and creates $p$ otherwise.
### Lemma (Functional predicates), `lem:functional`, sections/01b-contract-object.tex:127

- sections/01b-contract-object.tex:127: Each local state of $c'$ has at most one atom $\varphi(t_1, \ldots, t_k, v)$ for each $t_1, \ldots, t_k$.
### Observation (Persons), `obs:persons`, sections/01b-contract-object.tex:136

- sections/01b-contract-object.tex:136: In each configuration of a run of $\mathcal{G}$, each agent that is argument $j$ of an atom of $\psi$ in a local state is a person.
### Proposition (Volition-guarded transactions), `prop:vmat`, sections/01b-contract-object.tex:175

- sections/01b-contract-object.tex:175: The agent configurations of each run of $\mathcal{G}$ over $P$ are a safe run of $\mathcal{F}(P)$, and those of each correct run of $\mathcal{G}$ over $P$ are a correct run of $\mathcal{F}(P)$.
### Definition (Implication of an act, act of an implication), `def:act`, sections/01b2-realising.tex:6

- sections/01b2-realising.tex:6: The \emph{implication of the parametric act} `$N$: $P$ may jointly $E$, provided $K$.' is $H \leftarrow B$ \textit{guarded by} $P$, named $N$.
- sections/01b2-realising.tex:7: $H$ has the agent atom of each fact of $E$, negated if the fact follows `no longer'.
- sections/01b2-realising.tex:7: $B$ has the agent atom of each fact of $K$, negated if the fact follows `not'.
- sections/01b2-realising.tex:7: Let $H \leftarrow B$ \textit{guarded by} $Q$ be an implication named $N$.
- sections/01b2-realising.tex:7: The \emph{parametric act of the implication} is `$N$: $Q$ may jointly $E$, provided $K$.'
- sections/01b2-realising.tex:7: $E$ has the fact of each $x{:}s \in H$ and, for each $\neg x{:}s \in H$, `no longer' followed by the fact of $x{:}s$.
- sections/01b2-realising.tex:7: $K$ has the fact of each $x{:}s \in B$ and, for each $\neg x{:}s \in B$, `not' followed by the fact of $x{:}s$.
### Definition (The two maps), `def:maps`, sections/01b2-realising.tex:12

- sections/01b2-realising.tex:12: For a contract $T$ in the grassroots language, $\lambda(T)$ is the well-formed contract with the declarations of the predicates of the vocabulary of $T$ and with the implications of the acts of the full text of $T$ as its implications, each with the name of the contract and the implication of the act of its origin as its origin.
- sections/01b2-realising.tex:13: If $T$ is a subcontract of $T'$, then $\lambda(T)$ is a subcontract of $\lambda(T')$.
- sections/01b2-realising.tex:13: For a well-formed contract $G$ and a vocabulary in which each atom of $G$ is the agent atom of a fact, $\varepsilon(G)$ is the set of the parametric acts of its implications, each with the contract that its origin names and the parametric act of the implication of its origin as its origin.
- sections/01b2-realising.tex:13: If $G$ is a subcontract of $G'$, then $\varepsilon(G)$ is a subcontract of $\varepsilon(G')$.
### Proposition (A contract and its implications), `prop:maps`, sections/01b2-realising.tex:16

- sections/01b2-realising.tex:16: $\varepsilon(\lambda(T))$ is the full text of $T$ for every contract $T$ in the grassroots language, and $\lambda(\varepsilon(G)) = G$ for every well-formed contract $G$ that declares the predicates of the vocabulary and no other.
- sections/01b2-realising.tex:17: Hence $T$ and $T'$ with the same vocabulary are equivalent if and only if $\lambda(T) = \lambda(T')$.
### Definition (Activity), `def:activity`, sections/01d-grassroots.tex:4

- sections/01d-grassroots.tex:4: The acts that a run takes, in their order, are its \emph{speech acts}.
- sections/01d-grassroots.tex:5: Let $G \in \mathcal{G}$.
- sections/01d-grassroots.tex:5: The subsequence of a sequence of acts that has the acts of $G$ and of its supercontracts, the acts with a predicate of $G$ in their heads, and the acts that create an agent, is its \emph{projection on $G$}.
- sections/01d-grassroots.tex:5: The projection also has the acts by which an agent undertakes the terms of a contract of $\mathcal{G}$.
- sections/01d-grassroots.tex:5: The projection on $G$ of the speech acts of a correct run of $\mathcal{G}$ over $P \subset \Pi$ is an \emph{activity under $G$} over $P$.
- sections/01d-grassroots.tex:5: Its \emph{participants} are the participants of its acts of $G$.
- sections/01d-grassroots.tex:5: Two agents \emph{interact} in it if it has an act of $G$ or of a supercontract of $G$ with both as participants, which each of them that is a person guards.
- sections/01d-grassroots.tex:5: The subsequence of the speech acts of a run of $\mathcal{G}$ over $P$ that have an agent $p$ as a participant is the \emph{activity of $p$} in the run.
### Observation (Local state), `obs:local-state`, sections/01d-grassroots.tex:12

- sections/01d-grassroots.tex:12: The local state of $p$ after $t$ is its local state before $t'$.
### Proposition (Runs and activities), `prop:projections`, sections/01d-grassroots.tex:21

- sections/01d-grassroots.tex:21: The sequence $s$ is the sequence of the speech acts of a correct run of $\mathcal{G}$ over $P$ if and only if its projection on each contract of $\mathcal{G}$ is an activity under that contract over $P$.
### Lemma (Extension), `lem:extension`, sections/01d-grassroots.tex:27

- sections/01d-grassroots.tex:27: Every finite run of $\mathcal{G}$ over $P$ is a prefix of a correct run of $\mathcal{G}$ over $P$.
### Lemma (Records), `lem:records`, sections/01d-grassroots.tex:33

- sections/01d-grassroots.tex:33: Each local state of an agent of $U$ at the end of $r$ records only agents of $U$.
### Theorem (Grassroots), `thm:grassroots-persons`, sections/01d-grassroots.tex:39

- sections/01d-grassroots.tex:41: Every interleaving of a correct run of $\mathcal{G}$ over $P$ and a correct run of $\mathcal{G}$ over $P'$ is a correct run of $\mathcal{G}$ over $P \cup P'$.
- sections/01d-grassroots.tex:42: For each syntactically grassroots contract $G$ of $\mathcal{G}$, the run $r$ is a prefix of a correct run of $\mathcal{G}$ over $V$ that takes an act guarded by $p$ and $q$, of $G$ or of a supercontract of $G$, when both have undertaken $G$.
- sections/01d-grassroots.tex:43: The first act with a participant in $P$ and a participant in $P'$ that a run of $\mathcal{G}$ over $P \cup P'$ takes has a guard in $P$ and a guard in $P'$, or creates each of its participants in one of them.
### Corollary (Grassroots contracts), `cor:grassroots`, sections/01d-grassroots.tex:47

- sections/01d-grassroots.tex:47: Each syntactically grassroots contract of $\mathcal{G}$ is grassroots.
### Observation (Participants are persons), `obs:one-kind`, sections/01d-grassroots.tex:53

- sections/01d-grassroots.tex:53: Each participant of an activity under a contract of $\mathcal{G}$ is a person.
### Proposition (Wards), `prop:wards`, sections/01d-grassroots.tex:76

- sections/01d-grassroots.tex:76: An interleaving of the two activities is a prefix of an activity in which $p$ and $q$ interact.
### Proposition (No privileged agent), `prop:anonymity`, sections/01d-grassroots.tex:87

- sections/01d-grassroots.tex:87: The permutation $\sigma$ carries the runs of $\mathcal{G}$ over $P$ to the runs of $\mathcal{G}$ over $\sigma(P)$, and the correct runs to the correct runs.
### Lemma (A guard on each side), `lem:sides`, sections/appendix-grassroots-proofs.tex:57

- sections/appendix-grassroots-proofs.tex:57: An act of a contract of $\mathcal{G}$ with a participant in $P$ and a participant in $P'$ whose body holds in $c$ has, in each of $P$ and $P'$, a guard or only participants that it creates.
