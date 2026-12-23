# The rows of Grassroots Contracts Calculus

The paper: `EShapiro2/GCC-Grassroots-Contracts-Calculus` at `edf61ff5ef456a8ffe499e749b949bf3ae1f7a17`.  The formalisation: `EShapiro2/Lean-Grassroots` at `2653d9ea4713767dec596217f51fdb137de01ad3`.

- Rows: 0.
- Definitions and theorems of the paper: 22, of them not formalised: 8.
- Quotations not in the paper: 17.
- Sentences of a formalised definition or theorem in no row: 123.
- Rows with no sentence of the paper: 0.
- Declarations with a quotation and no difference, which are not rows: 198.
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

## Quotations not in the paper

- `Grassroots/Calculus/Activity.lean:243` `Grassroots.Calculus.exists_activity`: "Every set   of persons has an activity under   in which each agent of   is a
participant.  By Lemma (Extension) a correct run extends the following run.  Each agent of  
undertakes   and its supercontracts, the supercontracts first."
- `Grassroots/Calculus/Activity.lean:297` `Grassroots.Calculus.activity_interleaving`: "By item 1 of Theorem (Grassroots), an interleaving of an activity under   over   and an
activity under   over   is an activity under   over  ."
- `Grassroots/Calculus/Language.lean:33` `Grassroots.Calculus.Fact`: "a place of a condition may have   in place of a name"
- `Grassroots/Calculus/Language.lean:61` `Grassroots.Calculus.PAct`: "A sentence   is a parametric act,"
- `Grassroots/Calculus/Realising.lean:16` `Grassroots.Calculus.undertakePhrase`: "The phrase  , of every vocabulary, has the atom  ."
- `Grassroots/Calculus/Realising.lean:42` `Grassroots.Calculus.Lexicon.Wf`: "The phrase  , of every vocabulary, has the atom  ."
- `Grassroots/Calculus/Realising.lean:147` `Grassroots.Calculus.Lexicon.effOf`: "has the fact of each   and, for each  ,   followed by the
fact of  ."
- `Grassroots/Calculus/Realising.lean:153` `Grassroots.Calculus.Lexicon.condOf`: "has the fact of each   and, for each  ,   followed by the fact of
 ."
- `Grassroots/Calculus/Realising.lean:204` `Grassroots.Calculus.Lexicon.impOf`: "The implication of the parametric act   is   guarded
by  , named  ."
- `Grassroots/Calculus/Records.lean:153` `Grassroots.Calculus.records`: "Let   be a finite run of   over  , and   such that each act
taken in   has all its participants in   or none.  Each local state of an agent of   at the
end of   records only agents of  ."
- `Grassroots/Calculus/VolitionGuarded.lean:304` `Grassroots.Calculus.Run.good`: "By Lemma (Records), with   for   and for  , the local states of each state of a run of
  over   are in  ."
- `Grassroots/Calculus/Wards.lean:99` `Grassroots.Calculus.wardAct`: "The ground instance of Ward acquaint with   for Wendy, a guardian of   that is a person
for Alice and   for Bob"
- `Grassroots/Calculus/Wards.lean:258` `Grassroots.Calculus.wardsAct`: "Wards acquaint with   for Wendy,   for Will,   for Alice and   for Bob"
- `Grassroots/Calculus/Wards.lean:414` `Grassroots.Calculus.exists_correct_taking`: "By Lemma (Extension) the extended run is a prefix of a correct
run."
- `Grassroots/Calculus/Wards.lean:535` `Grassroots.Calculus.ward_person_key`: "Take the ground instance of Ward acquaint with   for Wendy, a guardian of   that is a
person for Alice and   for Bob.  Its body holds, each literal of its head changes the
configuration, and it is guarded by the guardian and  .  The proof of item 2 applies from
here."
- `Grassroots/Calculus/Wards.lean:571` `Grassroots.Calculus.wards_key`: "Extend   as in the proof of item 2 by Acquaint of   and  , then by a Will for each of
  and   of the volition of Wards acquaint with   for Wendy,   for Will,   for Alice and
  for Bob, and then by that act.  Its body holds and each literal of its head changes the
configuration, since Acquaint changes no local state of   or  ."
- `Grassroots/Calculus/Wards.lean:733` `Grassroots.Calculus.meet_of_key`: "Let   be as in the proof of Corollary (Grassroots contracts)"

## Sentences in no row

### Definition (Syntax), `def:syntax`, sections/01b-contract-object.tex:6

- sections/01b-contract-object.tex:6: \textbf{Terms, atoms and literals.}  Variables are written $x, y, z, \ldots$, and each occurrence of the \emph{anonymous variable} $\_$ is a different variable.
- sections/01b-contract-object.tex:7: A \emph{constant} is an integer, a rational number or a string.
- sections/01b-contract-object.tex:7: With $f$ a functor and $\varphi$ a predicate, of arity $k$:
- sections/01b-contract-object.tex:7: \begin{tabular}{@{}l@{\quad}r@{\ }c@{\ }l@{}}
\emph{term} & $t$ & $::=$ & $x \mid \_ \mid \textit{constant} \mid f(t_1, \ldots, t_k)$\\
\emph{atom} & $s$ & $::=$ & $\varphi(t_1, \ldots, t_k)$\\
\emph{agent literal} & $\ell$ & $::=$ & $x{:}s \mid \neg x{:}s$\\
\emph{implication} & $C$ & $::=$ & $H \leftarrow B$ \textit{guarded by} $Q$
\end{tabular}
- sections/01b-contract-object.tex:13: In an agent literal, $x$ is a variable over agents, and $x{:}s$ is an \emph{agent atom}.
- sections/01b-contract-object.tex:14: In a \emph{volition-guarded implication} $C$, or \emph{implication}, the \emph{head} $H$ is a finite nonempty set of agent literals and the \emph{body} $B$ a finite set of agent literals, with the anonymous variable only in $B$.
- sections/01b-contract-object.tex:14: Each occurrence of the anonymous variable is existentially quantified within its atom, and every other variable is universally quantified.
- sections/01b-contract-object.tex:14: The \emph{agents} of $C$ are the variables $x$ of its literals $x{:}s$ and $\neg x{:}s$, and its \emph{guards} are the set $Q$ of agents of $C$, which may be empty.
- sections/01b-contract-object.tex:14: An agent atom of $H$ is a \emph{head atom}, and an agent atom of $B$ a \emph{body atom}.
- sections/01b-contract-object.tex:14: If $Q$ is not empty, an agent of $C$ that is not a guard and does not occur in $B$ is \emph{created} by $C$.
- sections/01b-contract-object.tex:14: \textbf{Predicates and types.}  A predicate is declared \emph{primitive} or \emph{computable}, and a primitive predicate may be declared \emph{reflexive}, \emph{persistent} or \emph{functional}.
- sections/01b-contract-object.tex:15: A computable predicate may be declared \emph{functional}.
- sections/01b-contract-object.tex:15: Terms, atoms and implications are typed, with the types of Typed GLP~\cite{shapiro2026types}.
- sections/01b-contract-object.tex:15: A variable of a type that includes an agent is an \emph{agent variable}, and a type with no recursion or parameters is an \emph{answer type}.
- sections/01b-contract-object.tex:15: \textbf{Well-formed implications.}  An implication $C = H \leftarrow B$ \textit{guarded by} $Q$ is \emph{well-formed} if:
- sections/01b-contract-object.tex:18: \emph{Head.}  Each literal of $H$ is of a primitive predicate.
- sections/01b-contract-object.tex:18: No literal of $H$ is $x{:}\varphi(x)$ or $\neg x{:}\varphi(x)$ for a reflexive predicate $\varphi$, and no literal $\neg x{:}s$ of $H$ is of a persistent predicate.
- sections/01b-contract-object.tex:19: \emph{Deletion.}  $B$ has $x{:}s$ for each literal $\neg x{:}s$ of $H$.
- sections/01b-contract-object.tex:20: \emph{Functional.}  For each head atom $x{:}\varphi(t_1, \ldots, t_k, v)$ of a functional predicate $\varphi$, $H$ has no other atom of $\varphi$ at $x$, and $B$ has $\neg x{:}\varphi(t_1, \ldots, t_k, \_)$ if $C$ does not create $x$.
- sections/01b-contract-object.tex:21: \emph{Computable atoms.}  No computable atom of $C$ has an anonymous variable.
- sections/01b-contract-object.tex:22: \emph{No guard.}  If $Q$ is empty, each agent of $C$ has a literal in $H$.
- sections/01b-contract-object.tex:23: \emph{Guard.}  If $Q$ is not empty, each variable of $H$ is of an answer type.
- sections/01b-contract-object.tex:24: \emph{Initiator.}  The variables \emph{given by} an agent $x$ are defined inductively.
- sections/01b-contract-object.tex:24: A variable is given by $x$ if it occurs in a primitive body atom of $x$ or, if $x \in Q$, in $H$.
- sections/01b-contract-object.tex:24: The last argument of a functional computable body atom of $x$ is also given by $x$ if each variable of the other arguments of that atom is given by $x$.
- sections/01b-contract-object.tex:24: An agent $x$ of $C$ is an \emph{initiator} if each other universally quantified variable is given by $x$.
- sections/01b-contract-object.tex:24: $C$ has an initiator.
- sections/01b-contract-object.tex:24: If $Q$ is not empty, an initiator is in $Q$.
- sections/01b-contract-object.tex:25: \emph{Agent provenance.}  Each agent variable in a head atom is an agent of $C$ or occurs in a primitive body atom.
- sections/01b-contract-object.tex:26: \emph{Volition.}  The \emph{graph} of $C$ has its agents as vertices, with an edge between $u$ and $v$ if $v$ occurs in a primitive body atom of $u$.
- sections/01b-contract-object.tex:26: It is connected, or each of its connected components has a guard or an agent that $C$ creates.
- sections/01b-contract-object.tex:27: \textbf{Introduction.}  An implication with agents $x$ and $y$, both its guards, and with body $x{:}\mathit{person}, y{:}\mathit{person}$ is \emph{introductory} if its head has only atoms, with $y$ in each head atom of $x$ and $x$ in each head atom of $y$.
- sections/01b-contract-object.tex:28: An implication $C'$ \emph{augments} an implication $C$ if the head, the body and the guards of $C'$ include those of $C$ and, for each agent $x$ of $C$, $C'$ creates $x$ if and only if $C$ creates $x$.
- sections/01b-contract-object.tex:28: \textbf{Contracts.}  A finite set of predicate declarations with a finite set of well-formed implications is a \emph{well-formed contract} $G$, a \emph{subcontract} of well-formed contracts $G_1, \ldots, G_k$, $k \ge 0$, if:
- sections/01b-contract-object.tex:31: Its implications are of the predicates that it declares, of the predicates of $G_1, \ldots, G_k$ and of $\mathit{undertake}$.
- sections/01b-contract-object.tex:31: The head of each has only literals of predicates that it declares and of $\mathit{undertake}$, and the head literals of one implication of $G_1, \ldots, G_k$ that it augments, with its variables renamed.
- sections/01b-contract-object.tex:32: It declares $\mathit{person}$, a primitive predicate with no arguments, and $k = 0$; or it does not declare $\mathit{person}$, and $k \ge 1$.
- sections/01b-contract-object.tex:33: It has a name and each of its implications has a name, a name being a string.
- sections/01b-contract-object.tex:33: Each of its implications has an \emph{origin}, a name of a contract and an implication that it augments.
- sections/01b-contract-object.tex:33: An introductory implication is in its own origin and in the origin of no other implication.
- sections/01b-contract-object.tex:33: Each predicate that it declares, other than $\mathit{person}$, has an \emph{origin}, a contract that declares it.
- sections/01b-contract-object.tex:34: No head of its implications has an atom of $\mathit{person}$.
- sections/01b-contract-object.tex:34: A head atom of $\mathit{undertake}$, a persistent primitive predicate that no contract declares, is $x{:}\mathit{undertake}(t)$ with $t$ of the type contract and $x$ not a guard, in an implication with guards.
- sections/01b-contract-object.tex:35: A subcontract of a subcontract of a contract is a subcontract of that contract.
- sections/01b-contract-object.tex:36: The contracts that $G$ is a subcontract of are its \emph{supercontracts}, and its \emph{predicates} are those that it declares and those of its supercontracts.
- sections/01b-contract-object.tex:36: A well-formed contract is \emph{syntactically grassroots} if it or one of its supercontracts has an introductory implication.
- sections/01b-contract-object.tex:36: \textbf{Sets of contracts.}  $\mathcal{G}$ is a set of well-formed contracts such that:
- sections/01b-contract-object.tex:39: Each contract of $\mathcal{G}$ has a string, its \emph{canonical text}, and no two have the same canonical text.
- sections/01b-contract-object.tex:39: The canonical texts of the contracts of $\mathcal{G}$ are the values of the type \emph{contract}.
- sections/01b-contract-object.tex:40: $\mathcal{G}$ has each supercontract of each of its contracts.
- sections/01b-contract-object.tex:41: Each predicate that a contract of $\mathcal{G}$ declares, other than $\mathit{person}$, is a pair of the canonical text of that contract and a name.
- sections/01b-contract-object.tex:42: The \emph{implied undertaking} of a contract $G$ of $\mathcal{G}$, with canonical text $T$, is the implication $x{:}\mathit{undertake}(T) \leftarrow x{:}\mathit{person}, x{:}\mathit{undertake}(T_1), \ldots, x{:}\mathit{undertake}(T_k)$ \textit{guarded by} $x$.
- sections/01b-contract-object.tex:43: Here $T_1, \ldots, T_k$ are the canonical texts of the supercontracts of $G$.
- sections/01b-contract-object.tex:43: The \emph{implications of} $G$ \emph{in} $\mathcal{G}$ are its implied undertaking, with the name of $G$ and itself as its origin, and its implications, the head of each having also $x{:}\mathit{undertake}(T), x{:}\mathit{undertake}(T_1), \ldots, x{:}\mathit{undertake}(T_k)$ for each agent $x$ that it creates.
### Definition (Operational semantics), `def:semantics`, sections/01b-contract-object.tex:77

- sections/01b-contract-object.tex:77: Let $\mathcal{G}$ be as in Definition~\ref{def:syntax}, $\Pi$ a countably infinite set of agents, countably many of them \emph{persons} and countably many not, and $P \subset \Pi$ finite and nonempty.
- sections/01b-contract-object.tex:78: \textbf{Configurations.}  A \emph{ground term} is an agent of $\Pi$, a constant, or a compound term of ground terms, and an atom of ground terms is a \emph{ground atom}.
- sections/01b-contract-object.tex:79: A finite set of ground primitive atoms with at most one atom $\varphi(t_1, \ldots, t_k, v)$ of each functional predicate $\varphi$ for each $t_1, \ldots, t_k$ is a \emph{local state}, and the empty set is the \emph{initial local state}.
- sections/01b-contract-object.tex:79: A function $c$ from $P$ to local states is a \emph{configuration} over $P$, with $c_p$ the local state of $p \in P$.
- sections/01b-contract-object.tex:79: \textbf{Acts.}  A \emph{ground instance} $g$ of an implication $C$ has a well-typed value, an agent or a ground term, for each universally quantified variable of $C$.
- sections/01b-contract-object.tex:80: Its \emph{head}, its \emph{body}, its \emph{guards}, its \emph{participants} and the agents it \emph{creates} are the head, the body, the guards, the agents and the agents created by $C$, with these values.
- sections/01b-contract-object.tex:80: Its literals are $p{:}s$ and $\neg p{:}s$, with $p$ an agent and $s$ an atom, which is ground if it has no existentially quantified variable.
- sections/01b-contract-object.tex:80: It is \emph{proper} if no two variables over agents have the same value.
- sections/01b-contract-object.tex:80: A proper ground instance of an implication of $G$ in $\mathcal{G}$, taken with $G$, is an \emph{act} of $G$.
- sections/01b-contract-object.tex:80: \textbf{Truth.}  A computable predicate has an algorithm that determines, for each agent $p$ and each of its ground atoms, whether the atom is true of $p$.
- sections/01b-contract-object.tex:81: If the predicate is functional, at most one of its ground atoms $\varphi(t_1, \ldots, t_k, v)$ is true of $p$ for each $t_1, \ldots, t_k$.
- sections/01b-contract-object.tex:81: The \emph{model} of an agent $p$ in a configuration $c$ is $c_p$ with the atom $\varphi(p)$ for each reflexive predicate $\varphi$, and with $\mathit{person}$ if $p$ is a person.
- sections/01b-contract-object.tex:81: A primitive atom is \emph{true} in a model if it has an instance in the model.
- sections/01b-contract-object.tex:81: An atom is \emph{true at} $p$ in $c$ if it is primitive and true in the model of $p$ in $c$, or computable and true of $p$.
- sections/01b-contract-object.tex:81: Let $h$ and $b$ be the head and the body of a ground instance with participants in $P$, and $c$ a configuration over $P$.
- sections/01b-contract-object.tex:83: $c \models b$, and $b$ \emph{holds} in $c$, if $s$ is true at $p$ in $c$ for each $p{:}s \in b$, and is not for each $\neg p{:}s \in b$.
- sections/01b-contract-object.tex:84: A literal $p{:}s$ of $h$ \emph{changes} $c$ if $s \notin c_p$, and a literal $\neg p{:}s$ of $h$ changes $c$ if $s \in c_p$.
- sections/01b-contract-object.tex:85: If $b$ holds in $c$ and each literal of $h$ changes $c$, then $c \oplus h$ is the configuration over $P$ that $h$ \emph{produces} from $c$.
- sections/01b-contract-object.tex:85: In it the local state of each $p$ is $c_p$ with $s$ added for each $p{:}s \in h$ and $s$ removed for each $\neg p{:}s \in h$.
- sections/01b-contract-object.tex:86: \textbf{Undertaking.}  An agent $p$ \emph{has undertaken} a contract $G$ of $\mathcal{G}$, with canonical text $T$, in $c$ if $c_p$ has $\mathit{undertake}(T)$.
- sections/01b-contract-object.tex:87: It \emph{undertakes} the terms of $G$ by an act with $p{:}\mathit{undertake}(T)$ in its head.
- sections/01b-contract-object.tex:87: An act of $G$ is \emph{ready} in $c$ if:
- sections/01b-contract-object.tex:89: Its body holds in $c$, and each literal of its head changes $c$.
- sections/01b-contract-object.tex:90: Each of its participants has undertaken $G$ in $c$, or undertakes its terms by the act.
- sections/01b-contract-object.tex:91: Each agent that it creates is not a person, and has the empty local state in $c$.
- sections/01b-contract-object.tex:92: For each atom $p{:}\mathit{undertake}(T')$ of its head, with $T'$ the canonical text of a contract $G'$ of $\mathcal{G}$, $p$ has undertaken the supercontracts of $G'$ in $c$ or undertakes their terms by the act.
- sections/01b-contract-object.tex:92: If $p$ neither guards the act nor is created by it, then $p$ is not a person and has undertaken $G$ in $c$.
- sections/01b-contract-object.tex:93: \textbf{Volitions and states.}  The pair $\langle A \vdash h \rangle$ is the \emph{volition} of an act with participants $A$ and head $h$.
- sections/01b-contract-object.tex:94: It is a volition \emph{over} $P$ if $A \subseteq P$ and the atoms of $h$ have only agents of $P$.
- sections/01b-contract-object.tex:94: Let $W$ be a finite set of pairs $(p, i)$ of a person $p \in P$ and a volition $i = \langle A \vdash h \rangle$ over $P$ with $p \in A$.
- sections/01b-contract-object.tex:94: A configuration $c$ over $P$ with $W$ is a \emph{state} $(c, W)$ of $\mathcal{G}$ over $P$.
- sections/01b-contract-object.tex:94: The volitions of $W_p = \{i : (p, i) \in W\}$ are \emph{willed for} $p$.
- sections/01b-contract-object.tex:94: In the \emph{initial state} of $\mathcal{G}$ over $P$ each local state is empty and $W$ is empty.
- sections/01b-contract-object.tex:94: \textbf{Transitions.}  A \emph{transition} of $\mathcal{G}$ over $P$ is between two states of $\mathcal{G}$ over $P$, by one of three rules, with its label on the arrow:
\[\textit{Will}\quad\frac{i = \langle A \vdash h \rangle \text{ a volition over } P \qquad p \in A \text{ a person} \qquad (p, i) \notin W}{(c, W) \xrightarrow{\;p + i\;} (c, W \cup \{(p, i)\})}\]
\[\textit{Unwill}\quad\frac{(p, i) \in W}{(c, W) \xrightarrow{\;p - i\;} (c, W \setminus \{(p, i)\})}\]
\[\textit{Act}\quad\frac{\begin{array}{c}g \text{ an act of } G \in \mathcal{G} \text{ with participants in } P, \text{ head } h, \text{ guards } Q \text{ and volition } i\\ g \text{ ready in } c \qquad (q, i) \in W \text{ for each } q \in Q\end{array}}{(c, W) \xrightarrow{\;g\;} (c \oplus h, \{(p, j) \in W : j \ne i\})}\]
An act \emph{may be taken} in a state if the premises of Act hold of it.
- sections/01b-contract-object.tex:99: The transition by Act \emph{takes} the act, and transitions that take different acts are different.
- sections/01b-contract-object.tex:99: \textbf{Runs.}  A finite or infinite sequence of transitions of $\mathcal{G}$ over $P$ from the initial state of $\mathcal{G}$ over $P$ is a \emph{run} of $\mathcal{G}$ over $P$.
- sections/01b-contract-object.tex:100: A volition is \emph{enabled} in a state if an act with that volition may be taken in it.
- sections/01b-contract-object.tex:100: A run is \emph{correct} if it has no suffix in every state of which some volition is enabled and in which no act with that volition is taken; the last state of a finite run is a suffix of it.
- sections/01b-contract-object.tex:100: A \emph{run} of a contract $G$ of $\mathcal{G}$ over $P$ is a run over $P$ of $G$ with its supercontracts.
### Observation (Consent), `obs:consent`, sections/01b-contract-object.tex:111

- sections/01b-contract-object.tex:111: \label{obs:consent}
If $p$ is a person, it guards the act or has undertaken its contract when the act is taken.
### Observation (First act), `obs:first-act`, sections/01b-contract-object.tex:118

- sections/01b-contract-object.tex:118: \label{obs:first-act}
The first act of the run with the participant $p$ is guarded by $p$ if $p$ is a person, and creates $p$ otherwise.
### Lemma (Functional predicates), `lem:functional`, sections/01b-contract-object.tex:127

- sections/01b-contract-object.tex:127: \label{lem:functional}
Each local state of $c'$ has at most one atom $\varphi(t_1, \ldots, t_k, v)$ for each $t_1, \ldots, t_k$.
### Observation (Persons), `obs:persons`, sections/01b-contract-object.tex:136

- sections/01b-contract-object.tex:136: \label{obs:persons}
In each configuration of a run of $\mathcal{G}$, each agent that is argument $j$ of an atom of $\psi$ in a local state is a person.
### Definition (Implication of an act, act of an implication), `def:act`, sections/01b2-realising.tex:6

- sections/01b2-realising.tex:6: \label{def:act}
The \emph{implication of the parametric act} `$N$: $P$ may jointly $E$, provided $K$.' is $H \leftarrow B$ \textit{guarded by} $P$, named $N$.
- sections/01b2-realising.tex:7: $H$ has the agent atom of each fact of $E$, negated if the fact follows `no longer'.
- sections/01b2-realising.tex:7: $B$ has the agent atom of each fact of $K$, negated if the fact follows `not'.
- sections/01b2-realising.tex:7: Let $H \leftarrow B$ \textit{guarded by} $Q$ be an implication named $N$.
- sections/01b2-realising.tex:7: The \emph{parametric act of the implication} is `$N$: $Q$ may jointly $E$, provided $K$.'
- sections/01b2-realising.tex:7: $E$ has the fact of each $x{:}s \in H$ and, for each $\neg x{:}s \in H$, `no longer' followed by the fact of $x{:}s$.
- sections/01b2-realising.tex:7: $K$ has the fact of each $x{:}s \in B$ and, for each $\neg x{:}s \in B$, `not' followed by the fact of $x{:}s$.
### Definition (The two maps), `def:maps`, sections/01b2-realising.tex:12

- sections/01b2-realising.tex:12: \label{def:maps}
For a contract $T$ in the grassroots language, $\lambda(T)$ is the well-formed contract with the declarations of the predicates of the vocabulary of $T$ and with the implications of the acts of the full text of $T$ as its implications, each with the name of the contract and the implication of the act of its origin as its origin.
- sections/01b2-realising.tex:13: If $T$ is a subcontract of $T'$, then $\lambda(T)$ is a subcontract of $\lambda(T')$.
- sections/01b2-realising.tex:13: For a well-formed contract $G$ and a vocabulary in which each atom of $G$ is the agent atom of a fact, $\varepsilon(G)$ is the set of the parametric acts of its implications, each with the contract that its origin names and the parametric act of the implication of its origin as its origin.
- sections/01b2-realising.tex:13: If $G$ is a subcontract of $G'$, then $\varepsilon(G)$ is a subcontract of $\varepsilon(G')$.
### Proposition (A contract and its implications), `prop:maps`, sections/01b2-realising.tex:16

- sections/01b2-realising.tex:16: \label{prop:maps}
$\varepsilon(\lambda(T))$ is the full text of $T$ for every contract $T$ in the grassroots language, and $\lambda(\varepsilon(G)) = G$ for every well-formed contract $G$ that declares the predicates of the vocabulary and no other.
- sections/01b2-realising.tex:17: Hence $T$ and $T'$ with the same vocabulary are equivalent if and only if $\lambda(T) = \lambda(T')$.
### Definition (Activity), `def:activity`, sections/01d-grassroots.tex:4

- sections/01d-grassroots.tex:4: \label{def:activity}
The acts that a run takes, in their order, are its \emph{speech acts}.
- sections/01d-grassroots.tex:5: Let $G \in \mathcal{G}$.
- sections/01d-grassroots.tex:5: The subsequence of a sequence of acts that has the acts of $G$ and of its supercontracts, the acts with a predicate of $G$ in their heads, and the acts that create an agent, is its \emph{projection on $G$}.
- sections/01d-grassroots.tex:5: The projection also has the acts by which an agent undertakes the terms of a contract of $\mathcal{G}$.
- sections/01d-grassroots.tex:5: The projection on $G$ of the speech acts of a correct run of $\mathcal{G}$ over $P \subset \Pi$ is an \emph{activity under $G$} over $P$.
- sections/01d-grassroots.tex:5: Its \emph{participants} are the participants of its acts of $G$.
- sections/01d-grassroots.tex:5: Two agents \emph{interact} in it if it has an act of $G$ or of a supercontract of $G$ with both as participants, which each of them that is a person guards.
- sections/01d-grassroots.tex:5: The subsequence of the speech acts of a run of $\mathcal{G}$ over $P$ that have an agent $p$ as a participant is the \emph{activity of $p$} in the run.
- sections/01d-grassroots.tex:5: A local state \emph{records} the agents that occur in its atoms.
### Observation (Local state), `obs:local-state`, sections/01d-grassroots.tex:12

- sections/01d-grassroots.tex:12: \label{obs:local-state}
The local state of $p$ after $t$ is its local state before $t'$.
### Observation (Participants are persons), `obs:one-kind`, sections/01d-grassroots.tex:53

- sections/01d-grassroots.tex:53: \label{obs:one-kind}
Each participant of an activity under a contract of $\mathcal{G}$ is a person.
### Proposition (Wards), `prop:wards`, sections/01d-grassroots.tex:76

- sections/01d-grassroots.tex:76: \label{prop:wards}
An interleaving of the two activities is a prefix of an activity in which $p$ and $q$ interact.
### Lemma (A guard on each side), `lem:sides`, sections/appendix-grassroots-proofs.tex:57

- sections/appendix-grassroots-proofs.tex:57: \label{lem:sides}
An act of a contract of $\mathcal{G}$ with a participant in $P$ and a participant in $P'$ whose body holds in $c$ has, in each of $P$ and $P'$, a guard or only participants that it creates.
