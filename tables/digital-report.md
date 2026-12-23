# The rows of Grassroots Contracts: The Digital Sphere

The paper: `EShapiro2/DigitalRealisation-of-Grassroots-Contracts` at `3d22ca37732a536dea0c97b8db05e8c5462bc9d1`.  The formalisation: `EShapiro2/Lean-Grassroots` at `2653d9ea4713767dec596217f51fdb137de01ad3`.

- Rows: 0.
- Definitions and theorems of the paper: 6, of them not formalised: 1.
- Quotations not in the paper: 4.
- Sentences of a formalised definition or theorem in no row: 30.
- Rows with no sentence of the paper: 0.
- Declarations with a quotation and no difference, which are not rows: 64.
- Rows with a difference of no kind: 0.

## Not formalised

- `def:minors`: Section 4, Definition (Control): not in the plan

## Quotations not in the paper

- `Grassroots/Digital/Acts.lean:192` `Grassroots.Digital.Sphere.DMayBeTaken`: "as in Definition
(Digital acts)"
- `Grassroots/Digital/Acts.lean:202` `Grassroots.Digital.Sphere.DStep`: "The runs of   over   are from it by the rules Will, Unwill and Act of the Calculus.
Act is of the acts of   over  ; in it, ready is as in Definition (Digital acts), and
  is in place of  .  Will is of the volition   of an act of   over  ."
- `Grassroots/Digital/Contracts.lean:57` `Grassroots.Digital.Sphere.proxyContract`: "Digital Proxy declares the primitive predicates   and  , the second
functional.  Its supercontract is Digital Identity, and it has the one implication of Appoint."
- `Grassroots/Digital/Realisation.lean:138` `Grassroots.Digital.Sphere.DRun.lift`: "So D1 holds of   in
 , and   is ready in   by Lemma (Projection), with   for each guard   of it."

## Sentences in no row

### Definition (Digital contracts), `def:digital-contracts`, main.tex:180

- main.tex:180: \label{def:digital-contracts}
For each $G \in \mathcal{G}$, \emph{Digital} $G$ has the predicate declarations and the implications of $G$, and its supercontracts are Digital $G'$ for each supercontract $G'$ of $G$.
- main.tex:181: The origin of a predicate or of an implication of Digital $G$ is its origin in $G$, with Digital $G'$ for each contract $G'$.
- main.tex:181: \emph{Digital Proxy} declares the primitive predicates $\mathit{proxy}$ and $\mathit{proxy\_of}$, the second functional: $x$ has $m$ as a digital proxy $= \mathit{proxy}(x,m)$, and $m$ is the digital proxy of $x$ $= \mathit{proxy\_of}(m,x)$.
- main.tex:181: Its supercontract is Digital Identity, and it has the one implication of \emph{Appoint}, Digital Proxy:1, which creates $m$:
\[x{:}\mathit{proxy}(m),\; m{:}\mathit{proxy\_of}(x) \;\leftarrow\; x{:}\mathit{person} \textit{ guarded by } x.\]
$\mathcal{G}^D$ is the set of Digital Proxy and the contracts Digital $G$ for $G \in \mathcal{G}$.
- main.tex:183: Let $T$ be the canonical text of Digital $G$ and $T'$ the canonical text of $G$, for $G \in \mathcal{G}$.
- main.tex:183: In $\mathcal{G}^D$ the values of the type contract are the canonical texts of the contracts Digital $G$, for $G \in \mathcal{G}$.
- main.tex:183: The canonical text of Digital Proxy is a term of the head of Appoint only.
- main.tex:183: The map $\mu$ carries $T$ to $T'$ in each term of the type contract of each atom, also inside a compound term.
- main.tex:183: A predicate that Digital $G$ declares, other than $\mathit{person}$, is the pair of $T$ and a name (S3 of the Calculus), and $\mu$ carries each atom of it to the atom of the pair of $T'$ and that name.
- main.tex:183: It is applied to local states and heads atom by atom.
- main.tex:183: We consider computable predicates such that a computable atom $s$ is true of an agent if and only if $\mu(s)$ is.
### Definition (Digital configurations, projection), `def:projection`, main.tex:188

- main.tex:188: \label{def:projection}
Let $c$ be a configuration over $P^h$.
- main.tex:189: A person $p$ of $P$ is \emph{represented} in $c$ if $\mathit{proxy}(h(p)) \in c_p$.
- main.tex:189: The \emph{reading} of $c$ is the configuration $\tilde{c}$ over $P$ with $\tilde{c}_p = c_{h(p)} \setminus \{\mathit{proxy\_of}(p), \mathit{undertake}(T_P)\}$ for each person $p$, with $T_P$ the canonical text of Digital Proxy, and $\tilde{c}_p = c_p$ for each other $p$.
- main.tex:189: The \emph{projection} $\alpha(c)$ of $c$ is the configuration $\mu(\tilde{c})$ over $P$.
### Definition (Digital acts), `def:digital-acts`, main.tex:192

- main.tex:192: \label{def:digital-acts}
An act $g$ of a contract of the digital sphere \emph{appoints} a person $p$ of $P$ if it creates $h(p)$ and its head has $p{:}\mathit{proxy}(h(p))$ and $h(p){:}\mathit{proxy\_of}(p)$, and also $h(p){:}\mathit{undertake}(T)$, for the canonical text $T$ of Digital Identity.
- main.tex:193: Let the participants of $g$ be agents of $P$ and the agents $h(p)$ of the persons $p$ that it appoints.
- main.tex:193: The \emph{reading} $\tilde{g}$ of $g$ is $g$ without its literals of $\mathit{proxy}$ and $\mathit{proxy\_of}$, and with $p$ in place of $h(p)$ in each other literal, for each $p$ that it appoints.
- main.tex:193: The act $g$ is \emph{ready} in a configuration $c$ over $P^h$ if:
- main.tex:195: Each person among its participants is represented in $c$ or appointed by $g$, and no person that $g$ appoints is represented in $c$.
- main.tex:196: R1 to R4 hold of $\tilde{g}$ in $\tilde{c}$, with the contract and the implication of $g$, and R3 of the agents of $P$ that $g$ creates.
- main.tex:197: Then $c \odot g$ is $c$ with two changes.
- main.tex:198: For each $p$ that $g$ appoints, $\mathit{proxy}(h(p))$ is added to $c_p$ and $\mathit{proxy\_of}(p)$ to $c_{h(p)}$.
- main.tex:198: For each $p{:}s$ of the head of $\tilde{g}$, $s$ is added to the local state of the place of $p$, and for each $\neg p{:}s$ it is removed from it.
- main.tex:198: The \emph{signers} of $g$ are the places of its participants in $P$ and the persons that it appoints.
- main.tex:198: The \emph{transaction} of $g$ has its contract and its ground instance, and its signers sign it, each with its private key.
### Lemma (Projection), `lem:projection`, main.tex:207

- main.tex:207: \label{lem:projection}
Let $c$ be a configuration of a run of $\mathcal{G}^D$ over $P^h$, $T$ the canonical text of Digital Identity, $g$ an act of $\mathcal{G}^D$ over $P^h$, and $\bar{g}$ the act that corresponds to it, with head $\bar{h}$.
- main.tex:210: A person $p$ of $P$ is represented in $c$ if and only if $\mathit{undertake}(T) \in \tilde{c}_p$, and $\tilde{c}_p$ is empty otherwise.
- main.tex:211: The act $g$ is ready in $c$ if and only if D1 holds of it in $c$ and $\bar{g}$ is ready in $\alpha(c)$, and then $\alpha(c \odot g) = \alpha(c) \oplus \bar{h}$.
### Theorem (Digital realisation), `thm:realisation`, main.tex:220

- main.tex:220: \label{thm:realisation}
The projection of a run of $\mathcal{G}^D$ over $P^h$ is a run of $\mathcal{G}$ over $P$, and the projection of a correct run is correct.
