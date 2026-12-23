# The rows of Volition-Guarded Multiagent Atomic Transactions

The paper: `EShapiro2/Grassroots-atomic-transactions` at `9a2957b17cc368a33ea11cd37ab687bf7ac1e851`.  The formalisation: `EShapiro2/Lean-Grassroots` at `2653d9ea4713767dec596217f51fdb137de01ad3`.

- Rows: 0.
- Definitions and theorems of the paper: 35, of them not formalised: 1.
- Quotations not in the paper: 25.
- Sentences of a formalised definition or theorem in no row: 96.
- Rows with no sentence of the paper: 0.
- Declarations with a quotation and no difference, which are not rows: 131.
- Rows with a difference of no kind: 0.

## Not formalised

- `proposition:bitcoin`: the appendix on Bitcoin: not in the plan

## Quotations not in the paper

- `Grassroots/VMAT/Coins.lean:25` `Grassroots.VMAT.GC.lot`: "A lot is a multiset of    -coins."
- `Grassroots/VMAT/Coins.lean:35` `Grassroots.VMAT.GC.IsSwap`: "Swap, over  :  ,  , provided   and
  are lots"
- `Grassroots/VMAT/Coins.lean:47` `Grassroots.VMAT.GC.IsPay`: "Pay, over  :  ,  , provided  ."
- `Grassroots/VMAT/Coins.lean:57` `Grassroots.VMAT.GC.IsRedeem`: "Redeem, over  :  ,  ,
provided   and  , a coin of any issuer  ."
- `Grassroots/VMAT/Coins.lean:84` `Grassroots.VMAT.GC.guardOf`: "Minting is guarded by the minter.  A swap is guarded by both parties.  Paying and redeeming
are guarded by the initiator."
- `Grassroots/VMAT/Coins.lean:126` `Grassroots.VMAT.GC.IsRedeem.isSwap`: "A redemption is also the swap of the same two coins."
- `Grassroots/VMAT/Coins.lean:135` `Grassroots.VMAT.GC.spec`: "The grassroots coins volition-guarded transactions."
- `Grassroots/VMAT/Coins.lean:140` `Grassroots.VMAT.GC.localStates`: "With local-states function mapping each   to the multisets of members of  ."
- `Grassroots/VMAT/Coins.lean:150` `Grassroots.VMAT.GC.rel`: "Equivalence   the least equivalence on their machine transactions that identifies Mint
transactions by the same agent of the same lot, Swap transactions between the same pair exchanging
the same lots, Pay transactions from the same payer to the same payee of the same number of coins,
and Redeem transactions by the same bearer from the same issuer taking a coin of the same
issuer."
- `Grassroots/VMAT/Coins.lean:174` `Grassroots.VMAT.GC.GCp`: "The grassroots coins protocol   is the protocol over the
volition-guarded transactions above."
- `Grassroots/VMAT/Coins.lean:426` `Grassroots.VMAT.GC.oblivious`: "Mint, Pay and Redeem are guarded by   and Swap by both participants, so every
volition-guarded transaction of two or more participants has a nonempty guard, and by Corollary
(Guarded Obliviousness),   is oblivious."
- `Grassroots/VMAT/Extending.lean:116` `Grassroots.VMAT.Protocol.interactive_of_extend`: "having  
as a prefix and containing an interaction between   and  , and by Lemma (Extension) it is a
prefix of a correct run."
- `Grassroots/VMAT/Extending.lean:246` `Grassroots.VMAT.vpSpec_of_guarded`: "In both platforms every transaction is guarded, so the condition of Definition (Volitional
Multiagent Transition System) on the closures of unguarded transactions holds."
- `Grassroots/VMAT/Protocols.lean:39` `Grassroots.VMAT.IsInterleavingBy`: "if   exists, then exactly one of: a  -step, or a  -step"
- `Grassroots/VMAT/SocialGraph.lean:50` `Grassroots.VMAT.SG.localStates`: "With local-states function  ."
- `Grassroots/VMAT/SocialGraph.lean:62` `Grassroots.VMAT.SG.rel`: "Equivalence   that identifies all befriend transactions of the same pair   with each
other and all unfriend transactions of the same pair with each other."
- `Grassroots/VMAT/SocialGraph.lean:96` `Grassroots.VMAT.SG.SGp`: "The grassroots social graph   is the protocol over
the befriend and unfriend volition-guarded transactions of the Introduction, with local-states
function   and equivalence  ."
- `Grassroots/VMAT/SocialGraph.lean:180` `Grassroots.VMAT.SG.graph_step`: "The graphs induced by two consecutive configurations in   are equal if the
step is a volition change, and otherwise differ by exactly one added or removed edge."
- `Grassroots/VMAT/SocialGraph.lean:248` `Grassroots.VMAT.SG.contained`: "The befriend and unfriend transactions are contained: each changes the friend sets of its
two participants by adding or removing each other."
- `Grassroots/VMAT/SocialGraph.lean:270` `Grassroots.VMAT.SG.oblivious`: "By Corollary (Guarded Obliviousness),   is oblivious."
- `Grassroots/VMAT/Transactions.lean:47` `Grassroots.VMAT.VGTrans`: "A volition-guarded multiagent atomic transaction over   is a pair   where
  is its guard."
- `Grassroots/VMAT/TransactionsBased.lean:72` `Grassroots.VMAT.tbProtocol`: "assigns to each   the multiagent transition
system  , where   and   are the  -closures of
  and of   restricted to  ."
- `Grassroots/VMAT/TransitionSystems.lean:50` `Grassroots.VMAT.TransSys.Safe`: "A computation is safe if   for every two consecutive states."
- `Grassroots/VMAT/Volitional.lean:323` `Grassroots.VMAT.enabled_classes`: "Let   be an agent configuration of the volitional multiagent
transition system induced by   over  , and  .  Then   is enabled in  
(Definition (Enabled)) if and only if the liveness class of the transitions whose inducing machine
transaction is in   is enabled in   (Definition (Transition System))."
- `Grassroots/VMAT/VolitionalProtocols.lean:79` `Grassroots.VMAT.vProtocol`: "assigns to each set of agents  
the volitional multiagent transition system   induced by   over  .  In
particular,   with agent state space  ."

## Sentences in no row

### Definition (Machine State, Configuration, Transaction, Volition-Guarded Multiagent Atomic Transaction), `definition:mt`, sections/transition-systems.tex:14

- sections/transition-systems.tex:14: \label{definition:mt} 
Given an arbitrary set $S$ of \temph{machine states}, with a designated \temph{initial state} $s_0 \in S$, and agents $Q \subset \Pi$, a \temph{machine configuration} over $Q$ is a member of $S^Q$, and a \temph{machine transaction} over \temph{participants} $Q$ is a pair $d\rightarrow d' \in (S^Q)^2$ such that $d\ne d'$; it is \temph{unary} if $|Q|=1$.
- sections/transition-systems.tex:15: Given such a machine transaction $t$, a \temph{volition-guarded multiagent atomic transaction} over $t$---henceforth, \temph{volition-guarded transaction}---is a pair $(t,Q')$ where $Q'\subseteq Q$ is its \temph{guard} and the members of $Q'$ are its \temph{guards}; it is \temph{unguarded} if $Q'=\emptyset$ and \temph{guarded} otherwise.
### Definition (Transaction Equivalence), `definition:equivalence`, sections/transition-systems.tex:22

- sections/transition-systems.tex:22: \label{definition:equivalence}
Given a set of machine transactions $M$, a \temph{transaction equivalence} is an equivalence relation $\sim$ on $M$ such that $t \sim t'$ implies $t$ and $t'$ have the same participants, and $M/{\sim}$ is countable.
- sections/transition-systems.tex:23: We write $[t]$ for the equivalence class of $t$ under $\sim$.
### Definition (Agent State and Configuration), `definition:agent-state`, sections/transition-systems.tex:30

- sections/transition-systems.tex:30: \label{definition:agent-state}
Given agents $P$, states $S$ with initial state $s_0$, a set of machine transactions $M$ each over its own participants $Q\subseteq P$ and $S$, and equivalence $\sim$ on $M$, an \temph{agent state} is a pair $(V,m)\in \calA = (2^{M/\sim} \times S)$ where  $V$ is its \temph{volitional state} and $m \in S$ its  \temph{machine state}.
- sections/transition-systems.tex:31: The \temph{initial agent state} is $(\emptyset,s_0)$.
- sections/transition-systems.tex:31: An \temph{agent configuration} $c$ over $P$, $S$, $M$, and $\sim$ is a member $c\in \calA^P$ in which $c^v_p \subseteq (M/{\sim})_p$ for every $p\in P$, where $(M/{\sim})_p$ denotes the classes in $M/{\sim}$ in which $p$ is a participant; we write $c^v_p$ for the volitional state and $c^m_p$ for the machine state of agent $p$ in $c$, and say that $p$ \temph{wills} a class $[t]$ in $c$ if $[t]\in c^v_p$.
### Definition (Volitional Transaction), `definition:vmat`, sections/transition-systems.tex:35

- sections/transition-systems.tex:35: \label{definition:vmat}
Given agents $P$, states $S$, machine transactions $M$ over $P$ and $S$, and equivalence $\sim$ on $M$:
- sections/transition-systems.tex:38: A \temph{volition change of agent $p\in P$} is a pair $c\rightarrow c'$ of agent configurations over $P$, $S$, $M$, and $\sim$ such that $c^v_p, c'{^v_p} \subseteq (M/{\sim})_p$ and $c^v_p \ne c'{^v_p}$, $c^m_p = c'{^m_p}$, and $c_r = c'_r$ for every $r\in P\setminus\{p\}$.
- sections/transition-systems.tex:39: A \temph{volitional machine transaction} induced by a volition-guarded transaction $(t,Q')$, for some $t= (d\rightarrow d')\in M$ over $Q'\subseteq Q\subseteq P$, is a pair $c\rightarrow c'$ of agent configurations over $P$, $S$, $M$, and $\sim$ such that $[t]\in c^v_q$ for every $q\in Q'$; $c^m_p = d_p$ and $c'{^m_p} = d'_p$ for every $p\in Q$; $c^m_p = c'{^m_p}$ for every $p\in P\setminus Q$; and $c'{^v_p} = c^v_p \setminus \{[t]\}$ for every $p\in P$.
- sections/transition-systems.tex:40: A \temph{volitional transaction} is a volition change or a volitional machine transaction.
### Definition (Volition-Guarded If-Then-Else Transaction, Then-Branch, Else-Branch), `definition:ite`, sections/transition-systems.tex:49

- sections/transition-systems.tex:49: \label{definition:ite}
Given machine states $S$, a \temph{volition-guarded if-then-else transaction} over a single participant $p\in\Pi$ is a triple $s\rightarrow s'\,;\,s''$ \temph{guarded by} $p$, with $s,s',s''\in S$, $s\ne s'$ and $s\ne s''$; the unary machine transaction $s\rightarrow s'$ is its \temph{then-branch} and $s\rightarrow s''$ its \temph{else-branch}.
### Definition (Else Transaction), `definition:else`, sections/transition-systems.tex:53

- sections/transition-systems.tex:53: \label{definition:else}
Given agents $P$, states $S$, machine transactions $M$ over $P$ and $S$, and equivalence $\sim$ on $M$, an \temph{else transaction} induced by a volition-guarded if-then-else transaction $s\rightarrow s'\,;\,s''$ guarded by $p\in P$, with $s\rightarrow s'\in M$, is a pair $c\rightarrow c'$ of agent configurations over $P$, $S$, $M$, and $\sim$ such that $[s\rightarrow s']\notin c^v_p$; $c^m_p = s$ and $c'{^m_p} = s''$; $c^m_q = c'{^m_q}$ for every $q\in P\setminus\{p\}$; and $c'{^v_q} = c^v_q$ for every $q\in P$.
### Definition (Transition System, Computation, Run, Safe, Live, Correct), `definition:ts`, sections/transition-systems.tex:82

- sections/transition-systems.tex:82: \label{definition:ts}\label{definition:liveness}
A \temph{transition system} is a tuple $TS=(S,s_0,T,{\sim})$, where:
- sections/transition-systems.tex:85: $S$ is an arbitrary non-empty set, referred to as the set of \temph{states}.
- sections/transition-systems.tex:86: Some $s_0\in S$ is the designated \temph{initial state}.
- sections/transition-systems.tex:87: $T\subseteq S^2$ is a set of \temph{correct transitions over} $S$, where each transition $t\in T$ is a pair $(s,s')$ of non-identical states $s\ne s'\in S$, also written as $t=s\rightarrow s'$.
- sections/transition-systems.tex:88: $\sim$ is a \temph{partial equivalence relation} on $T$: a symmetric and transitive relation on $T$, not necessarily reflexive.
- sections/transition-systems.tex:88: Its domain $\{t\in T : t\sim t\}$ is partitioned into countably many \temph{liveness classes} $T/{\sim}$; a transition outside the domain belongs to no class.
- sections/transition-systems.tex:89: A \temph{computation} of $TS$ is a (nonempty, potentially infinite) sequence of states $r= s_1,s_2,\cdots$; it is a \temph{run} of $TS$ if $s_1=s_0$.
- sections/transition-systems.tex:90: A \temph{prefix} of a computation is a finite initial segment of it.
- sections/transition-systems.tex:90: A computation $r= s_1,s_2,\ldots$ is \temph{safe}, also written $r\subseteq T$, if $s_i\rightarrow s_{i+1}\in T$ for every two consecutive states; and $s\xrightarrow{*}s'\subseteq T$ denotes the existence of a safe computation from $s$ to $s'$ (empty if $s=s'$).
- sections/transition-systems.tex:91: A class $[t]\in T/{\sim}$ is \temph{enabled} in a state $s$ if $s\rightarrow s'\in[t]$ for some $s'\in S$.
- sections/transition-systems.tex:92: A run $r$ is \temph{live} if no class $[t]\in T/{\sim}$ is enabled in every state of some suffix of $r$ with no member of $[t]$ occurring in the suffix.
- sections/transition-systems.tex:93: A run is \temph{correct} if it is safe and live.
### Lemma (Extension), `lemma:extension`, sections/transition-systems.tex:98

- sections/transition-systems.tex:98: \label{lemma:extension}
Every finite safe run of a transition system is a prefix of a correct run of it.
### Definition (Multiagent Transition System), `definition:dts-cd`, sections/transition-systems.tex:103

- sections/transition-systems.tex:103: \label{definition:dts-cd}
Given agents $P \subset \Pi$ and an arbitrary set $S$ of \temph{states} with a designated \temph{initial state} $s_0\in S$, 
a \temph{multiagent transition system} over $P$ and $S$ is a transition system $TS= (C,c_0,T,{\sim})$ with \temph{configurations} $C:= S^P$, \temph{initial configuration}  $c_0:= \{s_0\}^P$, \temph{transitions} $T\subseteq C^2$ a set of transactions over $P$ and $S$, and $\sim$ a partial equivalence on $T$.
### Definition (Transaction Closure), `definition:closure`, sections/transition-systems.tex:115

- sections/transition-systems.tex:115: \label{definition:closure}
Let $P\subset \Pi$, $S$ a set of machine states, and $C:=S^P$.
- sections/transition-systems.tex:116: For any transition or transaction $t = c\to c'$, we write $t_q := c_q\to c'_q$ and say $p$ is \temph{stationary} in $t$ if $c_p = c'_p$.
- sections/transition-systems.tex:117: For a machine transaction $t=(c\rightarrow c')$ over $S$ with participants $Q$, the \temph{$P$-closure of $t$}, $t{\uparrow}P$, is the set of transitions over $P$ and $S$ defined by:
$$
t{\uparrow}P := \begin{cases} \{ t' \in C^2  :
\forall q\in Q.(t_q = t'_q) \wedge \forall p\in P\setminus Q.(p\text{ is stationary in }t')\} & \text{if } Q\subseteq P \\
\emptyset & \text{otherwise}
\end{cases}
$$
If $M$ is a set of machine transactions, each $t\in M$ over some $Q$ and $S$, then the \temph{$P$-closure of $M$}, $M{\uparrow}P$, is the set of transitions over $P$ and $S$ defined by:
$$
M{\uparrow}P := \bigcup_{t\in M} t{\uparrow}P
$$
Given a relation ${\sim}$ on $M$, its \temph{$P$-closure} ${\sim}{\uparrow}P$ is the relation on $M{\uparrow}P$ with $\hat t \mathrel{({\sim}{\uparrow}P)} \hat t'$ iff $\hat t \in t{\uparrow}P$ and $\hat t' \in t'{\uparrow}P$ for some $t \sim t'$.
- sections/transition-systems.tex:129: A transition over $P$ is \temph{unary} if it lies in the $P$-closure of a unary transaction.
### Definition (Volitional Multiagent Transition System), `definition:vmts`, sections/transition-systems.tex:136

- sections/transition-systems.tex:136: \label{definition:vmts}
Let $P\subset \Pi$ be agents and $S$ machine states with initial state $s_0$.
- sections/transition-systems.tex:137: Let $R$ be a set of volition-guarded transactions and volition-guarded if-then-else transactions that includes the then-branch $(s\rightarrow s',\{p\})$ of every volition-guarded if-then-else transaction $s\rightarrow s'\,;\,s''$ guarded by $p$ in $R$.
- sections/transition-systems.tex:137: Let $T_R := \{t : (t,Q')\in R\text{ for some }Q'\}$ be the underlying machine transactions, and $\sim$ an equivalence on $T_R$, hence a partial equivalence in the sense of Definition~\ref{definition:ts}.
- sections/transition-systems.tex:137: Assume that:
- sections/transition-systems.tex:139: [(a)] every participant of every transaction in $R$ is in $P$;
- sections/transition-systems.tex:140: [(b)] no else-branch is in $T_R$;
- sections/transition-systems.tex:141: [(c)] volition-guarded if-then-else transactions with the same else-branch have $\sim$-equivalent then-branches, whose class is the class of the else-branch; and
- sections/transition-systems.tex:142: [(d)] two machine transactions of different classes, each the machine transaction of an unguarded transaction in $R$ or an else-branch, have disjoint $P$-closures.
- sections/transition-systems.tex:143: The \temph{volitional multiagent transition system induced by $(S,R,{\sim})$ over $P$} is the multiagent transition system $(\calA^P,c_0,T_V,{\sim_V})$ where:
- sections/transition-systems.tex:146: $\calA := 2^{T_R/\sim} \times S$ is the \temph{agent state space};
- sections/transition-systems.tex:147: $c_0 \in \calA^P$ is the \temph{initial agent configuration}, with $c_0{^v_p}=\emptyset$ and $c_0{^m_p}=s_0$ for every $p\in P$;
- sections/transition-systems.tex:148: $T_V$ consists of all transitions $e\to e'\in (\calA^P)^2$ of one of three forms: (\ia)~a \temph{volition change} of some $p\in P$ per Definition~\ref{definition:vmat}(1); (\ib)~a \temph{volitional machine transaction} induced by some volition-guarded transaction $(t,Q')\in R$ per Definition~\ref{definition:vmat}(2); or (\ic)~an \temph{else transaction} induced by some volition-guarded if-then-else transaction in $R$ per Definition~\ref{definition:else};
- sections/transition-systems.tex:149: $\sim_V$ relates two volitional machine transactions or else transactions whenever their inducing machine transactions are $\sim$-equivalent, where the inducing machine transaction of a volitional machine transaction induced by $(t,Q')$ is $t$ and that of an else transaction is the then-branch $s\rightarrow s'$ of its volition-guarded if-then-else transaction, and leaves every volition change outside its domain---so volition changes belong to no class and carry no liveness obligation.
### Definition (Enabled), `definition:enabled`, sections/transition-systems.tex:156

- sections/transition-systems.tex:156: \label{definition:enabled}
Given a set of volition-guarded transactions, each $(t,Q')$ with $t = d \rightarrow d'$ a machine transaction over some  $Q' \subseteq Q\subseteq P$ and $S$, and an equivalence $\sim$ on machine transactions: the volition-guarded transaction $(t,Q')$ is \temph{machine-enabled} in agent configuration $c$ over $P$ if $c^m_p = d_p$ for every $p \in Q$, and \temph{enabled} if in addition $[t] \in c^v_q$ for every $q \in Q'$.
- sections/transition-systems.tex:157: The else-branch of a volition-guarded if-then-else transaction $s\rightarrow s'\,;\,s''$ guarded by $p$ is \temph{enabled} in $c$ if $c^m_p = s$ and $[s\rightarrow s']\notin c^v_p$.
- sections/transition-systems.tex:157: An equivalence class $[t]$ is \temph{enabled} in $c$ if some volition-guarded transaction $(t',Q')$ with $t' \in [t]$ is enabled in $c$, or the else-branch of some volition-guarded if-then-else transaction with then-branch $t'\in[t]$ is enabled in $c$.
### Lemma (Enabled Classes), `lemma:enabled-classes`, sections/transition-systems.tex:161

- sections/transition-systems.tex:161: \label{lemma:enabled-classes}
Let $c$ be an agent configuration of the volitional multiagent transition system induced by $(S,R,{\sim})$ over $P$, and $t\in T_R$.
- sections/transition-systems.tex:162: Then $[t]$ is enabled in $c$ (Definition~\ref{definition:enabled}) if and only if the liveness class of the transitions whose inducing machine transaction is in $[t]$ is enabled in $c$ (Definition~\ref{definition:ts}).
### Definition (Protocol), `definition:family`, sections/grassroots-protocols.tex:16

- sections/grassroots-protocols.tex:16: \label{definition:family}
A \temph{protocol} $\calF$ over a local-states function $S$ is a family of multiagent transition systems that has exactly one transition system $\calF(P) = (C(P),c_0(P),T(P),{\sim(P)})$ for every $P \subset \Pi$, with \temph{agent states} $\calA(P)$, configurations $C(P) := \calA(P)^P$, initial configuration $c_0(P)\in C(P)$, and partial equivalence $\sim(P)$ on $T(P)$ determined by the protocol, such that $P\subseteq P' \subset \Pi$ implies $\calA(P)\subseteq \calA(P')$ and $c_0(P)_p = c_0(P')_p$ for every $p\in P$.
### Definition (Interleaving), `definition:interleaving`, sections/grassroots-protocols.tex:22

- sections/grassroots-protocols.tex:22: \label{definition:interleaving}
Let $P, P' \subset \Pi$ be disjoint nonempty sets of agents, $r = c_0, c_1, \ldots$ a run of $\calF(P)$, and $r' = d_0, d_1, \ldots$ a run of $\calF(P')$.
- sections/grassroots-protocols.tex:23: An \temph{interleaving} of $r$ and $r'$ is a sequence $e_0, e_1, \ldots$ of configurations in $C(P \cup P')$ for which there exist non-decreasing sequences of indices $(i_k)_{k \geq 0}$ and $(j_k)_{k \geq 0}$ with $i_0 = j_0 = 0$ such that for every $k \geq 0$:
- sections/grassroots-protocols.tex:25: $(e_k)_p = (c_{i_k})_p$ for every $p \in P$,
- sections/grassroots-protocols.tex:26: $(e_k)_q = (d_{j_k})_q$ for every $q \in P'$,
- sections/grassroots-protocols.tex:27: if $e_{k+1}$ exists, then exactly one of:
  (\ia) $i_{k+1} = i_k + 1$ and $j_{k+1} = j_k$ (a $P$-step), or
  (\ib) $i_{k+1} = i_k$ and $j_{k+1} = j_k + 1$ (a $P'$-step).
- sections/grassroots-protocols.tex:30: Moreover, if $r$ is finite of length $n$ then $i_k = n$ for some $k$, and if $r$ is infinite then for every $m \ge 0$ there is a $k$ with $i_k = m$; likewise for $r'$ and $(j_k)$.
### Definition (Interaction, Interactive Run, First Interaction), `definition:first-interaction`, sections/grassroots-protocols.tex:36

- sections/grassroots-protocols.tex:36: \label{definition:first-interaction}
Let $Q\subset\Pi$.
- sections/grassroots-protocols.tex:37: For a configuration $c$ over $Q$ and $R\subseteq Q$, write $c|_R$ for the restriction of $c$ to $R$.
- sections/grassroots-protocols.tex:37: A transition $e\to e'$ of $\calF(Q)$ is an \temph{interaction between} $x\ne y\in Q$ if $e|_{\{x\}} \ne e'|_{\{x\}}$ and $e|_{\{y\}} \ne e'|_{\{y\}}$, and $e|_{\{x\}} \to e'|_{\{x\}}$ is not a transition of $\calF(\{x\})$ or $e|_{\{y\}} \to e'|_{\{y\}}$ is not a transition of $\calF(\{y\})$.
- sections/grassroots-protocols.tex:37: It is an \temph{interaction between} disjoint nonempty $P, P'\subseteq Q$ if it is an interaction between some $x\in P$ and some $y\in P'$.
- sections/grassroots-protocols.tex:37: A run $\hat r$ of $\calF(Q)$ is \temph{interactive between $P$ and $P'$} if some transition of $\hat r$ is an interaction between them; the \temph{first interaction} of $P$ and $P'$ in $\hat r$ is the first such transition.
### Definition (Oblivious, Interactive, Grassroots), `definition:grassroots`, sections/grassroots-protocols.tex:42

- sections/grassroots-protocols.tex:42: \label{definition:grassroots}
A  protocol $\calF$ is:
- sections/grassroots-protocols.tex:45: \temph{oblivious} if for every disjoint nonempty $P, P' \subset \Pi$,
    every interleaving of a correct run of $\calF(P)$ and a correct run of $\calF(P')$ is a correct run of $\calF(P\cup P')$.
- sections/grassroots-protocols.tex:47: \temph{interactive} if for every $Q\subset\Pi$ and disjoint nonempty $P, P' \subseteq Q$, every prefix of a correct run of $\calF(Q)$ containing no interaction between $P$ and $P'$ is a prefix of a correct run of $\calF(Q)$ that contains one.
- sections/grassroots-protocols.tex:48: \temph{grassroots} if it is oblivious and interactive.
### Definition (Interaction Graph, Instance, Coalescence), `definition:coalescence`, sections/grassroots-protocols.tex:59

- sections/grassroots-protocols.tex:59: \label{definition:coalescence}
Let $\calF$ be a protocol, $Q\subset\Pi$, and $r$ a prefix of a run of $\calF(Q)$.
- sections/grassroots-protocols.tex:60: The \temph{interaction graph} of $r$ has vertices $Q$ and an edge between $a\ne b\in Q$ whenever some transition of $r$ is an interaction between $a$ and $b$.
- sections/grassroots-protocols.tex:60: A nonempty $P\subseteq Q$ is an \temph{instance} in $r$ if it is a connected component of the interaction graph of $r$.
- sections/grassroots-protocols.tex:60: Disjoint nonempty $P, P'\subseteq Q$ \temph{coalesce} in a run $\hat r$ of $\calF(Q)$ if they are instances in some prefix of $\hat r$ and lie in one component of the interaction graph of a longer prefix of $\hat r$.
### Proposition (Coalescence), `proposition:coalescence`, sections/grassroots-protocols.tex:63

- sections/grassroots-protocols.tex:63: \label{proposition:coalescence}
Let $\calF$ be a grassroots protocol, $Q\subset\Pi$, and $P, P'\subseteq Q$ disjoint instances in a prefix $r$ of a correct run of $\calF(Q)$.
- sections/grassroots-protocols.tex:64: Then $r$ is a prefix of a correct run of $\calF(Q)$ in which $P$ and $P'$ coalesce.
### Definition (Transactions Over a Local-State Function), `definition:tblsf`, sections/grassroots-protocols.tex:78

- sections/grassroots-protocols.tex:78: \label{definition:tblsf}
Let $S$ be a local-states function.
- sections/grassroots-protocols.tex:79: A set of transactions $R$ is \temph{over $S$} if every transaction $t\in R$
is a multiagent transition over $Q$ and $S(P')$ for some $Q \subseteq P'\subset \Pi$.
- sections/grassroots-protocols.tex:81: Given such a set $R$ and $P\subset \Pi$,
$
R(P) := \{ t\in R : t \text{ is over } Q \text{ and } S(P'), Q \subseteq P'\subseteq P\}
$.
### Definition (Contained), `definition:contained`, sections/grassroots-protocols.tex:89

- sections/grassroots-protocols.tex:89: \label{definition:contained}
A set of transactions $R$ over a local-states function $S$ is \temph{contained} if for every $P\subset\Pi$, every $t = c\rightarrow c'$ in $R$ with participants $Q\subseteq P$ and $c\in S(P)^Q$ is in $R(P)$.
### Definition (Transactions-Based Protocol), `definition:mats-protocol`, sections/grassroots-protocols.tex:94

- sections/grassroots-protocols.tex:94: \label{definition:mats-protocol}
Let $S$ be a local-states function and $R$ a set of machine transactions over $S$, in which distinct transactions have disjoint $P$-closures for every $P\subset\Pi$, with transaction equivalence $\sim$ (Definition~\ref{definition:equivalence}).
- sections/grassroots-protocols.tex:95: The \temph{transactions-based protocol over $R$, $S$, and $\sim$} assigns to each $P\subset \Pi$ the multiagent transition system $\calF(P) := (S(P)^P,\{s_0\}^P,R(P){\uparrow}P,{\sim}{\uparrow}P)$, where $R(P){\uparrow}P$ and ${\sim}{\uparrow}P$ are the $P$-closures (Definition~\ref{definition:closure}) of $R(P)$ and of $\sim$ restricted to $R(P)$.
- sections/grassroots-protocols.tex:95: In particular $\calA(P) = S(P)$, monotone as Definition~\ref{definition:family} requires, $C(P) = S(P)^P$, and $c_0(P) = \{s_0\}^P$.
### Proposition (), `proposition:oblivious`, sections/grassroots-protocols.tex:100

- sections/grassroots-protocols.tex:100: \label{proposition:oblivious}
A transactions-based protocol over a contained set of transactions is oblivious provided that for every disjoint nonempty $P, P' \subset \Pi$,  no equivalence class whose transactions have participants spanning both $P$ and $P'$ is ever enabled in any interleaving of correct runs of $\calF(P)$ and $\calF(P')$.
### Definition (Volitional Transactions-Based Protocol), `definition:protocol-transactions`, sections/grassroots-protocols.tex:111

- sections/grassroots-protocols.tex:111: \label{definition:protocol-transactions}
Let $S$ be a local-states function and $R$ a set of volition-guarded transactions over $S$ with equivalence $\sim$.
- sections/grassroots-protocols.tex:112: The \temph{protocol $\calF$ over $R$, $S$, and $\sim$} assigns to each set of agents $P\subset \Pi$ the volitional multiagent transition system $\calF(P)$ induced by $(S(P),R(P),{\sim})$ over $P$ (Definition~\ref{definition:vmts}).
- sections/grassroots-protocols.tex:113: In particular, $C(P) = \calA(P)^P$ with agent state space $\calA(P) := 2^{T_{R(P)}/\sim} \times S(P)$---monotone in $P$, as Definition~\ref{definition:family} requires---and $c_0(P)$ has $p$-component $(\emptyset,s_0)$ for every $p\in P$.
### Lemma (Volitional Containment), `lemma:volitional-containment`, sections/grassroots-protocols.tex:118

- sections/grassroots-protocols.tex:118: \label{lemma:volitional-containment}
Let $\calF$ be a volitional transactions-based protocol over a set of volition-guarded transactions $R$ with equivalence $\sim$.
- sections/grassroots-protocols.tex:119: For every $P\subset \Pi$, every configuration $c$ of $\calF(P)$, and every $p\in P$: $c^v_p \subseteq T_{R(P)}/\!\sim$, where $T_{R(P)} := \{t : (t,Q')\in R(P)\text{ for some }Q'\}$.
### Lemma (Interleaving Safety), `lemma:interleaving-safety`, sections/grassroots-protocols.tex:125

- sections/grassroots-protocols.tex:125: \label{lemma:interleaving-safety}
Let $\calF$ be a volitional transactions-based protocol and $P, P'\subset \Pi$ disjoint and nonempty.
- sections/grassroots-protocols.tex:126: Every finite prefix of an interleaving of a correct run of $\calF(P)$ and a correct run of $\calF(P')$ is a finite safe run of $\calF(P\cup P')$.
### Proposition (), `proposition:volitional-oblivious`, sections/grassroots-protocols.tex:129

- sections/grassroots-protocols.tex:129: \label{proposition:volitional-oblivious}
A volitional transactions-based protocol over a contained set of transactions is oblivious provided that for every disjoint nonempty $P, P' \subset \Pi$, no equivalence class whose transactions have participants spanning both $P$ and $P'$ is ever enabled in any interleaving of correct runs of $\calF(P)$ and $\calF(P')$.
### Corollary (Guarded Obliviousness), `corollary:guarded-oblivious`, sections/grassroots-protocols.tex:135

- sections/grassroots-protocols.tex:135: \label{corollary:guarded-oblivious}
A volitional transactions-based protocol over a contained set of volition-guarded transactions $R$ is oblivious if every volition-guarded transaction $(t,Q')\in R$ whose machine transaction $t$ has two or more participants has a nonempty guard, $Q'\ne\emptyset$.
### Definition (Left), `definition:left`, sections/grassroots-protocols.tex:145

- sections/grassroots-protocols.tex:145: \label{definition:left}
Let $\calF$ be a volitional transactions-based protocol over $R$, $Q\subset\Pi$, $c$ a configuration of $\calF(Q)$, and $x\in Q$.
- sections/grassroots-protocols.tex:146: Then $x$ \temph{has left} in $c$ if no $(t,Q')\in R(Q)$ with $x\in Q'$ is machine-enabled in any configuration $c'$ of $\calF(Q)$ with $c\xrightarrow{*}c'\subseteq T(Q)$.
### Definition (Interactive Among the Agents That Have Not Left), `definition:left-interactive`, sections/grassroots-protocols.tex:149

- sections/grassroots-protocols.tex:149: \label{definition:left-interactive}
A volitional transactions-based protocol $\calF$ is \temph{interactive among the agents that have not left} if for every $Q\subset\Pi$ and disjoint nonempty $P, P'\subseteq Q$, every prefix of a correct run of $\calF(Q)$ containing no interaction between $P$ and $P'$, in whose last configuration some agent of $P$ and some agent of $P'$ have not left, is a prefix of a correct run of $\calF(Q)$ that contains one.
### Definition (Volitionally Grassroots), `definition:volitionally-grassroots`, sections/grassroots-protocols.tex:156

- sections/grassroots-protocols.tex:156: \label{definition:volitionally-grassroots}
A volitional transactions-based protocol $\calF$ is \temph{volitionally grassroots} if it is oblivious, interactive among the agents that have not left, and, for every disjoint nonempty $P, P'\subset\Pi$ and every safe run of $\calF(P\cup P')$ interactive between $P$ and $P'$, the first interaction of $P$ and $P'$ is induced by a volition-guarded transaction $(t,Q')$ with $Q'\cap P\ne\emptyset$ and $Q'\cap P'\ne\emptyset$.
### Corollary (Volitional Coalescence), `corollary:volitional-coalescence`, sections/grassroots-protocols.tex:161

- sections/grassroots-protocols.tex:161: \label{corollary:volitional-coalescence}
Let $\calF$ be a volitionally grassroots protocol, $Q\subset\Pi$, and $P, P'\subseteq Q$ disjoint instances in a prefix $r$ of a correct run of $\calF(Q)$, each holding an agent that has not left in the last configuration of $r$.
- sections/grassroots-protocols.tex:162: Then $r$ is a prefix of a correct run of $\calF(Q)$ in which $P$ and $P'$ coalesce.
### Definition (Transactions-Based Multiagent Transition System), `definition:tbdts`, sections/appendix-proofs.tex:8

- sections/appendix-proofs.tex:8: \label{definition:tbdts}
Given agents $P \subset \Pi$,  states $S$ with initial state $s_0\in S$, 
and a set of transactions $R$, each $t\in R$ over some $Q\subseteq P$ and  $S$, the \temph{transactions-based multiagent transition system} over $P$, $S$, and $R$ is the multiagent transition system $TS= (S^P,\{s_0\}^P,R{\uparrow}P,\emptyset)$, with $\sim$ the empty partial equivalence, so that no transition belongs to a class and no liveness obligation is imposed.
### Lemma (Compositionality of Closure), `lemma:closure-compositional`, sections/appendix-proofs.tex:24

- sections/appendix-proofs.tex:24: \label{lemma:closure-compositional}
For sets of machine transactions $R, R'$ over $S$ and any $P\subset \Pi$: $(R\cup R'){\uparrow}P = R{\uparrow}P \cup R'{\uparrow}P$, and $R\subseteq R'$ implies $R{\uparrow}P \subseteq R'{\uparrow}P$.
