# What Lean assumes of the contracts, checked on the contracts

By Lean Paper T3, 2026-12-30.  A proof shows no fault in an assumption.  So each assumption of the Lean text on contracts and vocabularies is here, with its check on the contracts themselves.

The contracts are the 187 of `calculus/abstract` and `calculus/digital` of GLP, branch digital-revision, at 4d0fc9d17, and the 24 of Children at 681a923.  The papers are the Calculus 64788e3b, the digital paper 9798f88 and IVMAT 48e5add.  Children and Child Browsing, of which CSSN is, are the same at Children 707ebce and 86545f2.

The checks:

- **A**: `python3 -I scripts/compare/assumptions.py GLP/calculus SPHERES`, of this repo.  A variable is over agents by the declared kind of its name and the definitions of the kinds, and a line that the script does not read is a failure.  `test_assumptions.py` has its tests, among them the cases of pull requests 374, 376 and 384 of the audit.  With the word `delete` it takes out each condition is/person of an act in turn, and prints those that it does not find.
- After each change of the contracts, `python3 -I scripts/compare/lost.py BEFORE AFTER` prints each condition, guard and effect that an act lost, and a person reads each line.
- **S**: `calculus/tools/gcsas.py` and `syntax.py` of GLP, on 183 contracts, as Relay and Digital Relay are suspended.  No fault.
- **R**: read by Lean Paper T3.

## Four assumptions failed

The first check was against the Calculus at 4859b649.  The Calculus at c7c4ab46 has a correction for 2 and 4.

| | Assumption | Failed in | Correction |
|---|---|---|---|
| 1 | C3: the names of the predicates of a contract and of its supercontracts are distinct | Auction: it is a subcontract of Local Overlay and of Place, and each declares `is_at`, since Local Overlay inherits from Place | "Auction is a subcontract of Local Overlay.", which waits for Udi |
| 2 | C1: the head literals of a predicate of a supercontract are those of one implication of a supercontract, its variables renamed | Stays:3, Cancel: Alice pays Bob back in Alice-coins, by Pay of Notes:3 with `coin` for the type and Alice for the issuer | C1 has a term in place of each variable (decision 189), and the pragma of Cancel gets "y knows x" |
| 3 | Union: one declaration of each predicate name | Cooperative, Consumers' Cooperative and Democratic Community: `to_admit` and `to_expel` are primitive in Organisation, and Constitution declares them computable | Organisation declares the two phrases computable, and the five contracts that now do so leave them out |
| 4 | `Phrase`: a phrase has different variables | 48 phrases of 21 abstract contracts, as `x has opened x's website` | "A phrase is a sequence of words and variables." (decision 190) |

The Digital contract of each of these contracts failed in the same way.  With corrections 1 to 3 in the pragmas, the check A has no failure.

## The Calculus

### Implications (`Imp.WellFormed`)

| Assumption | Check | Result |
|---|---|---|
| The head is nonempty, the guards are agents, an atom of a head has no anonymous variable (`Form`) | S | holds |
| W1 to W9 | S | holds |
| The last argument of a counted predicate is a positive integer (`Typed`) | A, R | holds: a contract that divides a sum has an act for a part that is less than 1 |
| A reflexive predicate has one argument, an agent (`Typed`) | A | holds: `knows` only |

### Contracts (`Contract.WellFormed`, `ContractSet.WellFormed`)

| Assumption | Check | Result |
|---|---|---|
| A computable predicate is not reflexive, persistent or counted, and a counted one is not functional or reflexive (`DeclForm`) | A | holds |
| No contract declares `undertake` (`DeclForm`) | A | holds |
| A defined predicate has a well-formed clause | R | no contract declares a defined predicate |
| C1: each atom is of a predicate of the contract or of a supercontract, or of `undertake` | A | holds |
| C1: the head literals of a supercontract's predicates are of one of its implications | A, of the 8 implications with such a literal | holds with the pragma of Cancel corrected |
| C2: a contract declares `person`, or it has a supercontract | A | holds |
| C3: an implication has an origin, and an introductory one is its origin | S | holds |
| C3: an implication has one origin, and so is in one named act | S | holds: no contract has an implication twice |
| C3: the implications of a named act have the same agents, pairs and created agents | S | holds: each named act has one implication (Calculus T33, 2027-01-01 20:54 UTC) |
| C3: distinct names of predicates | A | **fails in Auction** |
| C4 | S | holds |
| S1: no two canonical texts are the same | R | holds: the first line of a text is the name |
| S2: the set has each supercontract, and none is above itself | A | holds |

`Contract.WellFormed.superInstance` uses the last sentences of C1.

### Computable predicates (`World`, `Setting`)

| Assumption | Check | Result |
|---|---|---|
| The truth of a computable atom depends only on the agent, its arguments and the atoms of the predicates of its contract (`comp_local`) | R, the 150 phrases that are not motions | holds: each phrase of time is of a contract with the predicate `time`.  "x reaches y" of Relay depends on the network, and Relay is suspended.  "z judges" of Guardians holds by its sentence "The judgement of a ward follows from its facts by a rule." |
| A functional computable predicate has one value for its other arguments (`comp_functional`) | R | holds |

### Vocabularies (`Lexicon.Wf`, `Lexicon.decls`)

| Assumption | Check | Result |
|---|---|---|
| The first place is the agent of the atom, and each other place is in the atom | A | holds: `d`, `e`, `λ` and `t₀` of three contracts are constants |
| Of the atoms of two phrases with a common instance, exactly one is an instance of the other (`nested`) | A | holds |
| The value of a functional or counted phrase, one of its places, is the last argument of its atom | A | holds.  At c7c4ab46 the paper had the last place for a functional phrase, and this failed in the phrases that the check prints, which this row did not say |
| The phrases of one predicate are declared alike | A | holds within each contract |
| A kind is declared of a phrase of the vocabulary | A | holds |

### The language and the operations (`Lang.Wf`, `NewPlaces`, `Lang.OneTerm`, `OperationsOf`)

| Assumption | Check | Result |
|---|---|---|
| A contract is written after those that it names | A | holds |
| A contract cites a contract that it inherits from or is a subcontract of, and a citation is of one act | S | holds |
| The acts of a contract with one name are of one clause and have the same agents (`own_named`, decision 233), and no two contracts have one name (`IsFullText.fresh`) | S, A | holds: no two acts of a contract have one name |
| Two acts of a full text that have as origins acts of one contract with one name do not have one origin in its phrases (`one_origin`) | S | holds: there are no two such acts |
| The new places of the phrases of one predicate are at the same positions | A | holds: the denomination in `note` and `escrow_note` |
| The name in a new place is one name by each parent | R | holds: Denominated Currencies and Denominated Coins both have Dollar |
| A union has one origin of each predicate | A | holds |
| A union has one declaration of each predicate | A | holds since correction 3 above |
| No act has the effect of an act of a guardian of a ward, with the ward in place of a person; no matching act of a guardian is found (`check_roles`, decision 201); no proof has it as a hypothesis | A | holds at GLP 28c4c1845; at a21a9e985 it failed: Ward add in Warded Groups and its digital form; Sign and Forward in Warded Signing, its digital form, AI Agents and Provenance Groups |
| Each name of an act is of its declared kind by a condition of the act, or it is in `scripts/compare/roles.txt` (`check_roles`, decision 203).  The file has the 1024 roles of which no condition says it, as the contracts have them, and does not say that they are right; no proof has it as a hypothesis | A | holds; at GLP 430421f8e it failed: Open server of Rendezvous, Open directory of Directory, Open store of AppStore and Open mirror of Public Websites, "her service" |
| A noun beside a name in a clause, as "her service Dave", is said by a condition or an effect of each act of the clause, but for 17 that are read (`check_nouns`, decision 204); no proof has it as a hypothesis | A | holds; at GLP 430421f8e it failed in the same four acts |
| The full text and the operations give the same implications | S | holds: "commute yes" for each contract |

### The propositions of Section 5

| Assumption | Check | Result |
|---|---|---|
| Guardians has Ward acquaint and Wards acquaint as the paper writes them, and Acquaintance has Acquaint (`Wards.lean`) | R | holds |

## The digital paper

| Assumption | Check | Result |
|---|---|---|
| The assumptions of the Calculus on a set of contracts (`Setting`) | above | as above |
| No two contracts Digital `G` have one canonical text (`ν` is one-to-one) | R | holds: the first line has the name |
| Digital `G` has the acts of `G` | `calculus/tools/twins.py` | holds of 80 contracts |

## IVMAT

| Assumption | Check | Result |
|---|---|---|
| The assumptions of the Calculus on a set of contracts (`Setting`) | above | as above |
| The set of contracts is finite | R | holds |
| The acts have voters, and each act with no guard has one proposer (`Choice`) | proved | `exists_choice`, by W7 |
| If a literal of the conditions of an act on a voter holds in a local state, after the first of two acts that do not conflict there, and after both, then it holds after the second (`Choice.skips`) | "The assumption" in Section 3 of IVMAT, on which acts conflict.  Of the literals of primitive predicates, other than an atom with an anonymous variable, it is proved (`skips_neg`, `skips_ground`) | a premise of Liveness, and not of Safety; it holds if each two acts conflict (`exists_choice`); no contract is yet checked against it (docs/not-yet-true.md of IVMAT) |
| The voters have deliveries and suffice (`Deliveries`, `Suffice`) | proved in the paper | holds if each participant votes |
| The merge of the input of an agent goal is fair: it reads each message and each answer of its person that is on it (`Order.Rules.merge_msg`, `merge_ans`) | IVMAT, Section 8, "The agent goal": "the fair multiway merge", which it takes from the GLP paper | a premise; IVMAT T4 tests the code |
