# Two programs in one run

Lean T4, 2026-12-31, for GLP #24's question of 10:37 UTC: which results hold if each agent p runs a program M(p), and all have one type of the network channel?

1. In Lean, `TwoPrograms.lean`: maGLP SO Preservation, and Computation is Deduction.
   - The outcome of p follows from the clauses of M(p) and the guards that succeed.
   - No paper has these statements, so the file is outside the build.
   - To check it, run `lean TwoPrograms.lean`, with the files of `Grassroots/GLP` compiled.
2. By hand: madGLP Correctly Implements maGLP, and Delivery.
   - The program is used only in Reduce p, of madGLP and of maGLP.
   - The image of a Reduce p with a clause is a Reduce p with the same clause.
3. By runs, `two-programs.py`: 2,000 random runs of three agents, each with a random program.
   - 1,942 ended, 58 had a cycle, and none failed.
4. By hand: madGLP is Grassroots, with two conditions.
   - Each M(p) names no agent.
   - Of each two agents, one can cold-call the other.
   - Two servers that call nobody break the second condition.
5. By hand: the types.
   - Each M(p) must be well-typed.
   - All must have one type of the network channel, by the identity of its automaton.
   - Then the message that p sends is of the type that q reads.
   - Equality of HSrc also showed that the program of the peer is well-typed.  Now each runtime must run only a program that passed the type check.
6. The results of a contract are of parties that run one contract.
   - Equality of HSrc showed it.  Equality of the type does not.
7. By hand, a proposal in place of the handshake: each runtime checks every term that arrives against the type of its place.
   - Each link end has the type of its variable, and the network input has the type of its stream.
   - Soundness of each agent is then by its program and the check, and rests on nothing that a peer says.
   - It is not in Lean, and no program ran it.  Udi has not approved it.
