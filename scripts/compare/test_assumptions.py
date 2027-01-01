#!/usr/bin/env python3
"""The tests of assumptions.py: `python3 -I scripts/compare/test_assumptions.py`.  It needs no clone of GLP.

Each case has a contract, Probe Shelf, a subcontract of it, Probe Box, and their implications as tools/gcsas.py of the
Calculus prints them, with the failures that assumptions.py is to find, and no other.  The cases of the first three
parts are those of ChatGPT's reviews of the Calculus of 2026-12-30, pull requests 374, 376 and 384 of Grassroots-Audit."""
import os, subprocess, sys, tempfile

SCRIPT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'assumptions.py')
BASE = {'Identity': ("""Identity
An *identity* is unique, and its party is known by it.
Alice is a person.
1. ○ Accountability. Alice is known by her identity.
Logic pragmas.
Vocabulary: x is a person = person(x).""", []),
        'Acquaintance': ("""Acquaintance
Acquaintance is a subcontract of Identity.
Alice and Bob are persons.
1. ■ Acquaint: Alice and Bob may jointly come to know each other.
Logic pragmas.
Vocabulary: x knows y = knows(x,y).
Reflexive: x knows y.""", ['knows(Alice,Bob), knows(Bob,Alice) <- person(Alice), person(Bob) guarded by Alice, Bob.'])}
C1 = 'C1, the head literals of one instance of an implication of a supercontract'
MERGED = 'C1, two variables over agents with one term that are not possibly one'
wrong = []


def case(label, shelf, box, expected, listed=''):
    """shelf and box: the lines of the header, the vocabulary and the implications; box may be None.  listed: the file
    roles.txt."""
    contracts = dict(BASE)
    for name, above, c in (('Probe Shelf', 'Acquaintance', shelf), ('Probe Box', 'Probe Shelf', box)):
        if c:
            contracts[name] = ('%s\n%s is a subcontract of %s.\n%s\n1. ■ Act: Alice may act.\nLogic pragmas.\nVocabulary: %s.' %
                               (name, name, above, c[0], c[1]), c[2])
    with tempfile.TemporaryDirectory() as tmp:
        for d in ('tree/abstract', 'tree/digital', 'out/abstract/sasx', 'out/digital/sasx'):
            os.makedirs(os.path.join(tmp, d))
        for name, (text, imps) in contracts.items():
            d = name.replace(' ', '-')
            os.mkdir(os.path.join(tmp, 'tree/abstract', d))
            with open(os.path.join(tmp, 'tree/abstract', d, 'logic-pragmas.txt'), 'w') as f:
                f.write(text + '\n')
            with open(os.path.join(tmp, 'out/abstract/sasx', d + '.txt'), 'w') as f:
                f.writelines('%s:%d ■ Act: %s\n' % (name, i + 1, l) for i, l in enumerate(imps))
        with open(os.path.join(tmp, 'roles.txt'), 'w') as f:
            f.write(listed)
        r = subprocess.run([sys.executable, '-I', SCRIPT, os.path.join(tmp, 'tree'), os.path.join(tmp, 'out'), 'list=' + os.path.join(tmp, 'roles.txt')],
                           capture_output=True, text=True)
    found = {next((k for k in (C1, MERGED) if l[5:].startswith(k)), l[5:].split(':')[0]) for l in r.stdout.split('\n') if l.startswith('FAIL ')}
    if r.stderr or found != set(expected) or r.returncode != bool(expected):
        wrong.append(label)
        print('WRONG', label, '\n  expected', sorted(expected), '\n  found', sorted(found), r.stderr[-300:])


KEPT = 'x keeps y beside z = kept(x,y,z); x lists y = listed(x,y)'
DONE = 'x has finished = finished(x)'
PAIR = ['kept(Alice,First,Second) <- listed(Alice,First), listed(Alice,Second) guarded by Alice.']
TWICE = ['kept(Alice,Low,Low), finished(Alice) <- listed(Alice,Low) guarded by Alice.']
BOTH = ['kept(Alice,Low,High), finished(Alice) <- listed(Alice,Low), listed(Alice,High) guarded by Alice.']


def pair(label, kinds, target, imps, expected, before='', one=''):
    case(label, (before + 'Alice is a person, First and Second %s.' % kinds, KEPT, [PAIR[0][:-1] + one + '.']),
         ('Alice is a person, %s.' % target, DONE, imps), expected)


# pull request 374: heads with heads and bodies with bodies, and only variables over agents are possibly one
pair('two persons that are only arguments', 'persons', 'Low a person', TWICE, [MERGED])
pair('two wards', 'wards', 'Low a ward', TWICE, [MERGED])
pair('two numbers', 'numbers', 'Low a number', TWICE, [])
START = ('Alice is a person.', 'x has started = started(x); x is on record = recorded(x)',
         ['started(Alice), recorded(Alice) <- person(Alice) guarded by Alice.'])
case('both effects', START, ('Alice is a person.', DONE,
     ['started(Alice), recorded(Alice), finished(Alice) <- person(Alice) guarded by Alice.']), [])
case('an effect that is a condition in the subcontract', START, ('Alice is a person.', DONE,
     ['started(Alice), finished(Alice) <- person(Alice), recorded(Alice) guarded by Alice.']), [C1])
for args, expected in (('x,y', []), ('y,x', ['the first place is the agent'])):
    case('the first place ' + args, ('Alice and Bob are persons.', 'x tracks y = track(%s)' % args,
         ['track(Alice,Bob) <- knows(Alice,Bob), knows(Bob,Alice) guarded by Alice, Bob.']), None, expected)

# pull request 376: the declared kinds
PET = 'A *pet* is a ward that lives with a person.\n'
pair('two pets, a kind that a definition gives', 'pets', 'Low a pet', TWICE, [MERGED], before=PET)
pair('two wards, after a definition', 'wards', 'Low a ward', TWICE, [MERGED], before=PET)
pair('two services', 'services', 'Low a service', TWICE, [MERGED])
pair('two wards, for two wards', 'wards', 'Low and High wards', BOTH, [])
pair('two numbers, for two wards', 'wards', 'Low and High numbers', BOTH, [C1])

# pull request 384: plurals by the known kinds, both directions of the kinds, and a line with a damaged arrow
UNREAD = 'unread, a kind'
for one, two in (('branch', 'branches'), ('fox', 'foxes'), ('party', 'parties')):
    new = '' if one == 'party' else 'A *%s* is a ward.\n' % one
    pair('two %s, for two numbers' % two, two, 'Low and High numbers', BOTH, [C1], before=new)
    pair('two %s, for two' % two, two, 'Low and High ' + two, BOTH, [], before=new)
    pair('two %s, for one' % two, two, 'Low a ' + one, TWICE, [MERGED], before=new)
pair('two wards, for two numbers', 'numbers', 'Low and High wards', BOTH, [C1])
pair('two wards, for one, with a damaged arrow', 'wards', 'Low a ward', [TWICE[0].replace('<-', '->')], ['unread, an implication'])
pair('a kind that nothing gives', 'gnomes', 'Low a number', TWICE, [UNREAD])

# our own: what is possibly one, a kind under a kind, and nothing unread that the script does not say
pair('two wards that are possibly one', 'wards', 'Low a ward', TWICE, [], one=' possibly First=Second')
pair('a kind under a defined kind', 'puppies', 'Low a puppy', TWICE, [MERGED], before='A *puppy* is a pet of one year.\n' + PET)
pair('a person or a ward', 'persons', 'Low a person or a ward', TWICE, [MERGED])
pair('a number, by a definition with an agent in it', 'marks', 'Low a mark', TWICE, [], before='A *mark* is a number that a ward gives.\n')
case('an agent with no declared kind', ('Alice is a person.', 'x tracks y = track(x,y)',
     ['track(Carol,Alice) <- knows(Alice,Carol) guarded by Alice.']), None, ['a name that has an atom or guards, with no declared kind'])
case('an agent of a kind that no definition gives', ('Alice is a person, Carol a gnome.', 'x tracks y = track(x,y)',
     ['track(Carol,Alice) <- knows(Alice,Carol) guarded by Alice.']), None, ['a name that has an atom or guards, and its kind is of no agent', UNREAD])
case('names with no kind', ('Alice is a person, Bob, Carol.', 'x tracks y = track(x,y)', []), None, ['unread, names with no kind'])
case('a line that is no implication', ('Alice is a person.', 'x tracks y = track(x,y)', ['track(Alice,Alice <- guarded by Alice.']), None,
     ['unread, a literal'])
case('a predicate with an underscore in a term', ('Alice is a person, First a number.', 'x keeps y = kept(x,y)',
     ['kept(Alice,First) <- guarded by Alice.']), ('Alice is a person, First a number.', DONE,
     ['kept(Alice,meeting_day(First)), finished(Alice) <- guarded by Alice.']), [])

# ChatGPT's review of the Calculus of 2027-01-01, pull request 436: one implication in two named acts
ONCE = 'C3, one implication in two acts'
START3 = 'started(Alice) <- person(Alice), ~started(Alice) guarded by Alice.'
START4 = 'started(Alice) <- ~started(Alice), person(Alice) guarded by Alice.'
START5 = 'started(Alice) <- person(Alice) guarded by Alice.'
case('one implication in two acts', ('Alice is a person.', 'x has started = started(x)', [START3, START4]), None, [ONCE])
case('two implications of one head', ('Alice is a person.', 'x has started = started(x)', [START3, START5]), None, [])

# the fault of Guardians:3, Unfriend, of 2026-12-30 (CSSN T25), and that of Warded Groups:3, Ward add
WARDS = ('Alice and Bob are persons, Wendy and Will wards.', 'x is a ward = ward(x); y is a guardian of x = guardian(y,x); x and y are friends = friend(x,y)')
CREATE = 'ward(Wendy), guardian(Alice,Wendy), friend(Alice,Wendy), friend(Wendy,Alice) <- person(Alice) guarded by Alice.'
BY_WARD = '~friend(Wendy,Bob), ~friend(Bob,Wendy) <- guardian(Alice,Wendy), friend(Wendy,Bob), friend(Bob,Wendy) guarded by Alice.'
BY_BOB = '~friend(Bob,Wendy), ~friend(Wendy,Bob) <- %sfriend(Bob,Wendy), friend(Wendy,Bob) guarded by Bob.'
PART = 'a ward takes the part of a person'
NO_ONE_SAYS = 'a kind of a name that no condition says'
UNFRIEND = 'Probe Shelf:2 Act: Bob\nProbe Shelf:3 Act: Wendy, of the kind ward\n'     # Bob in BY_WARD, who has no guard
case('Unfriend with no condition person', (*WARDS, [CREATE, BY_WARD, BY_BOB % '~guardian(Bob,Wendy), ']), None, [PART, NO_ONE_SAYS], UNFRIEND)
case('Unfriend with no condition person, listed', (*WARDS, [CREATE, BY_WARD, BY_BOB % '~guardian(Bob,Wendy), ']), None, [PART],
     UNFRIEND + 'Probe Shelf:3 Act: Bob\n')
case('Unfriend of a person', (*WARDS, [CREATE, BY_WARD, BY_BOB % 'person(Bob), ~guardian(Bob,Wendy), ']), None, [], UNFRIEND)
case('Unfriend of a person by another condition', (*WARDS, [CREATE, BY_WARD, BY_BOB % 'guardian(Bob,Will), ']), None, [], UNFRIEND)
# a guardian that is a ward takes its acts by its guardians in turn, by the definitions of Guardians
case('Unfriend of a guardian, who may be a ward', (*WARDS, [CREATE, 'guardian(Will,Wendy) <- ward(Will), guardian(Alice,Wendy) guarded by Alice.',
     BY_WARD, BY_BOB % 'guardian(Bob,Will), ']), None, [], ''.join('Probe Shelf:%s\n' % x for x in ('2 Act: Alice', '3 Act: Alice', '3 Act: Bob', '4 Act: Bob', '4 Act: Wendy, of the kind ward')))
# the same with the judgement of the ward, as in Digital Signing:1, Sign, and Digital Warded Signing:1, Ward sign
JUDGED = (WARDS[0], WARDS[1] + '; x signed = signed(x); x is allowed the act m = allowed(x,m)')
ALLOW = 'allowed(Wendy,sign) <- guardian(Alice,Wendy) guarded by Alice.'
WARD_SIGN = 'signed(Wendy) <- ward(Wendy), guardian(Alice,Wendy), allowed(Wendy,sign).'
case('Sign with no condition person', (*JUDGED, [CREATE, ALLOW, WARD_SIGN, 'signed(Bob) <- guarded by Bob.']), None, [PART, NO_ONE_SAYS])
case('Sign of a person', (*JUDGED, [CREATE, ALLOW, WARD_SIGN, 'signed(Bob) <- person(Bob) guarded by Bob.']), None, [])
# an act that no act of a guardian has the effect of, as Sign link of Rendezvous, and a person who has no guard, as in Permit
LINK = 'link(Alice,Bob) <- %sfriend(Alice,Bob) guarded by Alice.'
LINKS = (WARDS[0], WARDS[1] + '; x has a link for y = link(x,y)')
case('Sign link of two persons', (*LINKS, [CREATE, LINK % 'person(Alice), person(Bob), ']), None, [])
case('Sign link with no condition person', (*LINKS, [CREATE, LINK % 'person(Bob), ']), None, [NO_ONE_SAYS])
case('Sign link for one of whom no condition says that it is a person', (*LINKS, [CREATE, LINK % 'person(Alice), ']), None, [NO_ONE_SAYS])
case('the same, listed', (*LINKS, [CREATE, LINK % 'person(Alice), ']), None, [], 'Probe Shelf:2 Act: Bob\n')

print('the tests of assumptions.py:', 'OK' if not wrong else 'FAILED, %d' % len(wrong))
sys.exit(bool(wrong))
