/-
The implications of Children and of Child Browsing, printed by scripts/children.py.  Do not edit.
Source: EShapiro2/Children, commit 681a923, contracts/Children and contracts/Child-Browsing.
-/
import Grassroots.CSSN.Flat

namespace Grassroots.CSSN

/-- Befriend of Friendship:1. -/
def children1 : FImp :=
    ⟨[at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"]],
     [at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Alice"],
      no "Alice" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Alice"]],
     ["Alice", "Bob"], [], [], []⟩

/-- Person unfriend of Friendship:2, Groups:3, Guardians:3. -/
def children2 : FImp :=
    ⟨[no "Alice" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Alice"],
      no "Alice" "member" [.any, .var "Bob"],
      no "Bob" "member" [.any, .var "Alice"],
      no "Alice" "listed" [.var "Bob", .any],
      no "Bob" "listed" [.var "Alice", .any]],
     [at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"]],
     ["Alice"], [], [], []⟩

/-- Unfriend of Friendship:2, the origin of Person unfriend. -/
def children2o : FImp :=
    ⟨[no "Alice" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Alice"]],
     [at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"]],
     ["Alice"], [], [], []⟩

/-- Message of Groups:1, Warded Groups:1. -/
def children3 : FImp :=
    ⟨[at_ "Bob" "message" [.var "Alice", .var "Text"]],
     [at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      at_ "Alice" "person" [],
      no "Bob" "retired" []],
     ["Alice"], [("Alice", "Bob")], ["Text"], []⟩

/-- Message of Groups:1, the origin of Message. -/
def children3o : FImp :=
    ⟨[at_ "Bob" "message" [.var "Alice", .var "Text"]],
     [at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"]],
     ["Alice"], [("Alice", "Bob")], ["Text"], []⟩

/-- Create of Groups:2, Warded Groups:2. -/
def children4 : FImp :=
    ⟨[at_ "Alice" "group_named" [.var "Grupo"],
      at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Alice", .var "Grupo"]],
     [no "Alice" "group_named" [.var "Grupo"],
      at_ "Alice" "person" []],
     ["Alice"], [], ["Grupo"], []⟩

/-- Create of Groups:2, the origin of Create. -/
def children4o : FImp :=
    ⟨[at_ "Alice" "group_named" [.var "Grupo"],
      at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Alice", .var "Grupo"]],
     [no "Alice" "group_named" [.var "Grupo"]],
     ["Alice"], [], ["Grupo"], []⟩

/-- Close of Groups:2, Warded Groups:2. -/
def children5 : FImp :=
    ⟨[no "Alice" "leader" [.var "Grupo"],
      no "Alice" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Alice", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Alice", .var "Grupo"],
      at_ "Alice" "person" []],
     ["Alice"], [], ["Grupo"], []⟩

/-- Close of Groups:2, the origin of Close. -/
def children5o : FImp :=
    ⟨[no "Alice" "leader" [.var "Grupo"],
      no "Alice" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Alice", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Alice", .var "Grupo"]],
     ["Alice"], [], ["Grupo"], []⟩

/-- Close member of Groups:2. -/
def children6 : FImp :=
    ⟨[no "Bob" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Bob", .var "Grupo"]],
     [no "Alice" "leader" [.var "Grupo"],
      at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Bob", .var "Grupo"]],
     [], [], ["Grupo"], []⟩

/-- Join of Groups:3, Warded Groups:3, Children:3. -/
def children7 : FImp :=
    ⟨[at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Bob" "person" [],
      at_ "Alice" "person" []],
     ["Alice", "Bob"], [], ["Grupo"], []⟩

/-- Join of Groups:3, the origin of Join. -/
def children7o : FImp :=
    ⟨[at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Bob" "member" [.var "Grupo", .var "Alice"]],
     ["Alice", "Bob"], [], ["Grupo"], []⟩

/-- Remove of Groups:3. -/
def children8 : FImp :=
    ⟨[no "Bob" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Bob", .var "Grupo"]],
     ["Alice"], [], ["Grupo"], []⟩

/-- Leave of Groups:3. -/
def children9 : FImp :=
    ⟨[no "Bob" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Bob", .var "Grupo"]],
     ["Bob"], [], ["Grupo"], []⟩

/-- Post of Groups:4, Warded Groups:1. -/
def children10 : FImp :=
    ⟨[at_ "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"]],
     [at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"],
      at_ "Bob" "person" [],
      no "Alice" "retired" []],
     ["Bob"], [("Alice", "Bob")], ["Grupo", "Text"], []⟩

/-- Post of Groups:4, the origin of Post. -/
def children10o : FImp :=
    ⟨[at_ "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"]],
     [at_ "Bob" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"]],
     ["Bob"], [("Alice", "Bob")], ["Grupo", "Text"], []⟩

/-- Post own of Groups:4, Warded Groups:1. -/
def children11 : FImp :=
    ⟨[at_ "Alice" "posted" [.var "Text", .var "Alice", .var "Grupo"]],
     [at_ "Alice" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "posted" [.var "Text", .var "Alice", .var "Grupo"],
      at_ "Alice" "person" []],
     ["Alice"], [], ["Grupo", "Text"], []⟩

/-- Post own of Groups:4, the origin of Post own. -/
def children11o : FImp :=
    ⟨[at_ "Alice" "posted" [.var "Text", .var "Alice", .var "Grupo"]],
     [at_ "Alice" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "posted" [.var "Text", .var "Alice", .var "Grupo"]],
     ["Alice"], [], ["Grupo", "Text"], []⟩

/-- Deliver of Groups:4, Warded Groups:1. -/
def children12 : FImp :=
    ⟨[at_ "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Carol"],
      at_ "Carol" "group_message" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"],
      at_ "Alice" "listed" [.var "Carol", .var "Grupo"],
      at_ "Alice" "friend" [.var "Carol"],
      at_ "Carol" "friend" [.var "Alice"],
      no "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Carol"],
      no "Carol" "group_message" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"],
      no "Alice" "retired" [],
      no "Carol" "retired" []],
     [], [("Alice", "Bob"), ("Alice", "Carol"), ("Bob", "Carol")], ["Grupo", "Text"], []⟩

/-- Deliver of Groups:4, the origin of Deliver. -/
def children12o : FImp :=
    ⟨[at_ "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Carol"],
      at_ "Carol" "group_message" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"],
      at_ "Alice" "listed" [.var "Carol", .var "Grupo"],
      at_ "Alice" "friend" [.var "Carol"],
      at_ "Carol" "friend" [.var "Alice"],
      no "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Carol"],
      no "Carol" "group_message" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"]],
     [], [("Alice", "Bob"), ("Alice", "Carol"), ("Bob", "Carol")], ["Grupo", "Text"], []⟩

/-- Deliver leader of Groups:4, Warded Groups:1. -/
def children13 : FImp :=
    ⟨[at_ "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"],
      at_ "Alice" "group_message" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"],
      no "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"],
      no "Alice" "retired" []],
     [], [("Alice", "Bob")], ["Grupo", "Text"], []⟩

/-- Deliver leader of Groups:4, the origin of Deliver leader. -/
def children13o : FImp :=
    ⟨[at_ "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"],
      at_ "Alice" "group_message" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "posted" [.var "Text", .var "Bob", .var "Grupo"],
      no "Alice" "group_delivered" [.var "Bob", .var "Text", .var "Grupo", .var "Alice"]],
     [], [("Alice", "Bob")], ["Grupo", "Text"], []⟩

/-- Acquaint of Acquaintance:1. -/
def children14 : FImp :=
    ⟨[at_ "Alice" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Alice"]],
     [at_ "Alice" "person" [],
      at_ "Bob" "person" []],
     ["Alice", "Bob"], [], [], []⟩

/-- Introduce of Acquaintance:2. -/
def children15 : FImp :=
    ⟨[at_ "Bob" "knows" [.var "Carol"]],
     [at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Carol" "person" [],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Alice"],
      at_ "Alice" "knows" [.var "Carol"]],
     ["Alice", "Bob"], [], [], []⟩

/-- Enter of Ward:1, Guardians:1, Children:1. -/
def children16 : FImp :=
    ⟨[at_ "Wendy" "ward" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Alice" "creator" [.var "Wendy"],
      at_ "Alice" "knows" [.var "Wendy"],
      at_ "Wendy" "knows" [.var "Alice"],
      at_ "Alice" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Alice"],
      at_ "Wendy" "child" []],
     [at_ "Alice" "person" []],
     ["Alice"], [], [], []⟩

/-- Create of Ward:1, the origin of Enter. -/
def children16o : FImp :=
    ⟨[at_ "Wendy" "ward" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"]],
     [at_ "Alice" "person" []],
     ["Alice"], [], [], []⟩

/-- Of age of Ward:2, Guardians:5, Warded Groups:3, Children:4. -/
def children17 : FImp :=
    ⟨[at_ "Wendy" "retired" [],
      no "Wendy" "has_guardian" [.var "Alice"],
      no "Alice" "guardian" [.var "Wendy"]],
     [at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      no "Wendy" "retired" []],
     ["Alice"], [], [], []⟩

/-- Undertake of Ward:3, Guardians:6. -/
def children18 : FImp :=
    ⟨[at_ "Wendy" "undertake" [.var "Con"]],
     [at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"]],
     ["Alice"], [], [], ["Con"]⟩

/-- Make guardian of Guardians:2, Children:6. -/
def children19 : FImp :=
    ⟨[at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"],
      no "Wendy" "agreed_guardian" [.any, .var "Bob"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Bob" "person" [],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Carol" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Carol"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"],
      at_ "Wendy" "child" [],
      at_ "Wendy" "all_agreed_guardian" [.var "Carol", .var "Bob"]],
     ["Carol", "Bob"], [], [], []⟩

/-- Make guardian of Guardians:2, the origin of Make guardian. -/
def children19o : FImp :=
    ⟨[at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Bob" "person" [],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Carol" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Carol"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"]],
     ["Carol", "Bob"], [], [], []⟩

/-- Resign of Guardians:2, Children:6. -/
def children20 : FImp :=
    ⟨[no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Wendy" "agreed_end" [.any, .var "Bob"],
      no "Wendy" "agreed_guardian" [.var "Bob", .any],
      no "Wendy" "agreed_end" [.var "Bob", .any]],
     [at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"],
      at_ "Bob" "knows" [.var "Carol"],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"]],
     ["Bob", "Carol"], [], [], []⟩

/-- Resign of Guardians:2, the origin of Resign. -/
def children20o : FImp :=
    ⟨[no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"]],
     [at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"]],
     ["Bob"], [], [], []⟩

/-- End guardian of Guardians:2, Children:6. -/
def children21 : FImp :=
    ⟨[no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Wendy" "agreed_end" [.any, .var "Bob"],
      no "Wendy" "agreed_guardian" [.var "Bob", .any],
      no "Wendy" "agreed_end" [.var "Bob", .any]],
     [at_ "Carol" "knows" [.var "Bob"],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"],
      at_ "Wendy" "all_agreed_end" [.var "Carol", .var "Bob"]],
     ["Carol"], [], [], []⟩

/-- End guardian of Guardians:2, the origin of End guardian. -/
def children21o : FImp :=
    ⟨[no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"]],
     [at_ "Carol" "knows" [.var "Bob"],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"]],
     ["Carol"], [], [], []⟩

/-- Guardian unfriend of Guardians:2, Warded Groups:3, Children:6. -/
def children22 : FImp :=
    ⟨[no "Bob" "friend" [.var "Wendy"],
      no "Wendy" "friend" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Bob" "member" [.any, .var "Wendy"],
      no "Wendy" "member" [.any, .var "Bob"],
      no "Bob" "listed" [.var "Wendy", .any],
      no "Wendy" "listed" [.var "Bob", .any],
      no "Wendy" "agreed_end" [.any, .var "Bob"],
      no "Wendy" "agreed_guardian" [.var "Bob", .any],
      no "Wendy" "agreed_end" [.var "Bob", .any]],
     [at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"],
      at_ "Bob" "knows" [.var "Carol"],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"]],
     ["Bob", "Carol"], [], [], []⟩

/-- Guardian unfriend of Guardians:2, the origin of Guardian unfriend. -/
def children22o : FImp :=
    ⟨[no "Bob" "friend" [.var "Wendy"],
      no "Wendy" "friend" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Bob"]],
     [at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Bob"]],
     ["Bob"], [], [], []⟩

/-- Allow of Guardians:2, Children:6. -/
def children23 : FImp :=
    ⟨[at_ "Wendy" "allowed" [.var "Act"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      no "Wendy" "allowed" [.var "Act"],
      at_ "Wendy" "child" []],
     ["Alice"], [], ["Act"], []⟩

/-- Allow of Guardians:2, the origin of Allow. -/
def children23o : FImp :=
    ⟨[at_ "Wendy" "allowed" [.var "Act"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      no "Wendy" "allowed" [.var "Act"]],
     ["Alice"], [], ["Act"], []⟩

/-- Disallow of Guardians:2. -/
def children24 : FImp :=
    ⟨[no "Wendy" "allowed" [.var "Act"]],
     [at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Wendy" "allowed" [.var "Act"]],
     ["Alice"], [], ["Act"], []⟩

/-- Child acquaint of Guardians:3, Children:2. -/
def children25 : FImp :=
    ⟨[at_ "Wendy" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Wendy" "child" [],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Alice" "guardian" [.var "Wendy"],
      no "Wendy" "retired" []],
     ["Alice", "Bob", "Wendy"], [], [], []⟩

/-- Ward acquaint of Guardians:3, the origin of Child acquaint. -/
def children25o : FImp :=
    ⟨[at_ "Wendy" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Alice" "person" [],
      at_ "Bob" "person" []],
     ["Alice", "Bob"], [], [], []⟩

/-- Child befriend of Guardians:3, Children:2. -/
def children26 : FImp :=
    ⟨[at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Bob" "person" [],
      at_ "Wendy" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      at_ "Wendy" "child" []],
     ["Alice", "Bob", "Wendy"], [], [], []⟩

/-- Ward befriend of Guardians:3, the origin of Child befriend. -/
def children26o : FImp :=
    ⟨[at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Bob" "person" [],
      at_ "Wendy" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"]],
     ["Alice", "Bob"], [], [], []⟩

/-- Judged end of Guardians:3, Warded Groups:3, Children:2. -/
def children27 : FImp :=
    ⟨[no "Wendy" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Wendy"],
      no "Wendy" "member" [.any, .var "Bob"],
      no "Bob" "member" [.any, .var "Wendy"],
      no "Wendy" "listed" [.var "Bob", .any],
      no "Bob" "listed" [.var "Wendy", .any]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Wendy" "allowed" [.str "WardEnd"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "guardian" [.var "Bob"],
      at_ "Wendy" "judges_end" [.var "Bob"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "child" []],
     [], [], [], []⟩

/-- Ward end of Guardians:3, the origin of Judged end. -/
def children27o : FImp :=
    ⟨[no "Wendy" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Wendy" "allowed" [.str "WardEnd"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "guardian" [.var "Bob"],
      at_ "Wendy" "judges_end" [.var "Bob"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"]],
     [], [], [], []⟩

/-- Unfriend of Guardians:3, Warded Groups:3. -/
def children28 : FImp :=
    ⟨[no "Bob" "friend" [.var "Wendy"],
      no "Wendy" "friend" [.var "Bob"],
      no "Bob" "member" [.any, .var "Wendy"],
      no "Wendy" "member" [.any, .var "Bob"],
      no "Bob" "listed" [.var "Wendy", .any],
      no "Wendy" "listed" [.var "Bob", .any]],
     [at_ "Bob" "person" [],
      no "Bob" "guardian" [.var "Wendy"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"]],
     ["Bob"], [], [], []⟩

/-- Unfriend of Guardians:3, the origin of Unfriend. -/
def children28o : FImp :=
    ⟨[no "Bob" "friend" [.var "Wendy"],
      no "Wendy" "friend" [.var "Bob"]],
     [at_ "Bob" "person" [],
      no "Bob" "guardian" [.var "Wendy"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"]],
     ["Bob"], [], [], []⟩

/-- Child unfriend of Guardians:3, Warded Groups:3, Children:2. -/
def children29 : FImp :=
    ⟨[no "Wendy" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Wendy"],
      no "Wendy" "member" [.any, .var "Bob"],
      no "Bob" "member" [.any, .var "Wendy"],
      no "Wendy" "listed" [.var "Bob", .any],
      no "Bob" "listed" [.var "Wendy", .any]],
     [at_ "Alice" "knows" [.var "Bob"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "guardian" [.var "Bob"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"]],
     ["Alice"], [], [], []⟩

/-- Ward unfriend of Guardians:3, the origin of Child unfriend. -/
def children29o : FImp :=
    ⟨[no "Wendy" "friend" [.var "Bob"],
      no "Bob" "friend" [.var "Wendy"]],
     [at_ "Alice" "knows" [.var "Bob"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "guardian" [.var "Bob"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"]],
     ["Alice"], [], [], []⟩

/-- Children acquaint of Guardians:4, Children:2. -/
def children30 : FImp :=
    ⟨[at_ "Wendy" "knows" [.var "Will"],
      at_ "Will" "knows" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Will" "ward" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Wendy" "child" [],
      at_ "Will" "child" [],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Bob" "knows" [.var "Wendy"],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Bob" "guardian" [.var "Will"],
      no "Wendy" "retired" [],
      no "Will" "retired" []],
     ["Alice", "Bob", "Wendy", "Will"], [("Alice", "Bob")], [], []⟩

/-- Wards acquaint of Guardians:4, the origin of Children acquaint. -/
def children30o : FImp :=
    ⟨[at_ "Wendy" "knows" [.var "Will"],
      at_ "Will" "knows" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Will" "ward" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Alice" "person" [],
      at_ "Bob" "person" [],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Bob" "knows" [.var "Alice"]],
     ["Alice", "Bob"], [("Alice", "Bob")], [], []⟩

/-- Children befriend of Guardians:4, Children:2. -/
def children31 : FImp :=
    ⟨[at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Wendy" "knows" [.var "Will"],
      at_ "Will" "knows" [.var "Wendy"],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      at_ "Wendy" "child" [],
      at_ "Will" "child" []],
     ["Alice", "Bob", "Wendy", "Will"], [("Alice", "Bob")], [], []⟩

/-- Wards befriend of Guardians:4, the origin of Children befriend. -/
def children31o : FImp :=
    ⟨[at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Wendy" "knows" [.var "Will"],
      at_ "Will" "knows" [.var "Wendy"],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"]],
     ["Alice", "Bob"], [("Alice", "Bob")], [], []⟩

/-- Children of one guardian befriend of Guardians:4, Children:2. -/
def children32 : FImp :=
    ⟨[at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Alice" "guardian" [.var "Will"],
      at_ "Will" "has_guardian" [.var "Alice"],
      at_ "Wendy" "knows" [.var "Will"],
      at_ "Will" "knows" [.var "Wendy"],
      at_ "Wendy" "child" [],
      at_ "Will" "child" []],
     ["Alice", "Wendy", "Will"], [], [], []⟩

/-- Wards of one guardian befriend of Guardians:4, the origin of Children of one guardian befriend. -/
def children32o : FImp :=
    ⟨[at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Alice" "guardian" [.var "Will"],
      at_ "Will" "has_guardian" [.var "Alice"],
      at_ "Wendy" "knows" [.var "Will"],
      at_ "Will" "knows" [.var "Wendy"]],
     ["Alice"], [], [], []⟩

/-- Retired guardian of Guardians:5. -/
def children33 : FImp :=
    ⟨[no "Dave" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Dave"]],
     [at_ "Wendy" "retired" [],
      at_ "Dave" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Dave"]],
     [], [], [], []⟩

/-- Retired friend of Guardians:5. -/
def children34 : FImp :=
    ⟨[no "Wendy" "friend" [.var "Dave"],
      no "Dave" "friend" [.var "Wendy"]],
     [at_ "Wendy" "retired" [],
      at_ "Wendy" "friend" [.var "Dave"],
      at_ "Dave" "friend" [.var "Wendy"]],
     [], [], [], []⟩

/-- Child message of Warded Groups:1, Children:2. -/
def children35 : FImp :=
    ⟨[at_ "Bob" "message" [.var "Wendy", .var "Text"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      no "Bob" "retired" [],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "child" []],
     ["Wendy"], [], ["Text"], []⟩

/-- Ward message of Warded Groups:1, the origin of Child message. -/
def children35o : FImp :=
    ⟨[at_ "Bob" "message" [.var "Wendy", .var "Text"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      no "Bob" "retired" [],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"]],
     ["Wendy"], [], ["Text"], []⟩

/-- Child post of Warded Groups:1, Children:3. -/
def children36 : FImp :=
    ⟨[at_ "Alice" "posted" [.var "Text", .var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "leader" [.var "Grupo"],
      no "Alice" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "posted" [.var "Text", .var "Wendy", .var "Grupo"],
      at_ "Wendy" "child" []],
     ["Wendy"], [("Alice", "Wendy")], ["Grupo", "Text"], []⟩

/-- Ward post of Warded Groups:1, the origin of Child post. -/
def children36o : FImp :=
    ⟨[at_ "Alice" "posted" [.var "Text", .var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Alice" "leader" [.var "Grupo"],
      no "Alice" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "posted" [.var "Text", .var "Wendy", .var "Grupo"]],
     ["Wendy"], [("Alice", "Wendy")], ["Grupo", "Text"], []⟩

/-- Child post own of Warded Groups:1, Children:3. -/
def children37 : FImp :=
    ⟨[at_ "Wendy" "posted" [.var "Text", .var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "posted" [.var "Text", .var "Wendy", .var "Grupo"],
      at_ "Wendy" "child" []],
     ["Wendy"], [], ["Grupo", "Text"], []⟩

/-- Ward post own of Warded Groups:1, the origin of Child post own. -/
def children37o : FImp :=
    ⟨[at_ "Wendy" "posted" [.var "Text", .var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "posted" [.var "Text", .var "Wendy", .var "Grupo"]],
     ["Wendy"], [], ["Grupo", "Text"], []⟩

/-- Child create of Warded Groups:2, Children:3. -/
def children38 : FImp :=
    ⟨[at_ "Wendy" "group_named" [.var "Grupo"],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      no "Wendy" "group_named" [.var "Grupo"],
      at_ "Wendy" "child" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"]],
     ["Wendy", "Alice"], [], ["Grupo"], []⟩

/-- Ward create of Warded Groups:2, the origin of Child create. -/
def children38o : FImp :=
    ⟨[at_ "Wendy" "group_named" [.var "Grupo"],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      no "Wendy" "group_named" [.var "Grupo"]],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Child close of Warded Groups:2, Children:3. -/
def children39 : FImp :=
    ⟨[no "Wendy" "leader" [.var "Grupo"],
      no "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"],
      at_ "Wendy" "child" []],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Ward close of Warded Groups:2, the origin of Child close. -/
def children39o : FImp :=
    ⟨[no "Wendy" "leader" [.var "Grupo"],
      no "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Guardian close of Warded Groups:2. -/
def children40 : FImp :=
    ⟨[no "Wendy" "leader" [.var "Grupo"],
      no "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     ["Alice"], [], ["Grupo"], []⟩

/-- Child join of Warded Groups:3, Children:3. -/
def children41 : FImp :=
    ⟨[at_ "Wendy" "member" [.var "Grupo", .var "Bob"],
      at_ "Bob" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Bob" "leader" [.var "Grupo"],
      at_ "Bob" "person" [],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      no "Wendy" "person" [],
      no "Wendy" "retired" [],
      at_ "Alice" "person" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Wendy" "member" [.var "Grupo", .var "Bob"],
      at_ "Wendy" "child" []],
     ["Bob", "Alice", "Wendy"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Ward join of Warded Groups:3, the origin of Child join. -/
def children41o : FImp :=
    ⟨[at_ "Wendy" "member" [.var "Grupo", .var "Bob"],
      at_ "Bob" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Bob" "leader" [.var "Grupo"],
      at_ "Bob" "person" [],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      no "Wendy" "person" [],
      no "Wendy" "retired" [],
      at_ "Alice" "person" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Wendy" "member" [.var "Grupo", .var "Bob"]],
     ["Bob", "Alice"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Guardian join of Warded Groups:3, Children:3. -/
def children42 : FImp :=
    ⟨[at_ "Wendy" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "person" [],
      at_ "Alice" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Alice"],
      no "Wendy" "person" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      no "Wendy" "member" [.var "Grupo", .var "Alice"],
      at_ "Wendy" "child" []],
     ["Alice", "Wendy"], [], ["Grupo"], []⟩

/-- Guardian join of Warded Groups:3, the origin of Guardian join. -/
def children42o : FImp :=
    ⟨[at_ "Wendy" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Alice" "leader" [.var "Grupo"],
      at_ "Alice" "person" [],
      at_ "Alice" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Alice"],
      no "Wendy" "person" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      no "Wendy" "member" [.var "Grupo", .var "Alice"]],
     ["Alice"], [], ["Grupo"], []⟩

/-- Children join of Warded Groups:3, Children:3. -/
def children43 : FImp :=
    ⟨[at_ "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Will", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Bob" "guardian" [.var "Will"],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "child" [],
      at_ "Will" "child" []],
     ["Wendy", "Will", "Alice", "Bob"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Wards join of Warded Groups:3, the origin of Children join. -/
def children43o : FImp :=
    ⟨[at_ "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Will", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Bob" "guardian" [.var "Will"],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Will" "member" [.var "Grupo", .var "Wendy"]],
     ["Wendy", "Will", "Alice", "Bob"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Children of one guardian join of Warded Groups:3, Children:3. -/
def children44 : FImp :=
    ⟨[at_ "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Will", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Will"],
      no "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "child" [],
      at_ "Will" "child" []],
     ["Wendy", "Will", "Alice"], [], ["Grupo"], []⟩

/-- Wards of one guardian join of Warded Groups:3, the origin of Children of one guardian join. -/
def children44o : FImp :=
    ⟨[at_ "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Will", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Will"],
      no "Will" "member" [.var "Grupo", .var "Wendy"]],
     ["Wendy", "Will", "Alice"], [], ["Grupo"], []⟩

/-- Child withdraw of Warded Groups:3, Children:3. -/
def children45 : FImp :=
    ⟨[no "Wendy" "member" [.var "Grupo", .var "Bob"],
      no "Bob" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Alice" "knows" [.var "Bob"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "member" [.var "Grupo", .var "Bob"],
      at_ "Bob" "listed" [.var "Wendy", .var "Grupo"]],
     ["Alice"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Child leave of Warded Groups:3, Children:3. -/
def children46 : FImp :=
    ⟨[no "Wendy" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Wendy", .var "Grupo"],
      at_ "Wendy" "child" []],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Ward leave of Warded Groups:3, the origin of Child leave. -/
def children46o : FImp :=
    ⟨[no "Wendy" "member" [.var "Grupo", .var "Alice"],
      no "Alice" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Alice"],
      at_ "Alice" "listed" [.var "Wendy", .var "Grupo"]],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Child remove of Warded Groups:3, Children:3. -/
def children47 : FImp :=
    ⟨[no "Bob" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Bob" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Bob", .var "Grupo"],
      at_ "Wendy" "child" []],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Ward remove of Warded Groups:3, the origin of Child remove. -/
def children47o : FImp :=
    ⟨[no "Bob" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Bob" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Bob", .var "Grupo"]],
     ["Wendy"], [], ["Grupo"], []⟩

/-- Retired member of Warded Groups:3. -/
def children48 : FImp :=
    ⟨[no "Wendy" "member" [.var "Grupo", .var "Dave"],
      no "Dave" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "retired" [],
      at_ "Wendy" "member" [.var "Grupo", .var "Dave"],
      at_ "Dave" "listed" [.var "Wendy", .var "Grupo"]],
     [], [], ["Grupo"], []⟩

/-- Retired leader of Warded Groups:3. -/
def children49 : FImp :=
    ⟨[no "Wendy" "leader" [.var "Grupo"],
      no "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Wendy" "retired" [],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [], [], ["Grupo"], []⟩

/-- Child end of Children:2. -/
def children50 : FImp :=
    ⟨[no "Wendy" "friend" [.var "Dave"],
      no "Dave" "friend" [.var "Wendy"],
      no "Wendy" "member" [.any, .var "Dave"],
      no "Dave" "member" [.any, .var "Wendy"],
      no "Wendy" "listed" [.var "Dave", .any],
      no "Dave" "listed" [.var "Wendy", .any]],
     [at_ "Wendy" "child" [],
      no "Wendy" "retired" [],
      no "Wendy" "has_guardian" [.var "Dave"],
      no "Dave" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Dave"],
      at_ "Dave" "friend" [.var "Wendy"]],
     ["Wendy"], [], [], []⟩

/-- Introduce friend of Children:2. -/
def children51 : FImp :=
    ⟨[at_ "Alice" "knows" [.var "Dave"],
      at_ "Wendy" "made_known" [.var "Dave", .var "Alice"]],
     [at_ "Wendy" "child" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Wendy" "friend" [.var "Dave"],
      no "Wendy" "made_known" [.var "Dave", .var "Alice"]],
     [], [], [], []⟩

/-- Child add of Children:3. -/
def children52 : FImp :=
    ⟨[at_ "Will" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Will", .var "Grupo"]],
     [at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "child" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Will"],
      at_ "Will" "friend" [.var "Alice"],
      at_ "Will" "child" [],
      no "Will" "retired" [],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Bob" "guardian" [.var "Will"],
      no "Will" "member" [.var "Grupo", .var "Wendy"]],
     ["Wendy", "Will", "Alice", "Bob"], [], ["Grupo"], []⟩

/-- Introduce leader of Children:3. -/
def children53 : FImp :=
    ⟨[at_ "Alice" "knows" [.var "Dave"],
      at_ "Wendy" "made_known" [.var "Dave", .var "Alice"]],
     [at_ "Wendy" "child" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Wendy" "member" [.var "Grupo", .var "Dave"],
      no "Wendy" "made_known" [.var "Dave", .var "Alice"]],
     [], [], ["Grupo"], []⟩

/-- Agree to guardian of Children:6. -/
def children54 : FImp :=
    ⟨[at_ "Wendy" "agreed_guardian" [.var "Carol", .var "Bob"]],
     [at_ "Wendy" "child" [],
      no "Wendy" "retired" [],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Carol" "knows" [.var "Bob"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Wendy" "agreed_guardian" [.var "Carol", .var "Bob"]],
     ["Carol"], [], [], []⟩

/-- Withdraw agreement to guardian of Children:6. -/
def children55 : FImp :=
    ⟨[no "Wendy" "agreed_guardian" [.var "Carol", .var "Bob"]],
     [at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Carol" "knows" [.var "Bob"],
      at_ "Wendy" "agreed_guardian" [.var "Carol", .var "Bob"]],
     ["Carol"], [], [], []⟩

/-- Agree to end of Children:6. -/
def children56 : FImp :=
    ⟨[at_ "Wendy" "agreed_end" [.var "Carol", .var "Bob"]],
     [at_ "Wendy" "child" [],
      no "Wendy" "retired" [],
      at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Carol" "knows" [.var "Bob"],
      at_ "Wendy" "has_guardian" [.var "Bob"],
      no "Wendy" "agreed_end" [.var "Carol", .var "Bob"]],
     ["Carol"], [], [], []⟩

/-- Withdraw agreement to end of Children:6. -/
def children57 : FImp :=
    ⟨[no "Wendy" "agreed_end" [.var "Carol", .var "Bob"]],
     [at_ "Carol" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Carol"],
      at_ "Carol" "knows" [.var "Bob"],
      at_ "Wendy" "agreed_end" [.var "Carol", .var "Bob"]],
     ["Carol"], [], [], []⟩

/-- Person add of Warded Groups:3, Children:3. -/
def children58 : FImp :=
    ⟨[at_ "Bob" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Bob" "person" [],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Bob" "member" [.var "Grupo", .var "Wendy"],
      at_ "Bob" "child" [],
      at_ "Bob" "person" []],
     ["Wendy", "Bob", "Alice"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Ward add of Warded Groups:3, the origin of Person add. -/
def children58o : FImp :=
    ⟨[at_ "Bob" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Bob", .var "Grupo"]],
     [at_ "Bob" "person" [],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Wendy"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      no "Bob" "member" [.var "Grupo", .var "Wendy"]],
     ["Wendy", "Bob", "Alice"], [("Alice", "Bob")], ["Grupo"], []⟩

/-- Make child guardian of Guardians:2, Children:6. -/
def children59 : FImp :=
    ⟨[at_ "Will" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Will"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Bob" "guardian" [.var "Will"],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      no "Wendy" "guardian" [.var "Will"],
      no "Will" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Will"],
      at_ "Wendy" "child" [],
      at_ "Will" "child" [],
      at_ "Will" "person" []],
     ["Alice", "Bob"], [], [], []⟩

/-- Make ward guardian of Guardians:2, the origin of Make child guardian. -/
def children59o : FImp :=
    ⟨[at_ "Will" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Will"]],
     [at_ "Wendy" "ward" [],
      no "Wendy" "retired" [],
      at_ "Will" "ward" [],
      no "Will" "retired" [],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Bob" "guardian" [.var "Will"],
      at_ "Will" "has_guardian" [.var "Bob"],
      at_ "Alice" "friend" [.var "Bob"],
      at_ "Bob" "friend" [.var "Alice"],
      at_ "Alice" "knows" [.var "Will"],
      at_ "Will" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Will"],
      no "Wendy" "guardian" [.var "Will"],
      no "Will" "guardian" [.var "Wendy"],
      no "Wendy" "has_guardian" [.var "Will"]],
     ["Alice", "Bob"], [], [], []⟩

/-- Children, with its 59 implications. -/
def children : FContract where
  name := "Children"
  text := "Children"
  decls := [
    ⟨"knows", false, true, "Acquaintance"⟩,
    ⟨"friend", false, false, "Friendship"⟩,
    ⟨"message", false, false, "Groups"⟩,
    ⟨"group_named", false, false, "Groups"⟩,
    ⟨"leader", false, false, "Groups"⟩,
    ⟨"member", false, false, "Groups"⟩,
    ⟨"listed", false, false, "Groups"⟩,
    ⟨"posted", false, false, "Groups"⟩,
    ⟨"group_message", false, false, "Groups"⟩,
    ⟨"group_delivered", false, false, "Groups"⟩,
    ⟨"ward", false, false, "Ward"⟩,
    ⟨"has_guardian", false, false, "Ward"⟩,
    ⟨"guardian", false, false, "Ward"⟩,
    ⟨"retired", false, false, "Ward"⟩,
    ⟨"creator", false, false, "Guardians"⟩,
    ⟨"allowed", false, false, "Guardians"⟩,
    ⟨"judges_end", true, false, "Guardians"⟩,
    ⟨"child", false, false, "Children"⟩,
    ⟨"made_known", false, false, "Children"⟩,
    ⟨"agreed_guardian", false, false, "Children"⟩,
    ⟨"agreed_end", false, false, "Children"⟩,
    ⟨"all_agreed_guardian", true, false, "Children"⟩,
    ⟨"all_agreed_end", true, false, "Children"⟩]
  acts := [
    ⟨"Befriend", children1, "Friendship", "Befriend", children1⟩,
    ⟨"Person unfriend", children2, "Friendship", "Unfriend", children2o⟩,
    ⟨"Message", children3, "Groups", "Message", children3o⟩,
    ⟨"Create", children4, "Groups", "Create", children4o⟩,
    ⟨"Close", children5, "Groups", "Close", children5o⟩,
    ⟨"Close member", children6, "Groups", "Close member", children6⟩,
    ⟨"Join", children7, "Groups", "Join", children7o⟩,
    ⟨"Remove", children8, "Groups", "Remove", children8⟩,
    ⟨"Leave", children9, "Groups", "Leave", children9⟩,
    ⟨"Post", children10, "Groups", "Post", children10o⟩,
    ⟨"Post own", children11, "Groups", "Post own", children11o⟩,
    ⟨"Deliver", children12, "Groups", "Deliver", children12o⟩,
    ⟨"Deliver leader", children13, "Groups", "Deliver leader", children13o⟩,
    ⟨"Acquaint", children14, "Acquaintance", "Acquaint", children14⟩,
    ⟨"Introduce", children15, "Acquaintance", "Introduce", children15⟩,
    ⟨"Enter", children16, "Ward", "Create", children16o⟩,
    ⟨"Of age", children17, "Ward", "Retire", children17⟩,
    ⟨"Undertake", children18, "Ward", "Undertake", children18⟩,
    ⟨"Make guardian", children19, "Guardians", "Make guardian", children19o⟩,
    ⟨"Resign", children20, "Guardians", "Resign", children20o⟩,
    ⟨"End guardian", children21, "Guardians", "End guardian", children21o⟩,
    ⟨"Guardian unfriend", children22, "Guardians", "Guardian unfriend", children22o⟩,
    ⟨"Allow", children23, "Guardians", "Allow", children23o⟩,
    ⟨"Disallow", children24, "Guardians", "Disallow", children24⟩,
    ⟨"Child acquaint", children25, "Guardians", "Ward acquaint", children25o⟩,
    ⟨"Child befriend", children26, "Guardians", "Ward befriend", children26o⟩,
    ⟨"Judged end", children27, "Guardians", "Ward end", children27o⟩,
    ⟨"Unfriend", children28, "Guardians", "Unfriend", children28o⟩,
    ⟨"Child unfriend", children29, "Guardians", "Ward unfriend", children29o⟩,
    ⟨"Children acquaint", children30, "Guardians", "Wards acquaint", children30o⟩,
    ⟨"Children befriend", children31, "Guardians", "Wards befriend", children31o⟩,
    ⟨"Children of one guardian befriend", children32, "Guardians", "Wards of one guardian befriend", children32o⟩,
    ⟨"Retired guardian", children33, "Guardians", "Retired guardian", children33⟩,
    ⟨"Retired friend", children34, "Guardians", "Retired friend", children34⟩,
    ⟨"Child message", children35, "Warded Groups", "Ward message", children35o⟩,
    ⟨"Child post", children36, "Warded Groups", "Ward post", children36o⟩,
    ⟨"Child post own", children37, "Warded Groups", "Ward post own", children37o⟩,
    ⟨"Child create", children38, "Warded Groups", "Ward create", children38o⟩,
    ⟨"Child close", children39, "Warded Groups", "Ward close", children39o⟩,
    ⟨"Guardian close", children40, "Warded Groups", "Guardian close", children40⟩,
    ⟨"Child join", children41, "Warded Groups", "Ward join", children41o⟩,
    ⟨"Guardian join", children42, "Warded Groups", "Guardian join", children42o⟩,
    ⟨"Children join", children43, "Warded Groups", "Wards join", children43o⟩,
    ⟨"Children of one guardian join", children44, "Warded Groups", "Wards of one guardian join", children44o⟩,
    ⟨"Child withdraw", children45, "Warded Groups", "Ward withdraw", children45⟩,
    ⟨"Child leave", children46, "Warded Groups", "Ward leave", children46o⟩,
    ⟨"Child remove", children47, "Warded Groups", "Ward remove", children47o⟩,
    ⟨"Retired member", children48, "Warded Groups", "Retired member", children48⟩,
    ⟨"Retired leader", children49, "Warded Groups", "Retired leader", children49⟩,
    ⟨"Child end", children50, "Children", "Child end", children50⟩,
    ⟨"Introduce friend", children51, "Children", "Introduce friend", children51⟩,
    ⟨"Child add", children52, "Children", "Child add", children52⟩,
    ⟨"Introduce leader", children53, "Children", "Introduce leader", children53⟩,
    ⟨"Agree to guardian", children54, "Children", "Agree to guardian", children54⟩,
    ⟨"Withdraw agreement to guardian", children55, "Children", "Withdraw agreement to guardian", children55⟩,
    ⟨"Agree to end", children56, "Children", "Agree to end", children56⟩,
    ⟨"Withdraw agreement to end", children57, "Children", "Withdraw agreement to end", children57⟩,
    ⟨"Person add", children58, "Warded Groups", "Ward add", children58o⟩,
    ⟨"Make child guardian", children59, "Guardians", "Make ward guardian", children59o⟩]

/-- Of age of Ward:2, Guardians:5, Warded Groups:3, Children:4, Child Browsing:1. -/
def browsing17 : FImp :=
    ⟨[at_ "Wendy" "retired" [],
      no "Wendy" "has_guardian" [.var "Alice"],
      no "Alice" "guardian" [.var "Wendy"],
      no "Wendy" "site" [.any]],
     [at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      no "Wendy" "retired" []],
     ["Alice"], [], [], []⟩

/-- Allow of Child Browsing:1. -/
def browsing58 : FImp :=
    ⟨[at_ "Wendy" "site" [.var "Site"]],
     [at_ "Wendy" "child" [],
      no "Wendy" "retired" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      no "Wendy" "site" [.var "Site"]],
     ["Wendy", "Alice"], [], ["Site"], []⟩

/-- Disallow of Child Browsing:1. -/
def browsing59 : FImp :=
    ⟨[no "Wendy" "site" [.var "Site"]],
     [at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "site" [.var "Site"]],
     ["Alice"], [], ["Site"], []⟩

/-- Child Browsing, with its 61 implications. -/
def browsing : FContract where
  name := "Child Browsing"
  text := "Child Browsing"
  decls := [
    ⟨"knows", false, true, "Acquaintance"⟩,
    ⟨"friend", false, false, "Friendship"⟩,
    ⟨"message", false, false, "Groups"⟩,
    ⟨"group_named", false, false, "Groups"⟩,
    ⟨"leader", false, false, "Groups"⟩,
    ⟨"member", false, false, "Groups"⟩,
    ⟨"listed", false, false, "Groups"⟩,
    ⟨"posted", false, false, "Groups"⟩,
    ⟨"group_message", false, false, "Groups"⟩,
    ⟨"group_delivered", false, false, "Groups"⟩,
    ⟨"ward", false, false, "Ward"⟩,
    ⟨"has_guardian", false, false, "Ward"⟩,
    ⟨"guardian", false, false, "Ward"⟩,
    ⟨"retired", false, false, "Ward"⟩,
    ⟨"creator", false, false, "Guardians"⟩,
    ⟨"allowed", false, false, "Guardians"⟩,
    ⟨"judges_end", true, false, "Guardians"⟩,
    ⟨"child", false, false, "Children"⟩,
    ⟨"made_known", false, false, "Children"⟩,
    ⟨"agreed_guardian", false, false, "Children"⟩,
    ⟨"agreed_end", false, false, "Children"⟩,
    ⟨"all_agreed_guardian", true, false, "Children"⟩,
    ⟨"all_agreed_end", true, false, "Children"⟩,
    ⟨"site", false, false, "Child Browsing"⟩]
  acts := [
    ⟨"Befriend", children1, "Friendship", "Befriend", children1⟩,
    ⟨"Person unfriend", children2, "Friendship", "Unfriend", children2o⟩,
    ⟨"Message", children3, "Groups", "Message", children3o⟩,
    ⟨"Create", children4, "Groups", "Create", children4o⟩,
    ⟨"Close", children5, "Groups", "Close", children5o⟩,
    ⟨"Close member", children6, "Groups", "Close member", children6⟩,
    ⟨"Join", children7, "Groups", "Join", children7o⟩,
    ⟨"Remove", children8, "Groups", "Remove", children8⟩,
    ⟨"Leave", children9, "Groups", "Leave", children9⟩,
    ⟨"Post", children10, "Groups", "Post", children10o⟩,
    ⟨"Post own", children11, "Groups", "Post own", children11o⟩,
    ⟨"Deliver", children12, "Groups", "Deliver", children12o⟩,
    ⟨"Deliver leader", children13, "Groups", "Deliver leader", children13o⟩,
    ⟨"Acquaint", children14, "Acquaintance", "Acquaint", children14⟩,
    ⟨"Introduce", children15, "Acquaintance", "Introduce", children15⟩,
    ⟨"Enter", children16, "Ward", "Create", children16o⟩,
    ⟨"Of age", browsing17, "Ward", "Retire", children17⟩,
    ⟨"Undertake", children18, "Ward", "Undertake", children18⟩,
    ⟨"Make guardian", children19, "Guardians", "Make guardian", children19o⟩,
    ⟨"Resign", children20, "Guardians", "Resign", children20o⟩,
    ⟨"End guardian", children21, "Guardians", "End guardian", children21o⟩,
    ⟨"Guardian unfriend", children22, "Guardians", "Guardian unfriend", children22o⟩,
    ⟨"Allow", children23, "Guardians", "Allow", children23o⟩,
    ⟨"Disallow", children24, "Guardians", "Disallow", children24⟩,
    ⟨"Child acquaint", children25, "Guardians", "Ward acquaint", children25o⟩,
    ⟨"Child befriend", children26, "Guardians", "Ward befriend", children26o⟩,
    ⟨"Judged end", children27, "Guardians", "Ward end", children27o⟩,
    ⟨"Unfriend", children28, "Guardians", "Unfriend", children28o⟩,
    ⟨"Child unfriend", children29, "Guardians", "Ward unfriend", children29o⟩,
    ⟨"Children acquaint", children30, "Guardians", "Wards acquaint", children30o⟩,
    ⟨"Children befriend", children31, "Guardians", "Wards befriend", children31o⟩,
    ⟨"Children of one guardian befriend", children32, "Guardians", "Wards of one guardian befriend", children32o⟩,
    ⟨"Retired guardian", children33, "Guardians", "Retired guardian", children33⟩,
    ⟨"Retired friend", children34, "Guardians", "Retired friend", children34⟩,
    ⟨"Child message", children35, "Warded Groups", "Ward message", children35o⟩,
    ⟨"Child post", children36, "Warded Groups", "Ward post", children36o⟩,
    ⟨"Child post own", children37, "Warded Groups", "Ward post own", children37o⟩,
    ⟨"Child create", children38, "Warded Groups", "Ward create", children38o⟩,
    ⟨"Child close", children39, "Warded Groups", "Ward close", children39o⟩,
    ⟨"Guardian close", children40, "Warded Groups", "Guardian close", children40⟩,
    ⟨"Child join", children41, "Warded Groups", "Ward join", children41o⟩,
    ⟨"Guardian join", children42, "Warded Groups", "Guardian join", children42o⟩,
    ⟨"Children join", children43, "Warded Groups", "Wards join", children43o⟩,
    ⟨"Children of one guardian join", children44, "Warded Groups", "Wards of one guardian join", children44o⟩,
    ⟨"Child withdraw", children45, "Warded Groups", "Ward withdraw", children45⟩,
    ⟨"Child leave", children46, "Warded Groups", "Ward leave", children46o⟩,
    ⟨"Child remove", children47, "Warded Groups", "Ward remove", children47o⟩,
    ⟨"Retired member", children48, "Warded Groups", "Retired member", children48⟩,
    ⟨"Retired leader", children49, "Warded Groups", "Retired leader", children49⟩,
    ⟨"Child end", children50, "Children", "Child end", children50⟩,
    ⟨"Introduce friend", children51, "Children", "Introduce friend", children51⟩,
    ⟨"Child add", children52, "Children", "Child add", children52⟩,
    ⟨"Introduce leader", children53, "Children", "Introduce leader", children53⟩,
    ⟨"Agree to guardian", children54, "Children", "Agree to guardian", children54⟩,
    ⟨"Withdraw agreement to guardian", children55, "Children", "Withdraw agreement to guardian", children55⟩,
    ⟨"Agree to end", children56, "Children", "Agree to end", children56⟩,
    ⟨"Withdraw agreement to end", children57, "Children", "Withdraw agreement to end", children57⟩,
    ⟨"Allow", browsing58, "Child Browsing", "Allow", browsing58⟩,
    ⟨"Disallow", browsing59, "Child Browsing", "Disallow", browsing59⟩,
    ⟨"Person add", children58, "Warded Groups", "Ward add", children58o⟩,
    ⟨"Make child guardian", children59, "Guardians", "Make ward guardian", children59o⟩]

end Grassroots.CSSN
