/-
The implications of Carers, printed by scripts/children.py.  Do not edit.
Source: EShapiro2/Children, commit 9f777c0, contracts/Carers.
-/
import Grassroots.CSSN.Children

namespace Grassroots.CSSN

/-- Guardian close of Warded Groups:2, Carers:3. -/
def carers40 : FImp :=
    ⟨[no "Wendy" "leader" [.var "Grupo"],
      no "Wendy" "member" [.var "Grupo", .var "Wendy"],
      no "Wendy" "listed" [.var "Wendy", .var "Grupo"]],
     [at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "leader" [.var "Grupo"],
      at_ "Wendy" "member" [.var "Grupo", .var "Wendy"],
      at_ "Wendy" "listed" [.var "Wendy", .var "Grupo"],
      at_ "Wendy" "has_guardian" [.var "Alice"]],
     ["Alice"], [], ["Grupo"], []⟩

/-- Enter in care of Carers:1. -/
def carers58 : FImp :=
    ⟨[at_ "Wendy" "ward" [],
      at_ "Wendy" "child" [],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Alice" "creator" [.var "Wendy"],
      at_ "Alice" "knows" [.var "Wendy"],
      at_ "Wendy" "knows" [.var "Alice"],
      at_ "Alice" "friend" [.var "Wendy"],
      at_ "Wendy" "friend" [.var "Alice"],
      at_ "Alice" "carer" [.var "Wendy"]],
     [at_ "Alice" "person" []],
     ["Alice"], [], [], []⟩

/-- Remove guardian of Carers:3. -/
def carers59 : FImp :=
    ⟨[at_ "Wendy" "removed_guardian" [.var "Bob"],
      no "Wendy" "has_guardian" [.var "Bob"],
      no "Wendy" "agreed_end" [.any, .var "Bob"],
      no "Wendy" "agreed_guardian" [.var "Bob", .any],
      no "Wendy" "agreed_end" [.var "Bob", .any]],
     [at_ "Wendy" "child" [],
      at_ "Alice" "knows" [.var "Bob"],
      at_ "Alice" "guardian" [.var "Wendy"],
      at_ "Wendy" "has_guardian" [.var "Alice"],
      at_ "Wendy" "has_guardian" [.var "Bob"],
      at_ "Wendy" "all_agreed_end" [.var "Alice", .var "Bob"]],
     ["Alice"], [], [], []⟩

/-- Removed guardian of Carers:3. -/
def carers60 : FImp :=
    ⟨[no "Bob" "guardian" [.var "Wendy"],
      no "Wendy" "removed_guardian" [.var "Bob"]],
     [at_ "Wendy" "child" [],
      at_ "Bob" "guardian" [.var "Wendy"],
      at_ "Wendy" "removed_guardian" [.var "Bob"]],
     [], [], [], []⟩

/-- Carers, with its 62 implications. -/
def carers : FContract where
  name := "Carers"
  text := "Carers"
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
    ⟨"carer", false, false, "Carers"⟩,
    ⟨"removed_guardian", false, false, "Carers"⟩]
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
    ⟨"Guardian close", carers40, "Warded Groups", "Guardian close", children40⟩,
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
    ⟨"Enter in care", carers58, "Carers", "Enter in care", carers58⟩,
    ⟨"Remove guardian", carers59, "Carers", "Remove guardian", carers59⟩,
    ⟨"Removed guardian", carers60, "Carers", "Removed guardian", carers60⟩,
    ⟨"Person add", children58, "Warded Groups", "Ward add", children58o⟩,
    ⟨"Make child guardian", children59, "Guardians", "Make ward guardian", children59o⟩]

end Grassroots.CSSN
