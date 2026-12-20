import Proofs.QuicOnClientHelloRemember
import Proofs.QuicOnClientHelloBounds

namespace Quic.OnClientHello.Registered

open Quic.Baseline
open Quic.TPRead (Wire)

def selectKey (q : Offers) (tag off count : Nat) : Offers :=
  {q with share := some ⟨tag,off,count⟩}

def chooseKey (q : Offers) (tag off count : Nat) : Offers :=
  {q with share := choose q.share tag off count}

theorem selectedFlags (q : Offers) (tag off count : Nat) :
    indicators (selectKey q tag off count) = indicators q ||| 128 := by
  cases h : q.share <;> simp [selectKey,indicators,h,BitVec.or_assoc]

theorem priorGroup {q : Offers} {bound : Nat} (fits : ShareFits bound q.share) :
    chosenGroup q = 29 ↔ q.share.map Share.group = some 29 := by
  cases h : q.share with
  | none => simp [chosenGroup,h]
  | some key =>
    rcases (fits key h).2 with ⟨a,_⟩ | ⟨a,_⟩ <;> simp [chosenGroup,h,a] <;> decide

theorem chooseCases {q : Offers} {bound : Nat} (fits : ShareFits bound q.share)
    (tag off count : Nat) :
    chooseKey q tag off count =
      if tag = 29 then
        if count = 32 then selectKey q tag off count else q
      else if tag = 23 then
        if chosenGroup q = 29 then q
        else if count = 65 then selectKey q tag off count else q
      else q := by
  simp only [priorGroup fits]
  by_cases h : tag = 29
  · subst tag
    by_cases c : count = 32
    · subst count; simp [chooseKey,choose,selectKey]
    · simp [chooseKey,choose,c]
  by_cases j : tag = 23
  · subst tag
    by_cases old : q.share.map Share.group = some 29
    · simp [chooseKey,choose,old]
    by_cases c : count = 65
    · subst count; simp [chooseKey,choose,selectKey,old]
    · simp [chooseKey,choose,old,c]
  simp [chooseKey,choose,h,j]

end Quic.OnClientHello.Registered
