import Proofs.QuicStreamFreeShape

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

inductive Phase where
  | enter | loop (rx : Bool) | index | seek (i : Nat) | unlinked | returned

inductive Action where
  | enter
  | pop (rx : Bool) (offset : Nat) (before : Shape)
  | empty (rx : Bool)
  | index (head : Nat)
  | seek (slot next : Nat)
  | clear

def headPos (l : Layout) (rx : Bool) :=
  if rx then StreamDropRx.headField l.stream else StreamDrop.headField l.stream

def detach (l : Layout) (rx : Bool) (rest : List Nat) : Write :=
  ⟨headPos l rx, 8, StreamDrop.first rest⟩

def afterLoop (rx : Bool) : Phase := if rx then .index else .loop true

def afterCompare (l : Layout) (j : Nat) : Phase :=
  if j = l.index then .unlinked else .seek j

def afterLink (l : Layout) (m : Bytes) (p j : Nat) : Bytes :=
  if j = l.index then (Write.mk p 8 (front l.later)).apply m else m

/-- These are facts about the mathematical input at a control point.
    They contain no postulates about the machine, fetch or execution. -/
inductive Segment (l : Layout) (n start : Nat) :
    Phase → Bytes → Action → Phase → Bytes → Prop where
  | enter {m} (directory : Directory l m start) :
      Segment l n start .enter m .enter (.loop false) m
  | pop {m rx off rest}
      (head : readLE m (headPos l rx) 8 = off)
      (next : readLE m off 8 = StreamDrop.first rest)
      (bounds : 0 < off ∧ off + 8 ≤ n ∧ off % 8 = 0)
      (h : Heap ((detach l rx rest).apply m) n)
      (own : ∃ b, allocatedBlock h off = some b) :
      Segment l n start (.loop rx) m (.pop rx off (shape h)) (.loop rx) (after h off)
  | empty {m rx} (done : readLE m (headPos l rx) 8 = 0) :
      Segment l n start (.loop rx) m (.empty rx) (afterLoop rx) m
  | index {m j} (d : Directory l m start) (head : readLE m l.root 8 = j) :
      Segment l n start .index m (.index j) (afterCompare l j) (afterLink l m l.root j)
  | seek {m i j} (d : Directory l m start) (valid : i < l.streams)
      (next : readLE m (l.next i) 8 = j) :
      Segment l n start (.seek i) m (.seek i j) (afterCompare l j) (afterLink l m (l.next i) j)
  | clear {m} :
      Segment l n start .unlinked m .clear .returned ((clear l).apply m)

inductive Plan (l : Layout) (n start : Nat) :
    Phase → Bytes → List Action → Phase → Bytes → Prop where
  | nil (pc m) : Plan l n start pc m [] pc m
  | cons {pc m op mid updated ops last out}
      (step : Segment l n start pc m op mid updated)
      (tail : Plan l n start mid updated ops last out) :
      Plan l n start pc m (op :: ops) last out

theorem Plan.append {a b c : Phase} {mid : Bytes} {ops more : List Action}
    (one : Plan l n start a m ops b mid) (two : Plan l n start b mid more c out) :
    Plan l n start a m (ops ++ more) c out := by
  induction one with
  | nil => exact two
  | cons step _ ih => exact .cons step (ih two)

noncomputable def pops (n : Nat) (rx : Bool) : Shape → List Nat → List Action
  | _, [] => [.empty rx]
  | s, a :: rest => .pop rx a s :: pops n rx (advance n s a) rest

noncomputable def update (n : Nat) (s : Shape) (xs : List Nat) := xs.foldl (advance n) s

def scan (goal : Nat) : List Nat → List Action
  | [] => []
  | i :: rest => .seek i (rest.headD goal) :: scan goal rest

noncomputable def schedule (l : Layout) (n : Nat) (s : Shape) (tx rx : List Nat) :=
  Action.enter :: (pops n false s tx ++ (pops n true (update n s tx) rx ++
    (.index (l.prior.headD l.index) :: (scan l.index l.prior ++ [.clear]))))

def charge : Action → Nat
  | .enter => 48
  | .pop .. => 2424
  | .empty _ => 4
  | .index _ => 48
  | .seek .. => 40
  | .clear => 24

theorem pops_cost (n : Nat) (rx : Bool) (s : Shape) (xs : List Nat) :
    ((pops n rx s xs).map charge).sum = 2424 * xs.length + 4 := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [pops, List.map_cons, List.sum_cons, ih, List.length_cons]
    change 2424 + _ = _
    omega

theorem scan_cost (goal : Nat) (xs : List Nat) :
    ((scan goal xs).map charge).sum = 40 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    rw [scan, List.map_cons, List.sum_cons, ih, List.length_cons]
    change 40 + _ = _
    omega

theorem budget (l : Layout) (n : Nat) (s : Shape) (tx rx : List Nat) :
    ((schedule l n s tx rx).map charge).sum ≤
      160 + 40 * l.prior.length + 2424 * (tx.length + rx.length) := by
  simp only [schedule, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
    List.sum_append, List.sum_nil, pops_cost, scan_cost, charge]
  omega

end Quic.StreamFree
