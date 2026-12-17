import Proofs.QuicConnFreeTotal
import Expected.QuicConnFreeContract

namespace Quic.ConnFree

open Quic.HeapAlloc
open Quic.HeapFree (allocatedBlock)

variable {m u v : Bytes} {n p i : Nat} {h : Heap m n} {k : Heap u n} {g : Heap v n}
  {xs ys : List Nat}


open Quic.HeapFree
open Quic.StreamFree (Shape shape update front)
open Quic.ConnFree.Registered (Site)

inductive Phase where
  | enter | tls | inspect | history | ring | token | spaces
  | tx (i : Nat) | rx (i : Nat) | clear (i : Nat)
  | head | loop (index : Nat) | returned

inductive Action where
  | enter
  | inspect
  | call (site : Site) (i off : Nat) (before : Shape)
  | spaces
  | clear (i : Nat)
  | head
  | stream (s : Member) (tail : List Member) (before : Shape)
  | exit

def sentBranch (f : Fields) : Phase :=
  if f.ring = 0 then .token else if f.history = 0 then .ring else .history

def afterSpace (i : Nat) : Phase := if i + 1 < 3 then .tx (i + 1) else .head

def first (ss : List Member) : Nat := front (ss.map Member.index)

def resetSpace (l : Layout) (i : Nat) (m : Bytes) :=
  (zero (l.crx i)).apply ((zero (l.ctx i)).apply m)

structure RingRead (l : Layout) (n : Nat) (f : Fields) (m : Bytes) : Prop where
  ring : readLE m l.sent 8 = f.ring
  present : f.ring ≠ 0 →
    readLE m l.cap 8 = f.capacity ∧ readLE m f.descriptor 8 = f.history ∧
    f.descriptor + 24 ≤ n ∧ f.descriptor % 8 = 0

inductive Argument (l : Layout) (f : Fields) (m : Bytes) :
    Phase → Site → Nat → Nat → Phase → Prop where
  | tls (read : readLE m l.tls 8 = f.tls) : Argument l f m .tls .tls 0 f.tls .inspect
  | history : Argument l f m .history .history 0 f.history .ring
  | ring : Argument l f m .ring .ring 0 f.ring .token
  | token (read : readLE m l.token 8 = f.token) : Argument l f m .token .token 0 f.token .spaces
  | tx {i} (valid : i < 3) (read : readLE m (l.ctx i) 8 = (f.spaces i).tx) :
      Argument l f m (.tx i) .tx i (f.spaces i).tx (.rx i)
  | rx {i} (valid : i < 3) (read : readLE m (l.crx i) 8 = (f.spaces i).rx) :
      Argument l f m (.rx i) .rx i (f.spaces i).rx (.clear i)

inductive Segment (l : Layout) (n : Nat) (f : Fields) :
    Phase → Bytes → Action → Phase → Bytes → Prop where
  | enter {m} : Segment l n f .enter m .enter .tls m
  | inspect {m} (r : RingRead l n f m) : Segment l n f .inspect m .inspect (sentBranch f) m
  | call {m ph site i off next} (h : Heap m n)
      (arg : Argument l f m ph site i off next)
      (valid : off = 0 ∨ ∃ b, allocatedBlock h off = some b) :
      Segment l n f ph m (.call site i off (shape h)) next (after h off)
  | spaces {m} : Segment l n f .spaces m .spaces (.tx 0) m
  | clear {m i} (valid : i < 3) :
      Segment l n f (.clear i) m (.clear i) (afterSpace i) (resetSpace l i m)
  | head {m j} (read : readLE m l.base.root 8 = j) :
      Segment l n f .head m .head (.loop j) m
  | stream {m u s ss} {h : Heap m n} {k : Heap u n}
      (input : StreamFree.Input (focus l s ss) h s.tx s.rx)
      (step : Removed l s ss h k) :
      Segment l n f (.loop s.index) m (.stream s ss (shape h)) (.loop (first ss)) u
  | exit {m} : Segment l n f (.loop noBlock) m .exit .returned (finish l m)

inductive Plan (l : Layout) (n : Nat) (f : Fields) :
    Phase → Bytes → List Action → Phase → Bytes → Prop where
  | nil (ph m) : Plan l n f ph m [] ph m
  | cons {ph m op mid u ops last v}
      (step : Segment l n f ph m op mid u)
      (tail : Plan l n f mid u ops last v) :
      Plan l n f ph m (op :: ops) last v

variable {l : Layout} {f : Fields} {ph mid last : Phase} {as bs : List Action}

theorem Plan.append (a : Plan l n f ph m as mid u) (b : Plan l n f mid u bs last v) :
    Plan l n f ph m (as ++ bs) last v := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem Execute.split {left right : List Effect} (r : Execute n h (left ++ right) k) :
    ∃ mid, ∃ g : Heap mid n, Execute n h left g ∧ Execute n g right k := by
  induction left generalizing m with
  | nil => exact ⟨m, h, .nil, r⟩
  | cons x rest ih =>
    rw [List.cons_append] at r
    cases r with
    | skip tail =>
      obtain ⟨u, g, first, last⟩ := ih tail
      exact ⟨u, g, .skip first, last⟩
    | release pick tail =>
      obtain ⟨u, g, first, last⟩ := ih tail
      exact ⟨u, g, .release pick first, last⟩
    | clear fit tail =>
      obtain ⟨u, g, first, last⟩ := ih tail
      exact ⟨u, g, .clear fit first, last⟩

theorem Execute.call {site : Site} (r : Execute n h [.release p] k)
    (a : Argument l f m ph site i p mid) :
    Segment l n f ph m (.call site i p (shape h)) mid u := by
  cases r with
  | skip tail =>
    cases tail
    have step := Segment.call (n := n) h a (Or.inl rfl)
    rw [zero_after] at step
    exact step
  | release pick tail =>
    cases tail
    exact .call _ a (Or.inr ⟨_, pick⟩)

theorem Execute.reset (r : Execute n h [.clear (l.ctx i), .clear (l.crx i)] k) (valid : i < 3) :
    Segment l n f (.clear i) m (.clear i) (afterSpace i) u := by
  cases r with
  | clear _ tail =>
    cases tail with
    | clear _ last =>
      cases last
      exact .clear valid

end Quic.ConnFree
