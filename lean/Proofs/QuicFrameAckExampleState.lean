import Proofs.QuicFrameAckSample

namespace Quic.FrameAck.Registered.Example
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.OnAck.Registered (Batch Ranges NodeTable RingView arenaBytes prior sent capacity
  ringCount largest decision SentStorage)
open Quic.RecordGone (readLE)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

variable {p : Profile} {j : Mode} {s : Bool} {m : Bytes}

def Same (p : Profile) (j : Mode) (s : Bool) (m : Bytes) :=
  ∀ v : Address, (layout p).state.Contains v → m v.toNat = mem j s v.toNat

theorem Same.word (h : Same p j s m) (i : Nat) (fit : i+8 ≤ 8192) :
    wordAt m ((layout p).arena + BitVec.ofNat 64 i) =
    wordAt (mem j s) ((layout p).arena + BitVec.ofNat 64 i) :=
  sameWord (geometry p).state (inside_offset (geometry p).state fit (by decide)) h

theorem Same.read (h : Same p j s m) (i n : Nat) (fit : i+n ≤ 8192) :
    readLE (arenaBytes (child p) m) i n = readLE (arenaBytes (child p) (mem j s)) i n := by
  apply Quic.StreamDropRx.readLE_agree
  intro k hk
  have lt : i+k < (layout p).extent := by change i+k < 8192;omega
  have eq := h _ (offset_in (geometry p).state
    (show Quic.HeapFree.Registered.inside (layout p).state (layout p).arena (layout p).extent
      from ⟨Nat.le_refl _,Nat.le_refl _⟩) lt)
  have pos : ((layout p).arena + BitVec.ofNat 64 (i+k)).toNat =
      (layout p).arena.toNat + (i+k) := offset_nat (geometry p).state (w := 1) lt (by decide)
  rw [pos] at eq
  exact eq

theorem Same.node (h : Same p j s m) : NodeTable (child p) m := by
  have fixed : arenaBytes (child p) (mem j s) = arenaBytes (child .linuxRV) (mem j s) := rfl
  refine ⟨?_,?_,⟨0,?_,?_⟩,?_⟩
  · rw [h.read 0 8 (by decide)]
    rw [fixed]
    simp only [child,OnAck.Registered.Example.layout]
    cases s <;> cases j <;> decide +kernel
  · rw [h.read 912 8 (by decide),h.read 920 8 (by decide)]
    rw [fixed]
    simp only [child,OnAck.Registered.Example.layout]
    unfold RecordGone.Inside
    cases s <;> cases j <;> decide +kernel
  · rw [h.read 920 8 (by decide)]
    rw [fixed]
    simp only [child,OnAck.Registered.Example.layout]
    cases s <;> cases j <;> decide +kernel
  · rw [h.read 912 8 (by decide)]
    rw [fixed]
    simp only [child,OnAck.Registered.Example.layout]
    cases s <;> cases j <;> decide +kernel
  · change readLE (arenaBytes (child p) m) 1484 4 = 1
    rw [h.read 1484 4 (by decide)]
    rw [fixed]
    simp only [child,OnAck.Registered.Example.layout]
    cases s <;> cases j <;> decide +kernel

theorem Same.fields (h : Same p j s m) :
    prior (child p) m .initial = 2 ∧ sent (child p) m = 0 ∧
    capacity (child p) m = 0 ∧ wordAt m ((child p).connection+2208) = 0 ∧
    ringCount (child p) m = 0 := by
  have atWord (i : Nat) (fit : i+8 ≤ 8192) :
      wordAt m (0x1000000 + BitVec.ofNat 64 i) =
      wordAt (mem j s) (0x1000000 + BitVec.ofNat 64 i) := h.word i fit
  refine ⟨(atWord 1840 (by decide)).trans ?_,(atWord 3672 (by decide)).trans ?_,
    (atWord 3680 (by decide)).trans ?_,(atWord 3688 (by decide)).trans ?_,
    (atWord 3696 (by decide)).trans ?_⟩
  all_goals cases j <;> cases s <;> decide +kernel

theorem Same.choice (h : Same p j s m)
    (rs : Ranges (child p) (batch j).q m 0 (batch j).ranges) :
    decision (child p) (batch j).q (batch j).k m = .keep := by
  have low : (largest (child p) m).toNat ≤ 2 := by
    simp only [batch] at rs
    split at rs
    · exact Nat.le_of_eq rs.first.2
    · exact Nat.le_trans (Nat.le_of_eq rs.first.2) (by decide)
  rw [decision,show (batch j).k = .initial from rfl,h.fields.1,if_pos (by decide)]
  exact if_pos low

theorem Same.storage (h : Same p j s m)
    (rs : Ranges (child p) (batch j).q m 0 (batch j).ranges) :
    Quic.OnAck.Registered.Table (child p) ((batch j).updated (child p) m) (batch j).hist ∧
    SentStorage (child p) (batch j).q (batch j).ranges (batch j).ring (batch j).rows
      ((batch j).marked (child p) m) ∧
    ∀ u, (batch j).retired (child p) m u →
      Quic.OnAck.Registered.PostStorage p (child p) (batch j).q (batch j).ring
        OnAck.Registered.Example.detector ((batch j).evidence (child p) m) u := by
  obtain ⟨_,zero,cap,head,count⟩ := h.fields
  have update : (batch j).updated (child p) m = m := by
    rw [Batch.updated,h.choice rs];rfl
  have mark : (batch j).marked (child p) m = m := by
    rw [Batch.marked,update];rfl
  rw [mark,update]
  refine ⟨⟨fun _ => rfl,fun ne => False.elim (ne zero)⟩,
    ⟨h.node,?_,?_,?_,?_⟩,?_⟩
  · exact ⟨congrArg BitVec.toNat zero,congrArg BitVec.toNat cap,congrArg BitVec.toNat head,
      congrArg BitVec.toNat count,Nat.le_refl _,by change 0 ≤ 131071;decide,
      fun bad => False.elim (bad rfl),rfl,fun bad => False.elim (bad rfl),
      by change 0 + 128*0 ≤ 8192;decide⟩
  · intro i row no;cases i <;> cases no
  · intro i row no;cases i <;> cases no
  · intro i u row _ no;cases i <;> cases no
  · intro u _ bad
    rw [Batch.evidence,h.choice rs] at bad
    apply False.elim;apply bad
    change Quic.OnAck.Registered.Decision.keep.flags &&& 1 = 0
    decide +kernel

theorem owner (p : Profile) (j : Mode) (s : Bool) :
    Owner p (layout p) (child p) (pkt j) (mem j s) (batch j) OnAck.Registered.Example.detector := by
  intro n q ack
  rw [decoded] at ack
  cases j <;> simp only [expected,Outcome.ack.injEq,reduceCtorEq] at ack
  · obtain ⟨rfl,rfl⟩ := ack
    exact ⟨rfl,rfl,rfl,rfl,fun _ h rs => Same.storage (p:=p) (j:=.simple) (s:=s) h rs⟩
  · obtain ⟨rfl,rfl⟩ := ack
    exact ⟨rfl,rfl,rfl,rfl,fun _ h rs => Same.storage (p:=p) (j:=.multiple) (s:=s) h rs⟩

end Quic.FrameAck.Registered.Example
