import Proofs.QuicOnAckExample

namespace Quic.OnAck.Registered.Example
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

inductive Mode where
  | empty | duplicate | handshake | fresh
  deriving DecidableEq

def batch (mode : Mode) : Batch where
  q := ⟨if mode = .handshake then 1 else 0,if mode = .empty then 0 else 1,0⟩
  k := if mode = .handshake then .handshake else .initial
  ranges := if mode = .empty then [] else [⟨0,0⟩]
  hist := [⟨0,0,if mode = .handshake then 1 else if mode = .fresh then 8 else 12⟩]
  ring := ⟨4096,0,1,4352,1⟩
  rows := []

def detector : DetectLoss.Expected.Input := ⟨0,10,0,0,some 0,none,[],[⟨0,0,0,true⟩]⟩

def data (mode : Mode) (secret : Bool) (i : Nat) : UInt8 :=
  if i = 1 then 32 else
  if i = 208 then 10 else
  if i = 912 ∨ i = 0x3000 then 200 else
  if i = 913 ∨ i = 0x3001 then 5 else
  if i = 920 ∨ i = 1484 then 1 else
  if i = 1504 then (if secret then 47 else 24) else
  if i = 3673 then 16 else
  if i = 3680 ∨ i = 4232 ∨ i = 4240 then 1 else
  if i = 4225 then 17 else
  if i = 4368 then (if mode = .handshake then 1 else if mode = .fresh then 8 else 12) else
  if i = 0x3008 then (if mode = .handshake then 1 else 0) else
  if i = 0x3010 then (if mode = .empty then 0 else 1) else
  if 2336 ≤ i ∧ i < 2344 then 255 else
  if 3768 ≤ i ∧ i < 3776 then 255 else 0

def mem (mode : Mode) (secret : Bool) : Bytes := fun j => data mode secret (j - 0x1000000)
def active (mode : Mode) (secret : Bool) :=
  (batch mode).marked (layout .linuxRV) (mem mode secret)

theorem arguments (p : Profile) (j : Mode) (s : Bool) :
    Arguments (layout p) (mem j s) (batch j).q := by
  constructor <;> simp only [layout] <;> cases j <;> cases s <;> decide +kernel

theorem pairs (p : Profile) (j : Mode) (s : Bool) :
    Ranges (layout p) (batch j).q (mem j s) 0 (batch j).ranges := by
  cases j
  · exact .nil rfl
  all_goals
    apply Ranges.cons
    · constructor <;> simp only [pair,layout] <;> cases s <;> decide +kernel
    · exact .nil rfl

theorem table (p : Profile) (j : Mode) (s : Bool) :
    Table (layout p) ((batch j).updated (layout p) (mem j s)) (batch j).hist := by
  let b := layout .linuxRV
  let m := (batch j).updated b (mem j s)
  have base : sent b m = 4096 := by unfold m b;cases j <;> cases s <;> decide +kernel
  have last : trailer b m = b.arena + 4224 := by unfold m b;cases j <;> cases s <;> decide +kernel
  have start : historyBase b m = b.arena + 4352 := by unfold m b;cases j <;> cases s <;> decide +kernel
  have span (i : Nat) (hi : i = 4224 ∨ i = 4352) :
      Block24 (layout p) (b.arena + BitVec.ofNat 64 i) := by
    rcases hi with rfl|rfl <;> constructor <;> simp only [b,Buffers.state,layout,Quic.HeapFree.Registered.inside] <;>
      first | exact ⟨by decide,by decide⟩ | decide
  refine ⟨fun h => False.elim ((by decide : (4096 : Address) ≠ 0) (base.symm.trans h)),fun _ => ⟨?_,?_,?_⟩⟩
  · change Block24 (layout p) (trailer b m)
    rw [last];exact span 4224 (.inl rfl)
  · change (historyCount b m).toNat = (batch j).hist.length
    unfold m b
    cases j <;> cases s <;> decide +kernel
  · change Rows (layout p) m (historyBase b m) _
    rw [start]
    refine Rows.cons ⟨span 4352 (.inr rfl),?_,?_,?_⟩ (by simp) (.nil _)
    all_goals unfold m b;cases j <;> cases s <;> decide +kernel

theorem node (p : Profile) (j : Mode) (s : Bool) :
    NodeTable (layout p) (active j s) := by
  refine ⟨?_,?_,⟨0,?_,?_⟩,?_⟩
  all_goals rw [show arenaBytes (layout p) (active j s) = arenaBytes (layout .linuxRV) (active j s) from rfl]
  all_goals try simp only [layout]
  all_goals try unfold RecordGone.Inside
  all_goals cases j <;> cases s <;> decide +kernel

theorem slots (p : Profile) (j : Mode) (s : Bool) :
    SentStorage (layout p) (batch j).q (batch j).ranges (batch j).ring (batch j).rows (active j s) := by
  refine ⟨node p j s,?_,?_,?_,?_⟩
  · constructor
    all_goals try exact fun h => False.elim (h rfl)
    all_goals try simp only [sent,capacity,ringCount,Buffers.connection,layout]
    all_goals cases j <;> cases s <;> decide +kernel
  · intro i row h;change ([] : List Receipt)[i]? = some row at h;simp at h
  · intro i row h;change ([] : List Receipt)[i]? = some row at h;simp at h
  · intro i u row _ h;change ([] : List Receipt)[i]? = some row at h;simp at h

end Quic.OnAck.Registered.Example
