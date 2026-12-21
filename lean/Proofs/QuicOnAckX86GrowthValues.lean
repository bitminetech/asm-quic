import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckX86ClearBatch
import Proofs.QuicOnAckX86GetSlot

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def growthValuesLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+775,4,[(.read,v+8,8)]⟩,
   ⟨b.entry+779,3,[]⟩]

theorem growthValuesScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (growthValuesLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 775)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 779)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthValues (e : Loaded l a) (h : Indexed a q k m (unmark u v row) z n s 775)
    (ptr : s.regs.rax = v) (info : s.regs.rcx = row.info)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (growthValuesLog a.b v) s t ∧
      Indexed a q k m (unmark u v row) z n t 782 ∧
      t.regs.rdi = row.time ∧ t.regs.rsi = row.info &&& 65535 := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  have val := (h.sweep.bank.stateWord g hit).trans (data.unmarkTime g)
  let u0 := s
  have p0 : u0.rip = a.b.entry+775 := act.pc
  have r0 := at_inst775 (s := u0) e act.frame act.live p0
  let u1 := inst775 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rax+8,8)]⟩] u0 u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+779 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst779 (s := u1) e act.frame act.live p1
  let u2 := inst779 u1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+782 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨⟨⟨act.frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,h.sweep.bank⟩,h.index⟩,?_,?_⟩
  · change s.mem.readSize .q (s.regs.rax+8) = _
    erw [ptr,read_word _ _ fit]
    exact val
  change Value.trunc .w s.regs.rcx = _
  rw [info]
  rfl

end Quic.OnAck.X86_64
