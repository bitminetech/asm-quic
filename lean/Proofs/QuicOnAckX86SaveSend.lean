import Proofs.QuicOnAckX86RecordTop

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

def saveSendLog (p : Profile) (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+487,4,[(.read,v+8,8)]⟩,
   ⟨b.entry+491,5,[(.write,cell p b 32,8)]⟩]

theorem saveSendScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (saveSendLog os.profile a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 487)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 491)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 32,8)) (.inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem saveSend (e : Loaded l a) (h : Pending a q k m u (z.add 4) v n row s 487)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (saveSendLog os.profile a.b v) s t ∧
      Pending a q k m u (z.remember row.time) v n row t 496 := by
  have g := e.geometry
  have act := h.1.cursor.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+487 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+8) = row.time := by
    erw [h.1.ptr,read_word _ _ fit]
    exact (h.1.cursor.sweep.bank.stateWord g hit).trans data.time
  have wr : writes os.profile a.b (cell os.profile a.b 32) 8 :=
    .inr (g.frameWord (off := 32) (by cases os <;> decide) (by decide))
  have r0 := at_inst487 (s := u0) e act.frame act.live p0
  let u1 := inst487 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rax+8,8)]⟩] u0 u1 at r0
  rw [p0,h.1.ptr] at r0
  have p1 : u1.rip = a.b.entry+491 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have sp : u1.regs.rsp = a.b.fp os.profile := act.sp
  have r1 := at_inst491 (s := u1) e act.frame act.live p1
  let u2 := inst491 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,u1.regs.rsp+32,8)]⟩] u1 u2 at r1
  rw [p1,sp] at r1
  have p2 : u2.rip = a.b.entry+496 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (s := u1) (t := u2) (w := row.time) wr (by
    change u1.mem.writeSize .q (u1.regs.rsp+32) (s.mem.readSize .q (s.regs.rax+8)) = _
    rw [sp,val];rfl)
  have bank : Installed os.profile a.b u (bytes u2.mem) (localSlots a q k m (z.remember row.time)) := by
    rw [mem]
    exact saveTime (z := z) g h.1.cursor.sweep.bank _
  have ix : wordAt (bytes u2.mem) (cell os.profile a.b 8) = n := by
    rw [mem,indexAway g (by cases os <;> decide) (by decide)]
    exact h.1.cursor.index
  exact ⟨u2,r0.append r1,⟨⟨⟨⟨frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩,ix⟩,h.1.ptr,h.1.info⟩,h.2⟩

end Quic.OnAck.X86_64
