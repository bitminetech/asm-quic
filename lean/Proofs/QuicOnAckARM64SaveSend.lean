import Proofs.QuicOnAckARM64RecordTop

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def saveSendLog (p : Profile) (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+476,4,[(.read,v+8,8)]⟩,
   ⟨b.entry+480,4,[(.write,cell p b 0,8)]⟩]

theorem saveSendScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (saveSendLog os.profile a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 476)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem saveSend (e : Loaded l a) (h : Pending a q k m u (z.add 4) v n row s 476)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (saveSendLog os.profile a.b v) s t ∧
      Pending a q k m u (z.remember row.time) v n row t 484 := by
  have g := e.geometry
  have act := h.1.cursor.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+476 := act.pc
  have val : s.mem.read64 (reg s 0+8) = row.time := by
    erw [h.1.ptr,read_word _ _ fit]
    exact (h.1.cursor.sweep.bank.stateWord g hit).trans data.time
  have wr : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide))
  have r0 := at_inst476 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [h.1.ptr];exact .inl hit))
  let u1 := inst476 u0
  change Path engine os.profile a.b [⟨a.b.entry+476,4,[(.read,reg u0 0+8,8)]⟩] u0 u1 at r0
  rw [h.1.ptr] at r0
  have p1 : u1.pc = a.b.entry+480 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have sp : u1.sp = cell os.profile a.b 0 := by simpa [cell] using act.sp
  have al : u1.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp];simpa [cell] using g.fp_aligned
  have r1 := at_inst480 (s := u1) e act.frame act.live p1 al (act.frame.write e _ _ (by rw [sp];exact wr))
  let u2 := inst480 u1
  change Path engine os.profile a.b [⟨a.b.entry+480,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [sp] at r1
  have p2 : u2.pc = a.b.entry+484 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (s := u1) (t := u2) (w := row.time) wr (by
    change u1.mem.write64 u1.sp (s.mem.read64 (reg s 0+8)) = _
    rw [sp,val])
  have bank : Installed os.profile a.b u (bytes u2.mem) (localSlots a q k m (z.remember row.time)) := by
    rw [mem]
    exact saveTime (z := z) g h.1.cursor.sweep.bank _
  exact ⟨u2,r0.append r1,⟨⟨⟨⟨frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank,h.1.cursor.sweep.batch,h.1.cursor.sweep.selected⟩,h.1.cursor.index⟩,h.1.ptr,h.1.info⟩,h.2⟩

end Quic.OnAck.ARM64
