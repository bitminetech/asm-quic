import Proofs.QuicOnAckARM64Top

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

def rememberLog (p : Profile) (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+292,4,[(.read,v+8,8)]⟩,
   ⟨b.entry+296,4,[(.write,cell p b 0,8)]⟩]

theorem rememberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped os.profile a.b (rememberLog os.profile a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 0,8)) (.inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))) ?_
  exact .empty

theorem remember (e : Loaded l a) (h : Covered a q k m u (z.add 4) v n row s 292)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (rememberLog os.profile a.b v) s t ∧
      Covered a q k m u (z.remember row.time) v n row t 300 := by
  have g := e.geometry
  have act := h.walk.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.pc = a.b.entry+292 := act.pc
  have val : s.mem.read64 (reg s 9+8) = row.time := by
    erw [h.walk.ptr,read_word _ _ fit]
    exact (h.walk.sweep.bank.stateWord g hit).trans data.time
  have wr : writes os.profile a.b (cell os.profile a.b 0) 8 :=
    .inr (g.frameWord (off := 0) (by cases os <;> decide) (by decide))
  have r0 := at_inst292 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [h.walk.ptr];exact .inl hit))
  let u1 := inst292 u0
  change Path engine os.profile a.b [⟨a.b.entry+292,4,[(.read,reg u0 9+8,8)]⟩] u0 u1 at r0
  rw [h.walk.ptr] at r0
  have p1 : u1.pc = a.b.entry+296 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have sp : u1.sp = cell os.profile a.b 0 := by simpa [cell] using act.sp
  have al : u1.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [sp];simpa [cell] using g.fp_aligned
  have r1 := at_inst296 (s := u1) e act.frame act.live p1 al (act.frame.write e _ _ (by rw [sp];exact wr))
  let u2 := inst296 u1
  change Path engine os.profile a.b [⟨a.b.entry+296,4,[(.write,u1.sp,8)]⟩] u1 u2 at r1
  rw [sp] at r1
  have p2 : u2.pc = a.b.entry+300 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (s := u1) (t := u2) (w := row.time) wr (by
    change u1.mem.write64 u1.sp (s.mem.read64 (reg s 9+8)) = _
    rw [sp,val])
  have bank : Installed os.profile a.b u (bytes u2.mem) (localSlots a q k m (z.remember row.time)) := by
    rw [mem]
    exact saveTime (z := z) g h.walk.sweep.bank _
  exact ⟨u2,r0.append r1,⟨⟨⟨frame,p2,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,bank,h.walk.sweep.batch,h.walk.sweep.selected⟩,h.walk.ptr,h.walk.left⟩,h.number,h.info⟩

end Quic.OnAck.ARM64
