import Proofs.QuicOnAckX86Stamp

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

def foundBitLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+272,6,[(.read,cell p b 16,8),(.write,cell p b 16,8)]⟩]

theorem foundBitScope (e : Loaded l a) : Scoped os.profile a.b (foundBitLog os.profile a.b) :=
  Scoped.cons (e.geometry.observed (d := 272) (by rw [size os];decide) (by decide) (flagScope e)) .empty

theorem foundBit (e : Loaded l a) (h : Covered a q k m u z v n row s 272) :
    ∃ t, Path engine os.profile a.b (foundBitLog os.profile a.b) s t ∧
      Covered a q k m u (z.add 1) v n row t 278 := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 : s.rip = a.b.entry+272 := act.pc
  have run := at_inst272 e act.frame act.live p0
  let t := inst272 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at run
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+16,8),(.write,s.regs.rsp+16,8)]⟩] s t at run
  rw [p0,act.sp] at run
  have wr : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (e.geometry.frameWord (off := 16) (by cases os <;> decide) (by decide))
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := z.flags ||| 1) wr (by
    change s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 1) = _
    rw [flagRead e h.walk.sweep,act.sp];rfl)
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m (z.add 1)) := by
    rw [mem];exact saveFlags e.geometry h.walk.sweep.bank _
  have pc : t.rip = a.b.entry+278 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,run,⟨⟨⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩,h.walk.ptr,h.walk.left⟩,h.number⟩

def stampBitLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+285,6,[(.read,cell p b 16,8),(.write,cell p b 16,8)]⟩]

theorem stampBitScope (e : Loaded l a) : Scoped os.profile a.b (stampBitLog os.profile a.b) :=
  Scoped.cons (e.geometry.observed (d := 285) (by rw [size os];decide) (by decide) (flagScope e)) .empty

theorem stampBit (e : Loaded l a) (h : Covered a q k m u z v n row s 285) :
    ∃ t, Path engine os.profile a.b (stampBitLog os.profile a.b) s t ∧
      Covered a q k m u (z.add 4) v n row t 291 := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 : s.rip = a.b.entry+285 := act.pc
  have run := at_inst285 e act.frame act.live p0
  let t := inst285 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at run
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+16,8),(.write,s.regs.rsp+16,8)]⟩] s t at run
  rw [p0,act.sp] at run
  have wr : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (e.geometry.frameWord (off := 16) (by cases os <;> decide) (by decide))
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := z.flags ||| 4) wr (by
    change s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 4) = _
    rw [flagRead e h.walk.sweep,act.sp];rfl)
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m (z.add 4)) := by
    rw [mem];exact saveFlags e.geometry h.walk.sweep.bank _
  have pc : t.rip = a.b.entry+291 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨t,run,⟨⟨⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩,h.walk.ptr,h.walk.left⟩,h.number⟩

end Quic.OnAck.X86_64
