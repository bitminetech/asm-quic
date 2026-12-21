import Proofs.QuicOnAckX86FilterSent
import Proofs.QuicOnAckX86ReceiptFlags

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

open Quic.StreamFree.Registered (wordPreserved written)
open Quic.HeapAlloc.Registered (offset_nat)

theorem indexAway {d : Nat} (g : Geometry os.profile a.b) (fit : d+8 ≤ frame os.profile)
    (sep : 16 ≤ d) (mem : Bytes) (w : Address) :
    wordAt (written mem (cell os.profile a.b d) w) (cell os.profile a.b 8) =
      wordAt mem (cell os.profile a.b 8) := by
  have atIndex : (cell os.profile a.b 8).toNat = (a.b.fp os.profile).toNat + 8 :=
    offset_nat g.frameValid (d := 8) (w := 8) (by change _ ≤ frame os.profile;cases os <;> decide) (by decide)
  have atWrite : (cell os.profile a.b d).toNat = (a.b.fp os.profile).toNat + d :=
    offset_nat g.frameValid fit (by decide)
  exact wordPreserved _ _ _ _ (.inr (by omega))

def anyAckLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+449,6,[(.read,cell p b 16,8),(.write,cell p b 16,8)]⟩]

theorem anyAckScope (e : Loaded l a) : Scoped os.profile a.b (anyAckLog os.profile a.b) :=
  Scoped.cons (e.geometry.observed (d := 449) (by rw [size os];decide) (by decide) (flagScope e)) .empty

theorem anyAck (e : Loaded l a) (h : Pending a q k m u z v n row s 449) :
    ∃ t, Path engine os.profile a.b (anyAckLog os.profile a.b) s t ∧
      Pending a q k m u (z.add 1) v n row t 455 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : s.rip = a.b.entry+449 := act.pc
  have run := at_inst449 e act.frame act.live p0
  let t := inst449 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at run
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+16,8),(.write,s.regs.rsp+16,8)]⟩] s t at run
  rw [p0,act.sp] at run
  have wr : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (e.geometry.frameWord (off := 16) (by cases os <;> decide) (by decide))
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := z.flags ||| 1) wr (by
    change s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 1) = _
    rw [flagRead e h.1.cursor.sweep,act.sp];rfl)
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m (z.add 1)) := by
    rw [mem];exact saveFlags e.geometry h.1.cursor.sweep.bank _
  have pc : t.rip = a.b.entry+455 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have ix : wordAt (bytes t.mem) (cell os.profile a.b 8) = n := by
    rw [mem,indexAway e.geometry (by cases os <;> decide) (by decide)]
    exact h.1.cursor.index
  exact ⟨t,run,⟨⟨⟨⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩,ix⟩,h.1.ptr,h.1.info⟩,h.2⟩

def elicitingAckLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+468,6,[(.read,cell p b 16,8),(.write,cell p b 16,8)]⟩]

theorem elicitingAckScope (e : Loaded l a) : Scoped os.profile a.b (elicitingAckLog os.profile a.b) :=
  Scoped.cons (e.geometry.observed (d := 468) (by rw [size os];decide) (by decide) (flagScope e)) .empty

theorem elicitingAck (e : Loaded l a) (h : Pending a q k m u z v n row s 468) :
    ∃ t, Path engine os.profile a.b (elicitingAckLog os.profile a.b) s t ∧
      Pending a q k m u (z.add 2) v n row t 474 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : s.rip = a.b.entry+468 := act.pc
  have run := at_inst468 e act.frame act.live p0
  let t := inst468 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at run
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+16,8),(.write,s.regs.rsp+16,8)]⟩] s t at run
  rw [p0,act.sp] at run
  have wr : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (e.geometry.frameWord (off := 16) (by cases os <;> decide) (by decide))
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := z.flags ||| 2) wr (by
    change s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 2) = _
    rw [flagRead e h.1.cursor.sweep,act.sp];rfl)
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m (z.add 2)) := by
    rw [mem];exact saveFlags e.geometry h.1.cursor.sweep.bank _
  have pc : t.rip = a.b.entry+474 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have ix : wordAt (bytes t.mem) (cell os.profile a.b 8) = n := by
    rw [mem,indexAway e.geometry (by cases os <;> decide) (by decide)]
    exact h.1.cursor.index
  exact ⟨t,run,⟨⟨⟨⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩,ix⟩,h.1.ptr,h.1.info⟩,h.2⟩

def topAckLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+481,6,[(.read,cell p b 16,8),(.write,cell p b 16,8)]⟩]

theorem topAckScope (e : Loaded l a) : Scoped os.profile a.b (topAckLog os.profile a.b) :=
  Scoped.cons (e.geometry.observed (d := 481) (by rw [size os];decide) (by decide) (flagScope e)) .empty

theorem topAck (e : Loaded l a) (h : Pending a q k m u z v n row s 481) :
    ∃ t, Path engine os.profile a.b (topAckLog os.profile a.b) s t ∧
      Pending a q k m u (z.add 4) v n row t 487 := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 : s.rip = a.b.entry+481 := act.pc
  have run := at_inst481 e act.frame act.live p0
  let t := inst481 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at run
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+16,8),(.write,s.regs.rsp+16,8)]⟩] s t at run
  rw [p0,act.sp] at run
  have wr : writes os.profile a.b (cell os.profile a.b 16) 8 :=
    .inr (e.geometry.frameWord (off := 16) (by cases os <;> decide) (by decide))
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := z.flags ||| 4) wr (by
    change s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 4) = _
    rw [flagRead e h.1.cursor.sweep,act.sp];rfl)
  have bank : Installed os.profile a.b u (bytes t.mem) (localSlots a q k m (z.add 4)) := by
    rw [mem];exact saveFlags e.geometry h.1.cursor.sweep.bank _
  have pc : t.rip = a.b.entry+487 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have ix : wordAt (bytes t.mem) (cell os.profile a.b 8) = n := by
    rw [mem,indexAway e.geometry (by cases os <;> decide) (by decide)]
    exact h.1.cursor.index
  exact ⟨t,run,⟨⟨⟨⟨frame,pc,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank⟩,ix⟩,h.1.ptr,h.1.info⟩,h.2⟩

end Quic.OnAck.X86_64
