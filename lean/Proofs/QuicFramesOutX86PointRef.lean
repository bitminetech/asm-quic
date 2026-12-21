import Proofs.QuicFramesOutX86StoreRef
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Cpu}

theorem packetWord {slots : List (Nat × Address)}
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (g : Geometry os.profile a.b)
    (hit : (0,a.b.packet) ∈ slots)
    (sp : s.regs.rsp = a.b.fp os.profile) :
    s.mem.readSize .q (s.regs.rsp+0) = a.b.packet := by
  have loc : s.regs.rsp+0 = cell os.profile a.b 0 := by rw [sp];rfl
  rw [loc,read_word _ _ (bank.cellValid g hit)]
  exact bank.value _ _ hit

def pointRefLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1002,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+1006,5,[]⟩]

theorem pointRefScope (e : Loaded l a) : Scoped os.profile a.b (pointRefLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1002)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1006)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pointRef (e : Loaded l a) (h : Active a s 1002 n)
    {c : Address} (bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)) :
    ∃ t, Path engine os.profile a.b (pointRefLog os.profile a.b) s t ∧ BeforeRecord a m n c t := by
  have pkt := packetWord bank e.geometry (by simp [refSlots,dataSlots]) h.sp
  have p0 : s.rip = a.b.entry+1002 := h.pc
  let u1 := inst1002 s
  have r0 := at_inst1002 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rsp,8)]⟩] s u1 at r0
  rw [p0,show s.regs.rsp = cell os.profile a.b 0 by simp [cell,h.sp]] at r0
  have p1 : u1.rip = a.b.entry+1006 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1006 u1
  have r1 := at_inst1006 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1011 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append (r1),⟨h.frame,p2,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,pkt,?_⟩
  change s.regs.rsp+112 = _
  rw [h.sp];cases os <;> rfl

def cryptoPointLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1016,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+1020,4,[]⟩]

theorem cryptoPointScope (e : Loaded l a) : Scoped os.profile a.b (cryptoPointLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1016)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1020)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cryptoPoint (e : Loaded l a) (h : Active a s 1016 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (cryptoPointLog os.profile a.b) s t ∧ BeforeMark a m n .crypto t := by
  have pkt := packetWord bank e.geometry (by simp [dataSlots]) h.sp
  have p0 : s.rip = a.b.entry+1016 := h.pc
  let u1 := inst1016 s
  have r0 := at_inst1016 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rsp,8)]⟩] s u1 at r0
  rw [p0,show s.regs.rsp = cell os.profile a.b 0 by simp [cell,h.sp]] at r0
  have p1 : u1.rip = a.b.entry+1020 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1020 u1
  have r1 := at_inst1020 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1024 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append (r1),⟨h.frame,p2,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,?_⟩
  change s.mem.readSize .q (s.regs.rsp+0) + 40 = _
  rw [pkt]

def pingPointLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1217,4,[(.read,cell p b 0,8)]⟩,
   ⟨b.entry+1221,4,[]⟩]

theorem pingPointScope (e : Loaded l a) : Scoped os.profile a.b (pingPointLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1217)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) (g.frameWord (off := 0) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1221)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingPoint (e : Loaded l a) (h : Active a s 1217 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a)) :
    ∃ t, Path engine os.profile a.b (pingPointLog os.profile a.b) s t ∧ BeforeMark a m n .ping t := by
  have pkt := packetWord bank e.geometry (by simp [dataSlots]) h.sp
  have p0 : s.rip = a.b.entry+1217 := h.pc
  let u1 := inst1217 s
  have r0 := at_inst1217 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rsp,8)]⟩] s u1 at r0
  rw [p0,show s.regs.rsp = cell os.profile a.b 0 by simp [cell,h.sp]] at r0
  have p1 : u1.rip = a.b.entry+1221 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1221 u1
  have r1 := at_inst1221 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+1225 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append (r1),⟨h.frame,p2,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,bank,?_⟩
  change s.mem.readSize .q (s.regs.rsp+0) + 40 = _
  rw [pkt]

end Quic.FramesOut.X86_64
