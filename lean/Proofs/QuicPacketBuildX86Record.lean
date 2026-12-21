import Proofs.QuicPacketBuildRecord
import Proofs.QuicPacketBuildX86RecordSites

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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



variable {t : Cpu} {d : Address}

def recordLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+94,3,[(.write,b.packet,8)]⟩,
   ⟨b.entry+97,3,[]⟩,
   ⟨b.entry+100,4,[(.write,b.packet+32,8)]⟩,
   ⟨b.entry+104,5,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+109,4,[(.read,b.sprec+8,8)]⟩,
   ⟨b.entry+113,4,[(.write,b.packet+24,8)]⟩,
   ⟨b.entry+117,3,[]⟩]

theorem recordScope (e : Loaded l a) : Scoped os.profile a.b (recordLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 94)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet,8)) (show writes os.profile a.b (a.b.packet) 8 from .inr (.inl (g.packetBase))))) ?_
  refine Scoped.cons (g.observed (d := 97)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 100)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+32,8)) (show writes os.profile a.b (a.b.packet+32) 8 from .inr (.inl (g.packetID))))) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8)) (g.slotRead (i := 24) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 109)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+8,8)) (show reads os.profile a.b (a.b.sprec+8) 8 from .inl (g.spaceRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 113)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+24,8)) (show writes os.profile a.b (a.b.packet+24) 8 from .inr (.inl (g.packetWord (i := 24) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 117)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Recorded (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 120 a.b.cursor
  bank : Installed os.profile a.b (numbered a.b (bytes a.initial.mem))
    (bytes t.mem) (kept a)
  dst : t.regs.rdi = a.b.cursor

theorem record (e : Loaded l a) (c : Cleared a s) :
    ∃ t, Path engine os.profile a.b (recordLog os.profile a.b) s t ∧ Recorded a t := by
  have h := c.active
  have g := e.geometry
  have w0 : writes os.profile a.b a.b.packet 8 := .inr (.inl g.packetBase)
  have w32 : writes os.profile a.b (a.b.packet+32) 8 := .inr (.inl g.packetID)
  have hit24 : inside a.b.record (a.b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have w24 : writes os.profile a.b (a.b.packet+24) 8 := .inr (.inl hit24)
  have hit : inside a.b.state (a.b.sprec+8) 8 := g.spaceRead (i := 8) (by decide)
  have fit := subvalid g.state hit
  have loc32 : s.regs.r14+32 = a.b.packet+32 := by rw [h.packet]
  have loc24 : s.regs.r14+24 = a.b.packet+24 := by rw [h.packet]
  have p0 : s.rip = a.b.entry+94 := h.pc
  let u1 := inst94 s
  have r0 := at_inst94 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,3,[(.write,s.regs.r14,8)]⟩] s u1 at r0
  rw [p0,h.packet] at r0
  obtain ⟨f1,m1⟩ := store_at e h.frame (t := u1) (w := BitVec.ofNat 64 a.b.start)
    w0 (by rw [← h.packet,← h.cursor];rfl)
  have b1 := c.bank.packetStore g g.packetBase m1
  have p1 : u1.rip = a.b.entry+97 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst97 u1
  have r1 := at_inst97 (s := u1) e f1 h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have cur : u2.regs.r12 = a.b.cursor := by
    change s.regs.r12+s.regs.r13 = _
    rw [h.cursor,h.output,BitVec.add_comm];rfl
  have p2 : u2.rip = a.b.entry+100 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst100 u2
  have r2 := at_inst100 (s := u2) e f1 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.write,s.regs.r14+32,8)]⟩] u2 u3 at r2
  rw [p2,loc32] at r2
  obtain ⟨f3,m3⟩ := store_at e (s := u2) f1 (t := u3) (w := BitVec.ofNat 64 a.b.space)
    w32 (by rw [← loc32,← h.space];rfl)
  have b3 : Installed os.profile a.b (identified a.b (bytes a.initial.mem)) (bytes u3.mem) (kept a) :=
    b1.packetStore g g.packetID m3
  have slot : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [h.sp];rfl
  have ptr : u3.mem.readSize .q (s.regs.rsp+24) = a.b.sprec := by
    rw [slot,read_word _ _ (b3.cellValid g List.mem_cons_self)]
    exact b3.value _ _ List.mem_cons_self
  have p3 : u3.rip = a.b.entry+104 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst104 u3
  have r3 := at_inst104 (s := u3) e f3 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,5,[(.read,s.regs.rsp+24,8)]⟩] u3 u4 at r3
  rw [p3,slot] at r3
  have p4 : u4.rip = a.b.entry+109 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst109 u4
  have pn : u4.regs.rcx+8 = a.b.sprec+8 := by
    change u3.mem.readSize .q (s.regs.rsp+24)+8 = _
    rw [ptr]
  have value : u4.mem.readSize .q (u4.regs.rcx+8) = a.b.number.toBitVec := by
    rw [pn,read_word _ _ fit]
    exact b3.number g e.fields (read_word _ _ fit)
  have r4 := at_inst109 (s := u4) e f3 h.live p4
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
  change Path engine os.profile a.b [⟨u4.rip,4,[(.read,u4.regs.rcx+8,8)]⟩] u4 u5 at r4
  rw [p4,pn] at r4
  have p5 : u5.rip = a.b.entry+113 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst113 u5
  have r5 := at_inst113 (s := u5) e f3 h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,4,[(.write,s.regs.r14+24,8)]⟩] u5 u6 at r5
  rw [p5,loc24] at r5
  obtain ⟨fr,mem⟩ := store_at e (s := u5) f3 (t := u6) (w := a.b.number.toBitVec)
    w24 (by rw [← loc24,← value];rfl)
  have bank := b3.packetStore g hit24 mem
  have p6 : u6.rip = a.b.entry+117 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst117 u6
  have r6 := at_inst117 (s := u6) e fr h.live p6
  change Path engine os.profile a.b [⟨u6.rip,3,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+120 := by
    change u6.rip+3 = _
    rw [p6,BitVec.add_assoc];rfl
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨⟨fr,p7,h.sp,h.arena,h.packet,h.space,h.connection,cur,h.output,h.live,h.direction,h.ambient⟩,
      bank,cur⟩⟩

end Quic.PacketBuild.X86_64
