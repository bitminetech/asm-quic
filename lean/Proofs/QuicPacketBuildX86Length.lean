import Proofs.QuicPacketBuildX86LengthSites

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

open Quic.StreamFrame.Registered (ByteWrite)

def lengthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+363,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+368,3,[]⟩,
   ⟨b.entry+371,3,[]⟩,
   ⟨b.entry+374,4,[(.write,b.packet+56,8)]⟩,
   ⟨b.entry+378,4,[]⟩,
   ⟨b.entry+382,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+387,2,[]⟩]

theorem lengthScope (e : Loaded l a) : Scoped os.profile a.b (lengthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 363)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (g.slotRead (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 371)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 374)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+56,8)) (show writes os.profile a.b (a.b.packet+56) 8 from .inr (.inl (g.packetWord (i := 56) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 378)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 382)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 387)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem lengthPath (e : Loaded l a) {xs : List UInt8} (c : LengthReady a s xs)
    (fit : a.b.start+(xs.length+2)+4 ≤ 1184) :
    ∃ t, Path engine os.profile a.b (lengthLog os.profile a.b) s t ∧
      NumberReady a t xs 2 := by
  have h := c.active
  have g := e.geometry
  have hit := g.packetWord (i := 56) (by decide)
  have wr : writes os.profile a.b (a.b.packet+56) 8 := .inr (.inl hit)
  have loc : s.regs.r14+56 = a.b.packet+56 := by rw [h.packet]
  obtain ⟨v,hv,bank⟩ := c.placed.written
  have ptr : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have dst : s.mem.readSize .q (s.regs.rsp+8) = a.b.atByte xs.length := by
    rw [ptr,read_word _ _ (bank.cellValid g List.mem_cons_self)]
    exact bank.value _ _ List.mem_cons_self
  have off : s.mem.readSize .q (s.regs.rsp+8)-s.regs.r13 = BitVec.ofNat 64 (a.b.start+xs.length) := by
    rw [dst,h.output,lengthOffset]
  have dest : s.mem.readSize .q (s.regs.rsp+8)+2 = a.b.atByte (xs.length+2) := by
    rw [dst,skipLength]
  have p0 : s.rip = a.b.entry+363 := h.pc
  let u1 := inst363 s
  have r0 := at_inst363 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+8,8)]⟩] s u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+368 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst368 u1
  have r1 := at_inst368 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+371 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst371 u2
  have r2 := at_inst371 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+374 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst374 u3
  have r3 := at_inst374 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.write,s.regs.r14+56,8)]⟩] u3 u4 at r3
  rw [p3,loc] at r3
  obtain ⟨f,store⟩ := store_at e (s := s) h.frame (t := u4) (w := BitVec.ofNat 64 (a.b.start+xs.length))
    wr (by rw [← loc,← off];rfl)
  have placed := c.placed.drop.reserve g fit store
  have p4 : u4.rip = a.b.entry+378 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst378 u4
  have r4 := at_inst378 (s := u4) e f h.live p4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+382 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst382 u5
  have r5 := at_inst382 (s := u5) e f h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,5,[(.write,s.regs.rsp+8,8)]⟩] u5 u6 at r5
  rw [p5,ptr] at r5
  obtain ⟨fr,save⟩ := store_at e (s := u4) f (t := u6) (w := a.b.atByte (xs.length+2))
    (g.cellWrite (i := 8) (by cases os <;> decide)) (by rw [← ptr,← dest];rfl)
  obtain ⟨m,put,cells⟩ := placed.written
  have after := cells.push g (i := 8) (by cases os <;> decide) (by decide)
    (by simp [kept,dataSlots,saved]) save
  have p6 : u6.rip = a.b.entry+387 := by
    change u5.rip+5 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst387 (s := u6) e fr h.live p6
  change Path engine os.profile a.b [⟨u6.rip,2,[]⟩] u6 (inst387 u6) at r6
  have canon := (e.executable _ (g.site (d := 428) (by rw [size os];decide))).2
  erw [inst387,p6,show a.b.entry+387+2+39 = a.b.entry+428 by simp only [BitVec.add_assoc];rfl,
    Cpu.setRipChecked,if_pos canon] at r6
  exact ⟨_,(r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))).append r6,⟨fr,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,placed.fit,m,put,after⟩

end Quic.PacketBuild.X86_64
