import Proofs.QuicPacketBuildX86PNBytes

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

def pnLog (p : Profile) (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+428,4,[(.read,b.packet+24,8)]⟩,
   ⟨b.entry+432,2,[]⟩,
   ⟨b.entry+434,5,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+439,2,[(.write,b.atByte n,4)]⟩,
   ⟨b.entry+441,4,[]⟩,
   ⟨b.entry+445,3,[]⟩,
   ⟨b.entry+448,3,[]⟩,
   ⟨b.entry+451,4,[(.write,b.packet+8,8)]⟩]

theorem pnScope (e : Loaded l a) (fit : a.b.start+n+4 ≤ 1184) : Scoped os.profile a.b (pnLog os.profile a.b n) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.packet+24,8)) (show reads os.profile a.b (a.b.packet+24) 8 from .inr (.inr (.inl (g.packetWord (i := 24) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 434)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8)) (g.slotRead (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 439)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte n,4)) (g.wireFour fit))) ?_
  refine Scoped.cons (g.observed (d := 441)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 445)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 451)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.packet+8,8)) (show writes os.profile a.b (a.b.packet+8) 8 from .inr (.inl (g.packetWord (i := 8) (by decide)))))) ?_
  exact .empty

structure CompleteHeader (a : Invocation os) (t : Cpu) (xs : List UInt8) (gap : Nat) : Prop where
  active : Active a t 455 a.b.cursor
  head : HeaderWritten os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a) xs gap
  dst : t.regs.rdx = (a.b.atByte (sizeWithPN xs gap))

theorem pnPath (e : Loaded l a) {xs : List UInt8} {gap : Nat} (c : NumberReady a s xs gap) :
    ∃ t, Path engine os.profile a.b (pnLog os.profile a.b (xs.length+gap)) s t ∧
      CompleteHeader a t xs gap := by
  let n := xs.length+gap
  have fit : a.b.start+n+4 ≤ 1184 := c.bytesSet.fit
  have h := c.active
  have g := e.geometry
  have hit : inside a.b.record (a.b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have valid := subvalid g.record hit
  have wr : writes os.profile a.b (a.b.packet+8) 8 := .inr (.inl (g.packetWord (i := 8) (by decide)))
  have loc : s.regs.r14+24 = a.b.packet+24 := by rw [h.packet]
  have loc8 : s.regs.r14+8 = a.b.packet+8 := by rw [h.packet]
  have num : s.mem.readSize .q (s.regs.r14+24) = a.b.number.toBitVec := by
    rw [loc,read_word _ _ valid]
    exact c.bytesSet.number g
  obtain ⟨v,hv,bank⟩ := c.bytesSet.written
  have ptr : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [h.sp];rfl
  have dst : s.mem.readSize .q (s.regs.rsp+8) = a.b.atByte n := by
    rw [ptr,read_word _ _ (bank.cellValid g List.mem_cons_self)]
    exact bank.value _ _ List.mem_cons_self
  have lead : Leading os.profile a.b (bytes a.initial.mem) (bytes s.mem) (kept a) xs gap :=
    ⟨c.bytesSet.fit,v,hv,bank.drop⟩
  have pos : s.mem.readSize .q (s.regs.rsp+8)+4 = a.b.atByte (sizeWithPN xs gap) := by rw [dst];exact pnEnd _ _ _
  have sizeEq : s.mem.readSize .q (s.regs.rsp+8)+4-s.regs.r12 = BitVec.ofNat 64 (sizeWithPN xs gap) := by
    rw [pos,h.cursor,headerOffset]
  have p0 : s.rip = a.b.entry+428 := h.pc
  let u1 := inst428 s
  have r0 := at_inst428 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.r14+24,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+432 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst432 u1
  have r1 := at_inst432 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+434 := by
    change u1.rip+2 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst434 u2
  have r2 := at_inst434 (s := u2) e h.frame h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+8,8)]⟩] u2 u3 at r2
  rw [p2,ptr] at r2
  have p3 : u3.rip = a.b.entry+439 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst439 u3
  have r3 := at_inst439 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,2,[(.write,s.mem.readSize .q (s.regs.rsp+8),4)]⟩] u3 u4 at r3
  rw [p3,dst] at r3
  obtain ⟨f,put⟩ := storeFour g (s := s) h.frame (t := u4) fit
    (pnByte a.b.number.toBitVec 24) (pnByte a.b.number.toBitVec 16)
    (pnByte a.b.number.toBitVec 8) (pnByte a.b.number.toBitVec 0) (by
      change s.mem.writeSize .d (s.mem.readSize .q (s.regs.rsp+8)) (swapped (s.mem.readSize .q (s.regs.r14+24))) = _
      rw [num,dst,pnWrite])
  have p4 : u4.rip = a.b.entry+441 := by
    change u3.rip+2 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst441 u4
  have r4 := at_inst441 (s := u4) e f h.live p4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+445 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst445 u5
  have r5 := at_inst445 (s := u5) e f h.live p5
  change Path engine os.profile a.b [⟨u5.rip,3,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+448 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst448 u6
  have r6 := at_inst448 (s := u6) e f h.live p6
  change Path engine os.profile a.b [⟨u6.rip,3,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+451 := by
    change u6.rip+3 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst451 u7
  have r7 := at_inst451 (s := u7) e f h.live p7
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r7
  change Path engine os.profile a.b [⟨u7.rip,4,[(.write,s.regs.r14+8,8)]⟩] u7 u8 at r7
  rw [p7,loc8] at r7
  obtain ⟨fr,store⟩ := store_at e (s := u4) f (t := u8) (w := BitVec.ofNat 64 (sizeWithPN xs gap))
    wr (by rw [← loc8,← sizeEq];rfl)
  have p8 : u8.rip = a.b.entry+455 := by
    change u7.rip+4 = _
    rw [p7,BitVec.add_assoc];rfl
  exact ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),⟨fr,p8,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,lead.finish g put store,pos⟩

end Quic.PacketBuild.X86_64
