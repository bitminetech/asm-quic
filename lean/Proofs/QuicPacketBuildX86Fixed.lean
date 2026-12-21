import Proofs.QuicPacketBuildX86ChooseTag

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

def fixedLog (b : Buffers) : List Event :=
  [⟨b.entry+146,2,[(.write,b.atByte 0,1)]⟩,
   ⟨b.entry+148,7,[(.write,b.atByte 1,4)]⟩,
   ⟨b.entry+155,4,[(.read,b.connection+104,8)]⟩,
   ⟨b.entry+159,3,[(.write,b.atByte 5,1)]⟩,
   ⟨b.entry+162,4,[]⟩,
   ⟨b.entry+166,4,[]⟩,
   ⟨b.entry+170,3,[]⟩]

theorem fixedScope (e : Loaded l a) : Scoped os.profile a.b (fixedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 146)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte 0,1)) (g.atByteWrite (n := 0) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte 1,4)) (g.wireFour (n := 1) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 155)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+104,8)) (show reads os.profile a.b (a.b.connection+104) 8 from .inl (g.connectionRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 159)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte 5,1)) (g.atByteWrite (n := 5) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 162)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 166)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fixedSetup (e : Loaded l a) (c : HeaderStart a s 146)
    (tag : (Value.trunc .b s.regs.rax).setWidth 8 = (longTag a.b).toBitVec) :
    ∃ t, Path engine os.profile a.b (fixedLog a.b) s t ∧
      ReadyMove a t .long (destMove a.b 6) (kept a) (longFixed a.b) := by
  have g := e.geometry
  have h := c.active
  have init := Prefix.start g c.bank
  have hit : inside a.b.state (a.b.connection+104) 8 := g.connectionRead (i := 104) (by decide)
  have fit : (a.b.connection+104).toNat+8 ≤ 2^64 := subvalid g.state hit
  have len := g.start
  have loc : s.regs.rbx+104 = a.b.connection+104 := by rw [h.connection]
  have pos0 : s.regs.rdi = a.b.atByte 0 := by simpa [Buffers.atByte] using c.dst
  have p0 : s.rip = a.b.entry+146 := h.pc
  let u1 := inst146 s
  have r0 := at_inst146 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,2,[(.write,s.regs.rdi,1)]⟩] s u1 at r0
  rw [p0,pos0] at r0
  obtain ⟨f1,w1⟩ := storeByte g h.frame (t := u1) (n := 0) (by omega) (longTag a.b) (by
    rw [← pos0,← tag];rfl)
  have b1 := init.byte g w1 rfl (by omega)
  have pos1 : s.regs.rdi+1 = a.b.atByte 1 := by rw [c.dst];rfl
  have p1 : u1.rip = a.b.entry+148 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst148 u1
  have r1 := at_inst148 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.write,s.regs.rdi+1,4)]⟩] u1 u2 at r1
  rw [p1,pos1] at r1
  obtain ⟨f2,w2⟩ := storeFour g (s := u1) f1 (t := u2) (n := 1) (by omega) 0 0 0 1 (by
    rw [← pos1]
    change u1.mem.writeSize .d (s.regs.rdi+1) 16777216 = _
    rw [pos1,← atByte_next a.b 3,← atByte_next a.b 2,← atByte_next a.b 1];rfl)
  have b2 := b1.add g w2 rfl (by simp;omega)
  have pos5 : s.regs.rdi+5 = a.b.atByte 5 := by rw [c.dst];rfl
  have p2 : u2.rip = a.b.entry+155 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst155 u2
  have r2 := at_inst155 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,s.regs.rbx+104,8)]⟩] u2 u3 at r2
  rw [p2,loc] at r2
  have count : u2.mem.readSize .q (s.regs.rbx+104) = BitVec.ofNat 64 a.b.destinationSize := by
    rw [loc,read_word _ _ fit]
    exact b2.destSize g e.fields (read_word _ _ fit)
  have p3 : u3.rip = a.b.entry+159 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst159 u3
  have r3 := at_inst159 (s := u3) e f2 h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,3,[(.write,s.regs.rdi+5,1)]⟩] u3 u4 at r3
  rw [p3,pos5] at r3
  obtain ⟨fr,put⟩ := storeByte g (s := u2) f2 (t := u4) (n := 5) (by omega)
    (UInt8.ofNat a.b.destinationSize) (by
    rw [← pos5,← g.sizeByte,← count]
    change u2.mem.write (s.regs.rdi+5) ((Value.trunc .b (u2.mem.readSize .q (s.regs.rbx+104))).setWidth 8) = _
    simp [Value.trunc,Size.mask,show ∀ v : BitVec 8, v &&& 255#8 = v from fun _ => BitVec.and_allOnes])
  have bank := b2.byte g put rfl (by omega)
  have p4 : u4.rip = a.b.entry+162 := by
    change u3.rip+3 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst162 u4
  have r4 := at_inst162 (s := u4) e fr h.live p4
  change Path engine os.profile a.b [⟨u4.rip,4,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+166 := by
    change u4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst166 u5
  have r5 := at_inst166 (s := u5) e fr h.live p5
  change Path engine os.profile a.b [⟨u5.rip,4,[]⟩] u5 u6 at r5
  rw [p5] at r5
  have p6 : u6.rip = a.b.entry+170 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst170 u6
  have r6 := at_inst170 (s := u6) e fr h.live p6
  change Path engine os.profile a.b [⟨u6.rip,3,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+173 := by
    change u6.rip+3 = _
    rw [p6,BitVec.add_assoc];rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨fr,p7,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,bank,?_,?_,count⟩
  · change s.regs.rdi+6 = _
    rw [c.dst];rfl
  · change s.regs.rbx+112 = _
    rw [h.connection];rfl

end Quic.PacketBuild.X86_64
