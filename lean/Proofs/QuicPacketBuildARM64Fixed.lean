import Proofs.QuicPacketBuildARM64Four

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def fixedLog (b : Buffers) : List Event :=
  [⟨b.entry+140,4,[]⟩,
   ⟨b.entry+144,4,[]⟩,
   ⟨b.entry+148,4,[(.write,b.atByte 0,4)]⟩,
   ⟨b.entry+152,4,[]⟩,
   ⟨b.entry+156,4,[(.write,b.atByte 4,1)]⟩,
   ⟨b.entry+160,4,[(.read,b.connection+104,8)]⟩,
   ⟨b.entry+164,4,[(.write,b.atByte 5,1)]⟩,
   ⟨b.entry+168,4,[]⟩,
   ⟨b.entry+172,4,[]⟩]

theorem fixedScope (e : Loaded l a) : Scoped os.profile a.b (fixedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte 0,4)) (g.wireFour (n := 0) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte 4,1)) (g.atByteWrite (n := 4) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+104,8)) (show reads os.profile a.b (a.b.connection+104) 8 from .inl (g.connectionRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.atByte 5,1)) (g.atByteWrite (n := 5) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fixedSetup (e : Loaded l a) (c : HeaderStart a s 140)
    (long : a.b.space ≠ 2) :
    ∃ t, Path engine os.profile a.b (fixedLog a.b) s t ∧
      ReadyMove a t .long (destMove a.b 6) (kept a) (longFixed a.b) := by
  have g := e.geometry
  have h := c.active
  have init := Prefix.start g c.bank
  have hit : inside a.b.state (a.b.connection+104) 8 := g.connectionRead (i := 104) (by decide)
  have fit : (a.b.connection+104).toNat+8 ≤ 2^64 := subvalid g.state hit
  have len := g.start
  have loc : reg s 19+104 = a.b.connection+104 := by rw [h.connection]
  have pos0 : reg s 24 = a.b.atByte 0 := by simpa [Buffers.atByte] using c.dst
  have p0 : s.pc = a.b.entry+140 := h.pc
  let u1 := inst140 s
  have r0 := at_inst140 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+144 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst144 u1
  have r1 := at_inst144 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+144,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+148 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst148 u2
  have r2 := at_inst148 (s := u2) e h.frame h.live p2 (h.frame.write e _ _ (by change writes _ _ (reg s 24) 4;rw [pos0];exact g.wireFour (by omega)))
  change Path engine os.profile a.b [⟨a.b.entry+148,4,[(.write,reg s 24,4)]⟩] u2 u3 at r2
  rw [pos0] at r2
  obtain ⟨f3,w3⟩ := storeFour g h.frame (t := u3) (n := 0) (by omega) (longTag a.b) 0 0 0 (by
    change s.mem.write32 (reg s 24) ((((195#32 ||| ((reg s 20).setWidth 32 <<< 5)).setWidth 64).setWidth 32)) = _
    rw [pos0,h.space,← atByte_next a.b 2,← atByte_next a.b 1,← atByte_next a.b 0,longTag]
    rcases g.longSpace long with eq|eq <;> rw [eq] <;> simp only [ite_true,ite_false,show ¬ (1:Nat) = 0 by decide] <;>
      simp only [Arm64.Memory.write32,BitVec.add_zero,BitVec.add_assoc] <;> rfl)
  have b3 := init.add g w3 rfl (by simp;omega)
  have pos4 : reg u3 24 = a.b.atByte 4 := by
    change reg s 24+4 = _
    rw [c.dst];rfl
  have p3 : u3.pc = a.b.entry+152 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst152 u3
  have r3 := at_inst152 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+152,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+156 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst156 u4
  have r4 := at_inst156 (s := u4) e f3 h.live p4 (f3.write e _ _ (by change writes _ _ (reg u3 24) 1;rw [pos4];exact g.atByteWrite (by omega)))
  change Path engine os.profile a.b [⟨a.b.entry+156,4,[(.write,reg u3 24,1)]⟩] u4 u5 at r4
  rw [pos4] at r4
  obtain ⟨f5,w5⟩ := storeByte g (s := u3) f3 (t := u5) (n := 4) (by omega) 1 (by rw [← pos4];rfl)
  have b5 := b3.byte g w5 rfl (by omega)
  have pos5 : reg u5 24 = a.b.atByte 5 := by
    change reg u3 24+1 = _
    rw [pos4,atByte_next]
  have p5 : u5.pc = a.b.entry+160 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst160 u5
  have r5 := at_inst160 (s := u5) e f5 h.live p5 (f5.read e _ _ (by change reads _ _ (reg s 19+104) 8;rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+160,4,[(.read,reg s 19+104,8)]⟩] u5 u6 at r5
  rw [loc] at r5
  have count : u5.mem.read64 (reg s 19+104) = BitVec.ofNat 64 a.b.destinationSize := by
    rw [loc,read_word _ _ fit]
    exact b5.destSize g e.fields (read_word _ _ fit)
  have p6 : u6.pc = a.b.entry+164 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst164 u6
  have r6 := at_inst164 (s := u6) e f5 h.live p6 (f5.write e _ _ (by change writes _ _ (reg u5 24) 1;rw [pos5];exact g.atByteWrite (by omega)))
  change Path engine os.profile a.b [⟨a.b.entry+164,4,[(.write,reg u5 24,1)]⟩] u6 u7 at r6
  rw [pos5] at r6
  obtain ⟨fr,put⟩ := storeByte g (s := u5) f5 (t := u7) (n := 5) (by omega)
    (UInt8.ofNat a.b.destinationSize) (by
    rw [← pos5,← g.sizeByte,← count]
    rfl)
  have bank := b5.byte g put rfl (by omega)
  have p7 : u7.pc = a.b.entry+168 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst168 u7
  have r7 := at_inst168 (s := u7) e fr h.live p7
  change Path engine os.profile a.b [⟨a.b.entry+168,4,[]⟩] u7 u8 at r7
  have p8 : u8.pc = a.b.entry+172 := by
    change u7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let u9 := inst172 u8
  have r8 := at_inst172 (s := u8) e fr h.live p8
  change Path engine os.profile a.b [⟨a.b.entry+172,4,[]⟩] u8 u9 at r8
  have p9 : u9.pc = a.b.entry+176 := by
    change u8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  refine ⟨u9,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8)))))))),
    ⟨fr,p9,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,bank,?_,?_,count⟩
  · change reg u5 24+1 = _
    rw [pos5,atByte_next];rfl
  · change reg s 19+112 = _
    rw [h.connection];rfl

end Quic.PacketBuild.ARM64
