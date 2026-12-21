import Proofs.QuicPacketBuildARM64Move
import Proofs.QuicPacketBuildARM64ShortSites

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

def shortSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+392,4,[(.read,b.connection+1992,8)]⟩,
   ⟨b.entry+396,4,[]⟩,
   ⟨b.entry+400,4,[]⟩,
   ⟨b.entry+404,4,[(.write,b.cursor,1)]⟩,
   ⟨b.entry+408,4,[(.read,b.connection+104,8)]⟩,
   ⟨b.entry+412,4,[]⟩,
   ⟨b.entry+416,4,[]⟩]

theorem shortSetupScope (e : Loaded l a) : Scoped os.profile a.b (shortSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+1992,8)) (show reads os.profile a.b (a.b.connection+1992) 8 from .inl (g.connectionRead (i := 1992) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.cursor,1)) (show writes os.profile a.b a.b.cursor 1 from .inr (.inr (.inl (g.cursorByte)))))) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+104,8)) (show reads os.profile a.b (a.b.connection+104) 8 from .inl (g.connectionRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem shortSetup (e : Loaded l a) (c : HeaderStart a s 392) :
    ∃ t, Path engine os.profile a.b (shortSetupLog a.b) s t ∧
      ReadyMove a t .short (destMove a.b 1) (kept a) [shortTag a.b] := by
  have g := e.geometry
  have h := c.active
  have init := Prefix.start g c.bank
  have hit : inside a.b.state (a.b.connection+1992) 8 := g.connectionRead (i := 1992) (by decide)
  have fit : (a.b.connection+1992).toNat+8 ≤ 2^64 := subvalid g.state hit
  have hit' : inside a.b.state (a.b.connection+104) 8 := g.connectionRead (i := 104) (by decide)
  have fit' : (a.b.connection+104).toNat+8 ≤ 2^64 := subvalid g.state hit'
  have len := g.start
  have loc : reg s 19+1992 = a.b.connection+1992 := by rw [h.connection]
  have loc' : reg s 19+104 = a.b.connection+104 := by rw [h.connection]
  have phase : s.mem.read64 (reg s 19+1992) = a.b.keyPhase.toBitVec := by
    rw [loc,read_word _ _ fit]
    exact init.phase g e.fields (read_word _ _ fit)
  have p0 : s.pc = a.b.entry+392 := h.pc
  let u1 := inst392 s
  have r0 := at_inst392 (s := s) e h.frame h.live p0 (h.frame.read e _ _ (by rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+392,4,[(.read,reg s 19+1992,8)]⟩] s u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+396 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst396 u1
  have r1 := at_inst396 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+396,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+400 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst400 u2
  have r2 := at_inst400 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+404 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst404 u3
  have r3 := at_inst404 (s := u3) e h.frame h.live p3 (h.frame.write e _ _ (by change writes _ _ (reg s 24) 1;rw [c.dst];exact .inr (.inr (.inl g.cursorByte))))
  change Path engine os.profile a.b [⟨a.b.entry+404,4,[(.write,reg s 24,1)]⟩] u3 u4 at r3
  rw [c.dst] at r3
  have store : u4.mem = s.mem.write8 a.b.cursor ((reg u3 10).setWidth 8) := by rw [← c.dst];rfl
  have value : UInt8.ofBitVec ((reg u3 10).setWidth 8) = shortTag a.b := by
    change UInt8.ofBitVec ((((67#32 ||| ((s.mem.read64 (reg s 19+1992)).setWidth 32 <<< 2)).setWidth 64).setWidth 8)) = _
    rw [phase,shortTag]
    rcases g.phaseBit with eq|eq <;> rw [eq] <;> rfl
  have valid : Writable os.profile a.b a.b.cursor := .inr (.inr (.inl (submem g.cursorByte ⟨Nat.le_refl _,Nat.lt_succ_self _⟩)))
  have fr : Framed a u4 := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have wrote : ByteWrite (bytes s.mem) (bytes u4.mem) a.b.cursor (shortTag a.b) := by
    rw [store,← value];exact byteWrite _ _ _
  have after : Prefix os.profile a.b (bytes a.initial.mem) (bytes u4.mem) (kept a) [shortTag a.b] := by
    have w : ByteWrite (bytes s.mem) (bytes u4.mem) (a.b.atByte 0) (shortTag a.b) := by
      simpa [Buffers.atByte] using wrote
    exact init.byte g w rfl (by omega)
  have size' : u4.mem.read64 (reg s 19+104) = BitVec.ofNat 64 a.b.destinationSize := by
    rw [loc',read_word _ _ fit']
    exact after.destSize g e.fields (read_word _ _ fit')
  have p4 : u4.pc = a.b.entry+408 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst408 u4
  have r4 := at_inst408 (s := u4) e fr h.live p4 (fr.read e _ _ (by change reads _ _ (reg s 19+104) 8;rw [loc'];exact .inl hit'))
  change Path engine os.profile a.b [⟨a.b.entry+408,4,[(.read,reg s 19+104,8)]⟩] u4 u5 at r4
  rw [loc'] at r4
  have p5 : u5.pc = a.b.entry+412 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst412 u5
  have r5 := at_inst412 (s := u5) e fr h.live p5
  change Path engine os.profile a.b [⟨a.b.entry+412,4,[]⟩] u5 u6 at r5
  have p6 : u6.pc = a.b.entry+416 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst416 u6
  have r6 := at_inst416 (s := u6) e fr h.live p6
  change Path engine os.profile a.b [⟨a.b.entry+416,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+420 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨fr,p7,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,after,?_,?_,size'⟩
  · change reg s 24+1 = _
    rw [c.dst];rfl
  · change reg s 19+112 = _
    rw [h.connection];rfl

end Quic.PacketBuild.ARM64
