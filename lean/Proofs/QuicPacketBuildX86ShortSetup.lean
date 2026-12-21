import Proofs.QuicPacketBuildX86Move
import Proofs.QuicPacketBuildX86ShortSites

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

def shortSetupLog (b : Buffers) : List Event :=
  [⟨b.entry+389,7,[(.read,b.connection+1992,8)]⟩,
   ⟨b.entry+396,3,[]⟩,
   ⟨b.entry+399,3,[]⟩,
   ⟨b.entry+402,2,[(.write,b.cursor,1)]⟩,
   ⟨b.entry+404,3,[]⟩,
   ⟨b.entry+407,4,[(.read,b.connection+104,8)]⟩,
   ⟨b.entry+411,4,[]⟩,
   ⟨b.entry+415,3,[]⟩]

theorem shortSetupScope (e : Loaded l a) : Scoped os.profile a.b (shortSetupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 389)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+1992,8)) (show reads os.profile a.b (a.b.connection+1992) 8 from .inl (g.connectionRead (i := 1992) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 399)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 402)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.cursor,1)) (show writes os.profile a.b a.b.cursor 1 from .inr (.inr (.inl (g.cursorByte)))))) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 407)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+104,8)) (show reads os.profile a.b (a.b.connection+104) 8 from .inl (g.connectionRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 411)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 415)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem shortSetup (e : Loaded l a) (c : HeaderStart a s 389) :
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
  have loc : s.regs.rbx+1992 = a.b.connection+1992 := by rw [h.connection]
  have loc' : s.regs.rbx+104 = a.b.connection+104 := by rw [h.connection]
  have phase : s.mem.readSize .q (s.regs.rbx+1992) = a.b.keyPhase.toBitVec := by
    rw [loc,read_word _ _ fit]
    exact init.phase g e.fields (read_word _ _ fit)
  have p0 : s.rip = a.b.entry+389 := h.pc
  let u1 := inst389 s
  have r0 := at_inst389 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+1992,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+396 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst396 u1
  have r1 := at_inst396 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+399 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst399 u2
  have r2 := at_inst399 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+402 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst402 u3
  have r3 := at_inst402 (s := u3) e h.frame h.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,2,[(.write,s.regs.rdi,1)]⟩] u3 u4 at r3
  rw [p3,c.dst] at r3
  have store : u4.mem = s.mem.write a.b.cursor ((Value.trunc .b u3.regs.rax).setWidth 8) := by rw [← c.dst];rfl
  have value : UInt8.ofBitVec ((Value.trunc .b u3.regs.rax).setWidth 8) = shortTag a.b := by
    change UInt8.ofBitVec ((Value.trunc .b (Value.trunc .d ((Value.trunc .d (Value.trunc .d ((Value.trunc .d (s.mem.readSize .q (s.regs.rbx+1992))) <<< 2))) ||| 67))).setWidth 8) = _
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
  have size' : u4.mem.readSize .q (s.regs.rbx+104) = BitVec.ofNat 64 a.b.destinationSize := by
    rw [loc',read_word _ _ fit']
    exact after.destSize g e.fields (read_word _ _ fit')
  have p4 : u4.rip = a.b.entry+404 := by
    change u3.rip+2 = _
    rw [p3,BitVec.add_assoc];rfl
  let u5 := inst404 u4
  have r4 := at_inst404 (s := u4) e fr h.live p4
  change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+407 := by
    change u4.rip+3 = _
    rw [p4,BitVec.add_assoc];rfl
  let u6 := inst407 u5
  have r5 := at_inst407 (s := u5) e fr h.live p5
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r5
  change Path engine os.profile a.b [⟨u5.rip,4,[(.read,s.regs.rbx+104,8)]⟩] u5 u6 at r5
  rw [p5,loc'] at r5
  have p6 : u6.rip = a.b.entry+411 := by
    change u5.rip+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let u7 := inst411 u6
  have r6 := at_inst411 (s := u6) e fr h.live p6
  change Path engine os.profile a.b [⟨u6.rip,4,[]⟩] u6 u7 at r6
  rw [p6] at r6
  have p7 : u7.rip = a.b.entry+415 := by
    change u6.rip+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let u8 := inst415 u7
  have r7 := at_inst415 (s := u7) e fr h.live p7
  change Path engine os.profile a.b [⟨u7.rip,3,[]⟩] u7 u8 at r7
  rw [p7] at r7
  have p8 : u8.rip = a.b.entry+418 := by
    change u7.rip+3 = _
    rw [p7,BitVec.add_assoc];rfl
  refine ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),
    ⟨fr,p8,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,after,?_,?_,size'⟩
  · change s.regs.rdi+1 = _
    rw [c.dst];rfl
  · change s.regs.rbx+112 = _
    rw [h.connection];rfl

end Quic.PacketBuild.X86_64
