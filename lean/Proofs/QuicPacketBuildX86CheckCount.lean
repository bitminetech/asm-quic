import Proofs.QuicPacketBuildX86AfterFrames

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Cpu} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)
open Quic.TPWrite.X86_64 (read_word)

def inspectLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+511,5,[(.read,scratchAt p b 24,8)]⟩,
   ⟨b.entry+516,3,[]⟩,
   ⟨b.entry+519,2,[]⟩]

theorem inspectScope (e : Loaded l a) : Scoped os.profile a.b (inspectLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 511)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 24,8)) (g.reportRead))) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 519)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Pending (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 521 a.b.cursor
  reply : Reported os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a)
  value : t.regs.rax = (BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem)))

theorem testCount (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q v u f) = decide (v = 0) := by
  have mask : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]

theorem checkCount (e : Loaded l a) (c : AfterFrames a s) :
    ∃ t, Path engine os.profile a.b (inspectLog os.profile a.b) s t ∧
      (if payloadSize a.b (bytes a.initial.mem) = 0 then AtReturn a t else Pending a t) := by
  have h := c.active
  have g := e.geometry
  let v := wordAt (bytes s.mem) (scratchAt os.profile a.b 24)
  have eq : v = (BitVec.ofNat 64 (payloadSize a.b (bytes a.initial.mem))) := by
    rw [← c.reply.count]
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have test : v = 0 ↔ payloadSize a.b (bytes a.initial.mem) = 0 := by
    rw [← c.reply.count,← BitVec.toNat_inj]
    rfl
  have loc : s.regs.rsp+56 = scratchAt os.profile a.b 24 := by rw [h.sp];cases os <;> rfl
  have val : s.mem.readSize .q (s.regs.rsp+56) = v := by
    rw [loc]
    exact read_word _ _ (subvalid g.scratch g.framesOut)
  have p0 : s.rip = a.b.entry+511 := h.pc
  let u1 := inst511 s
  have r0 := at_inst511 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s u1 at r0
  rw [p0,loc] at r0
  have p1 : u1.rip = a.b.entry+516 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst516 u1
  have r1 := at_inst516 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+519 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have last := at_inst519 (s := u2) e h.frame h.live p2
  have path : Path engine os.profile a.b (inspectLog os.profile a.b) s (inst519 u2) := by
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 _ at last
    rw [p2] at last
    exact (r0.append (r1)).append last
  have flag : Cc.e.eval u2.flags = decide (v = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rsp+56)) u1.undefBit.1 u1.flags) = _
    rw [val,testCount]
  rw [inst519,flag] at path
  simp only [decide_eq_true_eq,test] at path
  have canon := (e.executable _ (g.site (d := 534) (by rw [size os];decide))).2
  by_cases take : payloadSize a.b (bytes a.initial.mem) = 0
  · have target : u2.rip+2+13 = a.b.entry+534 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [if_pos take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.reply.finish g (by rw [committed,if_pos take];rfl)⟩
  · have target : u2.rip+2 = a.b.entry+521 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [if_neg take] at path ⊢
    erw [target] at path
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.reply,val.trans eq⟩
end Quic.PacketBuild.X86_64
