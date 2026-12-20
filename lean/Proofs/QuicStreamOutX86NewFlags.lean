import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86NewSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

private theorem test16 (v : Address) (bit : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .b ((v &&& 255) &&& 16) bit f) = decide (v &&& 16 = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]

private theorem test32 (v : Address) (bit : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .b ((v &&& 255) &&& 32) bit f) = decide (v &&& 32 ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]

def finRequestedLog (b : Buffers) : List Event :=
  [⟨b.entry+1116,2,[]⟩,
   ⟨b.entry+1118,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+1122,2,[]⟩,
   ⟨b.entry+1124,2,[]⟩]

theorem finRequestedScope (e : Loaded l a) : Scoped os.profile a.b (finRequestedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1118)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from
        .inl (g.streamRead (i := 48) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1122)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem finRequested (e : Loaded l a) (src : CreditAt a s q 1116 n)
    (flags : guardWord a.b s = q.flags.toBitVec) :
    ∃ t, Path engine os.profile a.b (finRequestedLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if q.flags.toBitVec &&& 16 = 0 then 1141 else 1126) n ∧
      t.regs.rax = q.flags.toBitVec ∧ t.regs.rsi = 0 := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1116 := h.pc
  have read : s.mem.readSize .q (s.regs.rbp+48) = q.flags.toBitVec := by rw [h.stream];exact flags
  let u1 := inst1116 s
  have r0 := at_inst1116 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+1118 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst1118 u1
  have r1 := at_inst1118 (s := u1) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,4,[(.read,s.regs.rbp+48,8)]⟩] u1 u2 at r1
  rw [p1,h.stream] at r1
  have p2 : u2.rip = a.b.entry+1122 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1122 u2
  have r2 := at_inst1122 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+1124 := by
    change u2.rip+2 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1124 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 (inst1124 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (finRequestedLog a.b) s (inst1124 u3) :=
    r0.append (r1.append (r2.append (r3)))
  have branch : Cc.e.eval u3.flags = decide (q.flags.toBitVec &&& 16 = 0) := by
    change Cc.e.eval (Flags.logic .b ((s.mem.readSize .q (s.regs.rbp+48) &&& 255) &&& 16) u2.undefBit.1 u2.flags) = _
    rw [test16,read]
  rw [inst1124,branch] at path
  by_cases take : q.flags.toBitVec &&& 16 = 0
  · have target : u3.rip+2+15 = a.b.entry+1141 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1141) = true :=
      (e.executable _ (e.geometry.site (d := 1141) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
      src.sent,src.last,src.bytesLeft⟩,read,rfl⟩
  · have target : u3.rip+2 = a.b.entry+1126 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
      src.sent,src.last,src.bytesLeft⟩,read,rfl⟩

def alreadySentLog (b : Buffers) : List Event :=
  [⟨b.entry+1126,2,[]⟩,
   ⟨b.entry+1128,2,[]⟩]

theorem alreadySentScope (e : Loaded l a) : Scoped os.profile a.b (alreadySentLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1126)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1128)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem alreadySent (e : Loaded l a) (src : CreditAt a s q 1126 n)
    (flags : s.regs.rax = q.flags.toBitVec) (zero : s.regs.rsi = 0) :
    ∃ t, Path engine os.profile a.b (alreadySentLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if q.flags.toBitVec &&& 32 ≠ 0 then 1141 else 1130) n ∧
      t.regs.rax = q.flags.toBitVec ∧ t.regs.rsi = 0 := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1126 := h.pc
  let u1 := inst1126 s
  have r0 := at_inst1126 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+1128 := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1128 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst1128 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (alreadySentLog a.b) s (inst1128 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (q.flags.toBitVec &&& 32 ≠ 0) := by
    change Cc.ne.eval (Flags.logic .b ((s.regs.rax &&& 255) &&& 32) s.undefBit.1 s.flags) = _
    rw [test32,flags]
  rw [inst1128,branch] at path
  by_cases take : q.flags.toBitVec &&& 32 ≠ 0
  · have target : u1.rip+2+11 = a.b.entry+1141 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1141) = true :=
      (e.executable _ (e.geometry.site (d := 1141) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
      src.sent,src.last,src.bytesLeft⟩,flags,zero⟩
  · have target : u1.rip+2 = a.b.entry+1130 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
      src.sent,src.last,src.bytesLeft⟩,flags,zero⟩

end Quic.StreamOut.X86_64
