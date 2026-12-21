import Proofs.QuicFramesOutX86PayloadSpill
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


def chooseCopyLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+887,3,[]⟩,
   ⟨b.entry+890,3,[]⟩,
   ⟨b.entry+893,3,[]⟩,
   ⟨b.entry+896,2,[]⟩]

theorem chooseCopyScope (e : Loaded l a) : Scoped os.profile a.b (chooseCopyLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 887)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 890)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 893)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 896)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

private theorem chooseCopyAt {alignedPath : Prop} [Decidable alignedPath]
    (align : (a.b.atByte (payloadStart a.b q) ||| sourceAt a.b q) &&& 7 = 0 ↔ alignedPath)
    (e : Loaded l a) (before : PayloadArgs a s q) :
    ∃ t, Path engine os.profile a.b (chooseCopyLog os.profile a.b) s t ∧
      Pointers a t (if alignedPath then 898 else 949) q := by
  have h := before.active
  have p0 : s.rip = a.b.entry+887 := h.pc
  let u1 := inst887 s
  have r0 := at_inst887 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+890 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst890 u1
  have r1 := at_inst890 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+893 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst893 u2
  have r2 := at_inst893 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+896 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst896 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨u3.rip,2,[]⟩] u3 (inst896 u3) at r3
  rw [p3] at r3
  have path : Path engine os.profile a.b (chooseCopyLog os.profile a.b) s (inst896 u3) :=
    (r0.append (r1.append (r2))).append r3
  have test : Cc.ne.eval u3.flags = decide (¬ alignedPath) := by
    change Cc.ne.eval (Flags.logic .b (((s.regs.rdi ||| s.regs.rsi) &&& 255) &&& 7) u2.undefBit.1 u2.flags) = _
    rw [before.dst,before.src]
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval]
    apply Bool.eq_iff_iff.mpr
    simp
    rw [BitVec.and_assoc,BitVec.and_assoc]
    exact align
  rw [inst896,test] at path
  by_cases ok : alignedPath
  · simp only [decide_eq_true_eq,if_neg (show ¬ ¬alignedPath from fun bad => bad ok),if_pos ok] at path ⊢
    have next : u3.rip+2 = a.b.entry+898 := by rw [p3,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨h.frame,next,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,before.dst,before.src,before.count,before.state⟩
  · have target : u3.rip+2+51 = a.b.entry+949 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+949) = true := (e.executable _ (e.geometry.site (d := 949) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos ok,if_neg ok,target,Cpu.setRipChecked,if_pos canon] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,before.dst,before.src,before.count,before.state⟩

theorem chooseCopy (e : Loaded l a) (before : PayloadArgs a s q) :
    ∃ t, Path engine os.profile a.b (chooseCopyLog os.profile a.b) s t ∧
      Pointers a t (if copyAligned a.b q (payloadStart a.b q) then 898 else 949) q :=
  chooseCopyAt (copyMask _ _ _) e before

end Quic.FramesOut.X86_64
