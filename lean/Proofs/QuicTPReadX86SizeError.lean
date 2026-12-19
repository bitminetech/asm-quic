import Proofs.QuicTPReadX86SizeErrorSites

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

def sizeStatusLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+333,5,[(.read,b.fp p+64,8)]⟩,
   ⟨b.entry+338,5,[(.read,b.fp p+72,8)]⟩,
   ⟨b.entry+343,3,[]⟩,
   ⟨b.entry+346,2,[]⟩]

theorem sizeStatusScope (e : Loaded l a) : Scoped os.profile a.b (sizeStatusLog os.profile a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 333)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.fp os.profile+64,8))
      (show reads os.profile a.b (a.b.fp os.profile+64) 8 from
        .inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (e.geometry.frameWord (w := 8) (off := 64) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 338)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.fp os.profile+72,8))
      (show reads os.profile a.b (a.b.fp os.profile+72) 8 from
        .inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (e.geometry.frameWord (w := 8) (off := 72) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 343)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 346)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sizeStatus (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 333 cur wire q) (status : s.regs.rax = 2) :
    ∃ t, Route engine os.profile a.b c ((sizeStatusLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 363 cur wire q := by
  have r0 := sizeErrorStep0 (s := s) e h.frame h.live h.pc
  let u1 := sizeError0 s
  have p1 : u1.rip = a.b.entry + 338 := by
    change s.rip + 5 = _
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have r1 := sizeErrorStep1 (s := u1) e (h.frame.sameMem rfl) h.live p1
  let u2 := sizeError1 u1
  have p2 : u2.rip = a.b.entry + 343 := by
    change u1.rip + 5 = _
    rw [p1];simp only [BitVec.add_assoc];rfl
  have r2 := sizeErrorStep2 (s := u2) e (h.frame.sameMem rfl) h.live p2
  let u3 := sizeError2 u2
  have p3 : u3.rip = a.b.entry + 346 := by
    change u2.rip + 3 = _
    rw [p2];simp only [BitVec.add_assoc];rfl
  have take3 : Cc.ne.eval u3.flags = true := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax u2.undefBit.1 u2.flags) = _
    rw [status]
    rfl
  have r3 := sizeErrorStep3 (s := u3) e (h.frame.sameMem rfl) h.live p3 take3
  let u4 := sizeError3 u3
  have p4 : u4.rip = a.b.entry + 363 := by
    change u3.rip + 2 + 15 = _
    rw [p3];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (sizeStatusLog os.profile a.b) s u4 := by
    have steps := r0.append (r1.append (r2.append r3))
    have sp : u1.regs.rsp = a.b.fp os.profile := h.sp
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,p1,p2,p3,sp,h.sp,sizeStatusLog] using steps
  exact ⟨_,.block path (sizeStatusScope e),h.frame.sameMem rfl,h.live,p4,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩

def absentSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+363,2,[]⟩,
   ⟨b.entry+365,2,[]⟩,
   ⟨b.entry+367,3,[]⟩,
   ⟨b.entry+370,6,[]⟩]

theorem absentSizeScope (e : Loaded l a) : Scoped os.profile a.b (absentSizeLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 363)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 365)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 367)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 370)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem absentSize (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 363 cur wire q) :
    ∃ t, Route engine os.profile a.b c ((absentSizeLog a.b).map Observation.step) s t ∧
      LoopAt a t 1441 cur wire q := by
  let u4 := s
  have p4 : u4.rip = a.b.entry + 363 := h.pc
  have r4 := sizeErrorStep4 (s := u4) e (h.frame.sameMem rfl) h.live p4
  let u5 := sizeError4 u4
  have p5 : u5.rip = a.b.entry + 365 := by
    change u4.rip + 2 = _
    rw [p4];simp only [BitVec.add_assoc];rfl
  have r5 := sizeErrorStep5 (s := u5) e (h.frame.sameMem rfl) h.live p5
  let u6 := sizeError5 u5
  have p6 : u6.rip = a.b.entry + 367 := by
    change u5.rip + 2 = _
    rw [p5];simp only [BitVec.add_assoc];rfl
  have r6 := sizeErrorStep6 (s := u6) e (h.frame.sameMem rfl) h.live p6
  let u7 := sizeError6 u6
  have p7 : u7.rip = a.b.entry + 370 := by
    change u6.rip + 3 = _
    rw [p6];simp only [BitVec.add_assoc];rfl
  have take7 : Cc.e.eval u7.flags = true := by
    change Cc.e.eval (Flags.logic .q 0 u6.undefBit.1 u6.flags) = _
    rfl
  have r7 := sizeErrorStep7 (s := u7) e (h.frame.sameMem rfl) h.live p7 take7
  let u8 := sizeError7 u7
  have p8 : u8.rip = a.b.entry + 1441 := by
    change u7.rip + 6 + 1065 = _
    rw [p7];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (absentSizeLog a.b) s u8 := by
    have steps := r4.append (r5.append (r6.append r7))
    simpa [observe,p4,p5,p6,p7,absentSizeLog] using steps
  exact ⟨_,.block path (absentSizeScope e),h.frame.sameMem rfl,h.live,p8,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩

end Quic.TPRead.X86_64
