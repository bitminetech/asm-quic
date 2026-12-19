import Proofs.QuicTPReadX86IntegerErrorSites
import Proofs.QuicTPReadInteger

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

variable {q : Pending} {key : Nat}

def integerStatusLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+590,5,[(.read,b.fp p+64,8)]⟩,
   ⟨b.entry+595,5,[(.read,b.fp p+72,8)]⟩,
   ⟨b.entry+600,3,[]⟩,
   ⟨b.entry+603,2,[]⟩]

theorem integerStatusScope (e : Loaded l a) : Scoped os.profile a.b (integerStatusLog os.profile a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 590)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.fp os.profile+64,8))
      (show reads os.profile a.b (a.b.fp os.profile+64) 8 from
        .inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (e.geometry.frameWord (w := 8) (off := 64) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 595)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.fp os.profile+72,8))
      (show reads os.profile a.b (a.b.fp os.profile+72) 8 from
        .inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (e.geometry.frameWord (w := 8) (off := 72) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 600)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 603)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem integerStatus (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 590 cur wire q) (status : s.regs.rax = 2)
    (args : IntegerArgs a s key last) :
    ∃ t, Route engine os.profile a.b c ((integerStatusLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 620 cur wire q ∧ IntegerArgs a t key last := by
  have r0 := integerErrorStep0 (s := s) e h.frame h.live h.pc
  let u1 := integerError0 s
  have p1 : u1.rip = a.b.entry + 595 := by
    change s.rip + 5 = _
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have r1 := integerErrorStep1 (s := u1) e (h.frame.sameMem rfl) h.live p1
  let u2 := integerError1 u1
  have p2 : u2.rip = a.b.entry + 600 := by
    change u1.rip + 5 = _
    rw [p1];simp only [BitVec.add_assoc];rfl
  have r2 := integerErrorStep2 (s := u2) e (h.frame.sameMem rfl) h.live p2
  let u3 := integerError2 u2
  have p3 : u3.rip = a.b.entry + 603 := by
    change u2.rip + 3 = _
    rw [p2];simp only [BitVec.add_assoc];rfl
  have take3 : Cc.ne.eval u3.flags = true := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax u2.undefBit.1 u2.flags) = _
    rw [status]
    rfl
  have r3 := integerErrorStep3 (s := u3) e (h.frame.sameMem rfl) h.live p3 take3
  let u4 := integerError3 u3
  have p4 : u4.rip = a.b.entry + 620 := by
    change u3.rip + 2 + 15 = _
    rw [p3];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (integerStatusLog os.profile a.b) s u4 := by
    have steps := r0.append (r1.append (r2.append r3))
    have sp : u1.regs.rsp = a.b.fp os.profile := h.sp
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,p1,p2,p3,sp,h.sp,integerStatusLog] using steps
  exact ⟨_,.block path (integerStatusScope e),⟨h.frame.sameMem rfl,h.live,p4,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩⟩

def zeroIntegerLog (b : Buffers) : List Event :=
  [⟨b.entry+620,2,[]⟩,
   ⟨b.entry+622,2,[]⟩]

theorem zeroIntegerScope (e : Loaded l a) : Scoped os.profile a.b (zeroIntegerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 620)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 622)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem zeroInteger (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 620 cur wire q) (args : IntegerArgs a s key last) :
    ∃ t, Route engine os.profile a.b c ((zeroIntegerLog a.b).map Observation.step) s t ∧
      LoopAt a t 624 cur wire q ∧ IntegerArgs a t key last ∧
      t.regs.rax = 0 ∧ t.regs.rdx = 0 := by
  let u4 := s
  have p4 : u4.rip = a.b.entry + 620 := h.pc
  have r4 := integerErrorStep4 (s := u4) e (h.frame.sameMem rfl) h.live p4
  let u5 := integerError4 u4
  have p5 : u5.rip = a.b.entry + 622 := by
    change u4.rip + 2 = _
    rw [p4];simp only [BitVec.add_assoc];rfl
  have r5 := integerErrorStep5 (s := u5) e (h.frame.sameMem rfl) h.live p5
  let u6 := integerError5 u5
  have p6 : u6.rip = a.b.entry + 624 := by
    change u5.rip + 2 = _
    rw [p5];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (zeroIntegerLog a.b) s u6 := by
    simpa [observe,p4,p5,zeroIntegerLog] using r4.append r5
  exact ⟨_,.block path (zeroIntegerScope e),
    ⟨h.frame.sameMem rfl,h.live,p6,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,
    ⟨args.tag,args.finish⟩,rfl,rfl⟩

end Quic.TPRead.X86_64
