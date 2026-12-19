import Proofs.QuicAckFrameDelay
import Proofs.QuicAckFrameX86Accum

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

variable {bs : List UInt8}

theorem cmpNE (a b : Address) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = decide (a.toNat ≠ b.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, ← BitVec.toNat_inj]
  bv_omega

theorem cmpA (a b : Address) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  change (!(Cc.eval .b (Flags.sub .q a b f)) && Cc.eval .ne (Flags.sub .q a b f)) = _
  rw [cmpB, cmpNE]
  by_cases h : b.toNat < a.toNat
  · simp [h, show ¬a.toNat < b.toNat from by omega, show a.toNat ≠ b.toNat from by omega]
  · by_cases h' : a.toNat < b.toNat
    · simp [h, h']
    · simp [h, h', show a.toNat = b.toNat from by omega]

theorem cmpBE (a b : Address) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  have eq : Cc.eval .be (Flags.sub .q a b f) = !Cc.eval .a (Flags.sub .q a b f) := by simp [Cc.eval]
  rw [eq,cmpA]
  apply Bool.eq_iff_iff.mpr
  simp

theorem Accum.same (q : Accum a x i n bs s) (mem : t.mem = s.mem)

    (sp : t.regs.rsp = s.regs.rsp)
    (r12 : t.regs.r12 = s.regs.r12) (rbp : t.regs.rbp = s.regs.rbp)
    (r13 : t.regs.r13 = s.regs.r13) (r14 : t.regs.r14 = s.regs.r14) (r15 : t.regs.r15 = s.regs.r15)
    (ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s)
    (slot : t.regs.rbx = s.regs.rbx) (next : t.regs.rax = s.regs.rax) :
    Accum a x i n bs t := by
  refine ⟨⟨⟨?_,sp.trans q.cursor.sp,r12.trans q.cursor.state,rbp.trans q.cursor.request,
    r13.trans q.cursor.answer,ambient.trans q.cursor.ambient,r14.trans q.cursor.r14,r15.trans q.cursor.r15⟩,
    slot.trans q.cursor.slot,?_⟩,?_,next.trans q.next⟩
  · rw [mem];exact q.cursor.saved
  · rw [mem];exact q.cursor.left
  · rw [mem];exact q.pkt

end Quic.AckFrame.X86_64
