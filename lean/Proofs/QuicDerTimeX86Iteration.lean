import Proofs.QuicDerTimeX86Resumed
import Proofs.QuicDerTimeIteration

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

structure Cursor (a : Invocation os) (s : Cpu) (n i : Nat) : Prop where
  pos : s.regs.rbx = position a.b n i
  width : s.regs.rbp = BitVec.ofNat 64 (count n i)
  ptr : s.regs.r12 = a.b.field os.profile i
  tag : s.regs.r13 = BitVec.ofNat 64 a.input.tag.toNat
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

structure Iteration (a : Invocation os) (s : Cpu) (n i off : Nat) : Prop where
  cursor : Cursor a s n i
  bank : Bank a (bytes s.mem)
  parsed : Parsed os.profile a.b a.input n i (bytes s.mem)
  atPC : At a s off
  stack : s.regs.rsp = frameBase a.b

theorem Cursor.resume {n i : Nat} (h : Cursor a s n i) (r : Resumed a s t n i) :
    Cursor a t n i := by
  constructor
  · exact (r.kept.1 .rbx (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.pos
  · exact (r.kept.1 .rbp (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.width
  · exact (r.kept.1 .r12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ptr
  · exact (r.kept.1 .r13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.tag
  · refine Eq.trans ?_ h.ambient
    have restored := congrArg Quic.HeapFree.X86_64.ambient r.kept.2.2.2
    unfold Quic.HeapFree.X86_64.ambient at *
    rw [r.kept.2.1]
    exact restored

end Quic.DerTime.X86_64
