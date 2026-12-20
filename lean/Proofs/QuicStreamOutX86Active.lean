import Proofs.QuicStreamOutGuard
import Proofs.QuicStreamOutX86GuardSites

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s t : Cpu}
variable {i j n : Nat}

structure Active (a : Invocation os) (t : Cpu) (i n : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  stream : t.regs.rbp = a.b.stream
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.atByte n
  limit : t.regs.r13 = a.b.limit
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem Primed.active (h : Primed a s) : Active a s 118 0 := by
  refine ⟨h.frame,h.pc,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩
  simpa [Buffers.atByte] using h.cursor

def guardEntry : Control → Nat
  | .reset => 118
  | .stop => 404
  | .credit => 640

def guardExit (c : Control) : Action → Nat
  | .skip => match c with
    | .reset => 404
    | .stop => 640
    | .credit => 893
  | .clear => 885
  | .gate => match c with
    | .reset => 148
    | .stop => 434
    | .credit => 684

def guardWord (b : Buffers) (s : Cpu) :=
  s.mem.readSize .q (b.stream+48)

theorem Primed.flags (e : Loaded l a) (h : Primed a s) :
    guardWord a.b s = a.b.flags.toBitVec := by
  have fit : (a.b.stream+48).toNat+8 ≤ 2^64 :=
    Quic.StreamFree.Registered.subvalid e.geometry.state e.geometry.flagRange.1
  unfold guardWord
  rw [Quic.TPWrite.X86_64.read_word _ _ fit]
  exact h.bank.flags e.geometry e.fields (Quic.TPWrite.X86_64.read_word _ _ fit)

theorem unsignedCarry (x y : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  have cf : (Flags.sub .q x y f).cf = decide (x.toNat < y.toNat) := by
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  simp only [Cc.eval,cf]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h,show ¬ x.toNat < y.toNat by omega]
  · simp [h,show x.toNat < y.toNat by omega]

theorem below (x y : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  have carry := unsignedCarry x y f
  change (!Cc.b.eval (Flags.sub .q x y f)) = _ at carry
  cases eq : Cc.b.eval (Flags.sub .q x y f) <;> rw [eq] at carry <;> simp_all <;> omega

theorem logicZero (x : Val) (bit : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q x bit f) = decide (x = 0) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  apply Bool.eq_iff_iff.mpr
  simp

theorem logicNonzero (x : Val) (bit : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q x bit f) = decide (x ≠ 0) := by
  change (!Cc.e.eval (Flags.logic .q x bit f)) = _
  rw [logicZero]
  simp

end Quic.StreamOut.X86_64
