import Proofs.QuicCertExtsX86ChildMemory
import Expected.QuicCertExtsX86Machine

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def derLog (b : Buffers) (j : Site) (i : Nat) (bs : List UInt8) (os : OS) : Observation :=
  .der (derTrace os (derKey os.profile b j i bs))

structure Resumed (a : Invocation os) (s t : Cpu) (j : Site) (i : Nat) (bs : List UInt8) : Prop where
  frame : Framed a t
  bank : Bank a (bytes t.mem)
  pc : t.rip = a.b.resume os.profile j
  stack : t.regs.rsp = frameBase (buffers a)
  live : t.ms = none
  status : t.regs.rax = (DerNext.results (derKey os.profile a.b j i bs)).1
  kept : Quic.DerNext.X86_64.AlignedFrame s t
  memory : bytes t.mem = derEffect os.profile a.b (bytes s.mem) (DerNext.results (derKey os.profile a.b j i bs)).2

theorem runDer (e : Loaded load a) {j : Site} {i : Nat} {bs : List UInt8}
    (within : Within a.b i bs.length)
    (f : Framed a s) (bank : Bank a (bytes s.mem)) (stage : Staged a s j i bs) :
    ∃ t, Route engine os.profile a.b (children os a.callee) [derLog a.b j i bs os] s t ∧
      Resumed a s t j i bs := by
  obtain ⟨key,loaded⟩ := stagedEntry e within stage
  obtain ⟨t,path,pc,status,live,stack,kept,mem⟩ :=
    applyDer e.link j s stage.pc (by rw [e.link.resume]; exact stage.link) loaded _ key
  rw [e.link.resume] at pc
  obtain ⟨post,bytesEq⟩ := derMemory e f mem
  have sp : t.regs.rsp = frameBase (buffers a) := by
    rw [stack,stage.stack,frame_eq _ os]
    cases os <;> simp [Buffers.childSP,Quic.DerNext.X86_64.OS.profile,Profile.stack,buffers] <;> bv_omega
  refine ⟨t,path,post,?_,pc,sp,live,status,kept,bytesEq⟩
  rw [bytesEq]
  exact bank_update e bank (derChanges e.geometry _ _).localChange

def policyLog (b : Buffers) (bs : List UInt8) (os : OS) : Observation :=
  .policy (Quic.ExtUnderstood.X86_64.trace (policyKey os.profile b bs))

structure PolicyResumed (a : Invocation os) (s t : Cpu) (bs : List UInt8) : Prop where
  frame : Framed a t
  bank : Bank a (bytes t.mem)
  pc : t.rip = a.b.policyResume os.profile
  stack : t.regs.rsp = frameBase (buffers a)
  live : t.ms = none
  status : t.regs.rax = 0
  kept : Quic.ExtUnderstood.X86_64.Frame s t
  memory : bytes t.mem = written (bytes s.mem) (a.b.slot os.profile 80) (ExtUnderstood.reference bs).2

theorem runPolicy (e : Loaded load a) {bs : List UInt8}
    (len : bs.length = 3)
    (f : Framed a s) (bank : Bank a (bytes s.mem)) (stage : PolicyStaged a s bs) :
    ∃ t, Route engine os.profile a.b (children os a.callee) [policyLog a.b bs os] s t ∧
      PolicyResumed a s t bs := by
  obtain ⟨key,loaded⟩ := policyEntry e len stage
  obtain ⟨t,path,pc,status,live,stack,kept,mem⟩ :=
    applyPolicy os a.callee a.b s stage.pc loaded _ key
  have ret : ExtUnderstood.callReturn (policyLoad os a.callee.policy) = a.b.policyResume os.profile := by
    cases os <;> exact e.link.policyReturn
  rw [ret] at pc
  rw [stage.dest] at mem
  obtain ⟨post,bytesEq⟩ := store_at e f (t := t) (w := (ExtUnderstood.reference bs).2)
    (.inr (e.geometry.slotInside (off := 80) (n := 8) (by decide) (by decide)).1) mem
  have sp : t.regs.rsp = frameBase (buffers a) := by
    rw [stack,stage.stack,frame_eq _ os]
    cases os <;> simp [Buffers.childSP,Quic.DerNext.X86_64.OS.profile,Profile.stack,buffers] <;> bv_omega
  refine ⟨t,path,post,?_,pc,sp,live,status,kept,bytesEq⟩
  rw [bytesEq]
  exact bank_update e bank (policyChanges e.geometry _ _)

end Quic.CertExts.X86_64
