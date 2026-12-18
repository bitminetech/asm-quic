import Proofs.QuicSegmentAddX86Begin


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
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

theorem unsignedGE (a b : Address) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem unsignedHi (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have h := different a b f
  have k := unsignedGE a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (!((Flags.sub .q a b f).cf)) = _ at k
  change ((!((Flags.sub .q a b f).cf)) && (!((Flags.sub .q a b f).zf))) = _
  rw [h,k]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,←BitVec.toNat_inj]
  omega

theorem testZero (v : Address) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q v u f) = decide (v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]

theorem canonicalSite (e : Loaded load a) (off : Nat) (lt : off < 276) :
    canonical (a.b.entry + BitVec.ofNat 64 off) = true := by
  exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,
    e.geometry.site (by rw [size];exact lt)⟩).2


theorem unsignedLT (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

structure Linked (a : Invocation os) (s : Cpu) (m : Bytes)
    (pos anchor node off : Nat) : Prop where
  iter : Iteration a s off m pos anchor
  successor : s.regs.rcx = BitVec.ofNat 64 node
  savedNode : wordAt (bytes s.mem) (frameBase a.b + 16) = BitVec.ofNat 64 node

structure Inspect (a : Invocation os) (s : Cpu) (m : Bytes)
    (pos anchor node off : Nat) : Prop where
  link : Linked a s m pos anchor node off
  addr : s.regs.rax = a.b.state + BitVec.ofNat 64 (node)
  low : s.regs.rdx = BitVec.ofNat 64 (left a.x.arena node)
  high : s.regs.r8 = BitVec.ofNat 64 (right a.x.arena node)

end Quic.SegmentAdd.X86_64
