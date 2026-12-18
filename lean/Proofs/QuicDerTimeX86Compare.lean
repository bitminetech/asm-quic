import Proofs.QuicDerTimeX86Finish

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

structure FieldsAt (a : Invocation os) (s : Cpu) (n off : Nat) : Prop where
  live : Live a s off
  data : Parsed os.profile a.b a.input n 6 (bytes s.mem)

variable {n off : Nat}

theorem fieldPlace (a : Invocation os) (i : Nat) :
    a.b.field os.profile i = frameBase a.b + BitVec.ofNat 64 (16 + i*8) := by
  rw [Buffers.field,stageBase]

theorem FieldsAt.read (c : FieldsAt a s n off) (e : Loaded load a) (i : Nat) (lt : i < 6) :
    s.mem.readSize .q (a.b.field os.profile i) = value a.input n i :=
  (read_word _ _ (subvalid e.geometry.stack (e.geometry.fieldInside lt))).trans (c.data i lt)

end Quic.DerTime.X86_64
