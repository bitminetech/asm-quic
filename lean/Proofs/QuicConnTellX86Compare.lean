import Proofs.QuicConnTellFields
import Proofs.QuicConnTellX86Setup
import Proofs.QuicConnTellX86WalkerSites
import Proofs.QuicConnTellX86EndingSites

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

open Quic.StreamFree.Registered (wordAt)

theorem unsignedBelow (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  change (Flags.sub .q x y f).cf = _
  simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]


theorem sameValue (x y : Val) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq]
  bv_omega

theorem testBit (v : Val) (u : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q v u f) = decide (v = 0) := by
  have mask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,mask]
  try exact Bool.eq_iff_iff.mpr (by simp)

end Quic.ConnTell.X86_64
