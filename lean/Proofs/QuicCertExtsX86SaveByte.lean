import Proofs.QuicCertExtsPolicyBuffer
import Proofs.QuicCertExtsX86Memo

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



variable {d : Target} {i start : Nat} {critical : Bool}

theorem saveByte (e : Loaded load a) {v : Address} {x : UInt8}
    (cell : inside (a.b.scratch os.profile) v 1) (f : Framed a s)
    (store : t.mem = s.mem.writeSize .b v (x.toBitVec.setWidth 64)) :
    Framed a t ∧ bytes t.mem = putOctet (bytes s.mem) v x := by
  have ok := e.geometry.write_byte (.inr cell) (i := 0) (by decide)
  rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at ok
  constructor
  · apply f.extend
    rw [store]
    intro q out
    exact Quic.HeapAlloc.X86_64.writeN_other s.mem v q (x.toBitVec.setWidth 64) 1
      (fun j hj h => out (h ▸ e.geometry.write_byte (.inr cell) hj))
  · rw [store]
    funext j
    have eq := Quic.HeapAlloc.X86_64.writeN_bytes s.mem v.toNat (x.toBitVec.setWidth 64) 1
      (by decide) (subvalid e.geometry.scratch cell) j
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
    refine eq.trans ?_
    split
    · next hit =>
        have same : j = v.toNat := by omega
        rw [same,putOctet.eq];simp
    · next outside => rw [putOctet.ne _ _ _ (by omega)];rfl

end Quic.CertExts.X86_64
