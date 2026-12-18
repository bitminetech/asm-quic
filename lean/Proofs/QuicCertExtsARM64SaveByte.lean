import Proofs.QuicCertExtsPolicyBuffer
import Proofs.QuicCertExtsARM64Memo

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}

theorem saveByte (e : Loaded load a) {v : Address} {x : UInt8}
    (cell : inside (a.b.scratch os.profile) v 1) (f : Framed a s)
    (store : t.mem = s.mem.write8 v x.toBitVec) :
    Framed a t ∧ bytes t.mem = putOctet (bytes s.mem) v x := by
  have ok := e.geometry.write_byte (.inr cell) (i := 0) (by decide)
  rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at ok
  constructor
  · apply f.extend
    rw [store]
    exact frameByte _ _ _ ok
  · rw [store]
    funext j
    by_cases same : j = v.toNat
    · subst j
      rw [putOctet.eq,bytes_address]
      simp [Memory.read8,Memory.write8]
    · rw [putOctet.ne _ _ _ same]
      unfold bytes Quic.HeapFree.ARM64.bytes
      split
      · next small =>
          have ne : BitVec.ofNat 64 j ≠ v := by
            intro eq
            exact same (by rw [←eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small])
          simp [Memory.read8,Memory.write8,ne]
      · rfl

end Quic.CertExts.ARM64
