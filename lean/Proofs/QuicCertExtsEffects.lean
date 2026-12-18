import Proofs.QuicCertExtsWorkspace
import Proofs.QuicCertExtsGrants

namespace Quic.CertExts.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)
variable {p : Profile} {b : Buffers} {m : Bytes}

abbrev Fields := Option (Address × Address × Address)

def derEffect (p : Profile) (b : Buffers) (m : Bytes) : Fields → Bytes
  | none => m
  | some (tag,start,stop) =>
    written (written (written m (b.slot p 16) tag) (b.slot p 24) start) (b.slot p 32) stop

theorem derChanges (g : Geometry p b) (m : Bytes) (r : Fields) :
    Work p b m (derEffect p b m r) := by
  cases r with
  | none => exact ChangedWithin.refl _ _ _
  | some f =>
    obtain ⟨tag,start,stop⟩ := f
    have one (q : Bytes) (off : Nat) (hi : off ≤ 32) (v : Address) :
        Work p b q (written q (b.slot p off) v) := by
      apply ChangedWithin.store
      · rw [g.stageOffset (by omega)]
        unfold workStart
        omega
      · rw [g.stageOffset (by omega)]
        omega
    exact ChangedWithin.chain (one m 16 (by decide) tag)
      (ChangedWithin.chain (one _ 24 (by decide) start) (one _ 32 (by decide) stop))

theorem policyChanges (g : Geometry p b) (m : Bytes) (v : Address) :
    LocalChange p b m (written m (b.slot p 80) v) := by
  apply ChangedWithin.store
  · rw [g.stageOffset (by decide)]
    unfold workStart
    omega
  · rw [g.stageOffset (by decide)]
    omega

theorem Buffers.slotAdd (b : Buffers) (p : Profile) (k n : Nat) :
    DerNext.address (b.slot p k) n = b.slot p (k+n) := by
  simp only [Buffers.slot,DerNext.address,BitVec.add_assoc,BitVec.ofNat_add]

end Quic.CertExts.Registered
