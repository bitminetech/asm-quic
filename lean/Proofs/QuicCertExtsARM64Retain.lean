import Proofs.QuicCertExtsARM64Return
import Proofs.QuicCertExtsWorkspace
import Expected.QuicCertExtsARM64Machine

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

theorem protectedSaves (e : Loaded load a) :
    Protects os.profile (buffers a) (saveBase (buffers a)) (saved a) := by
  intro j hj
  rw [save_address e j hj]
  right
  have high := e.geometry.below
  have top := e.geometry.fp_nat
  unfold writable at high
  rw [saveBase,frame_eq _ os]
  unfold buffers
  cases os <;>
    simp [Buffers.stage,Buffers.fp,writable,Registered.frame,Profile.stack,Quic.DerNext.ARM64.OS.profile,
      BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at high top ⊢ <;> omega

abbrev Bank (a : Invocation os) (m : Bytes) :=
  Retained os.profile (buffers a) (saveBase (buffers a)) (saved a) (original a) m

theorem bank_update (e : Loaded load a) {m q : Bytes} (h : Bank a m)
    (delta : LocalChange os.profile (buffers a) m q) : Bank a q :=
  h.update e.geometry (protectedSaves e) delta

end Quic.CertExts.ARM64
