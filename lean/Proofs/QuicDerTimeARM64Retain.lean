import Proofs.QuicDerTimeARM64Return
import Proofs.QuicDerTimeWorkspace
import Proofs.QuicDerTimeARM64Stage

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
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
  left
  change j < 12 at hj
  have eq : ((buffers a).stage os.profile).toNat = (frameBase (buffers a)).toNat + 96 := by
    rw [frame_eq _ os]
    have fits : 96+1 ≤ Registered.frame os.profile := by cases os <;> decide
    have off := Quic.HeapAlloc.Registered.offset_nat e.geometry.frameValid (w := 1) fits (by decide)
    cases os <;> exact off
  have sz : Quic.Put24.Contract.Profile.stack os.profile = 0 := by cases os <;> rfl
  rw [workStart,eq,sz,saveBase]
  omega

abbrev Bank (a : Invocation os) (m : Bytes) :=
  Retained os.profile (buffers a) (saveBase (buffers a)) (saved a) (original a) m

theorem bank_update (e : Loaded load a) {m q : Bytes} (h : Bank a m)
    (delta : LocalChange os.profile (buffers a) m q) : Bank a q :=
  h.update e.geometry (protectedSaves e) delta

end Quic.DerTime.ARM64
