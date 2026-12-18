import Proofs.QuicRecordSentARM64PackSlot

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem lenPos (b : Buffers) (os : OS) :
    frameBase b + 72 = b.length os.profile := by
  rw [Geometry.length_eq]
  cases os <;> rfl

theorem lengthSpill (e : Loaded load a) {m : Bytes}
    (spill : Spill (saveBase (buffers a)) (saved a) m) (v : Address) :
    Spill (saveBase (buffers a)) (saved a) (written m (a.b.length os.profile) v) := by
  apply spill.keep
  intro j hj
  apply wordPreserved
  rw [save_address e j hj]
  have loc := e.geometry.length.2.1
  change j < 8 at hj
  rw [show saveBase (buffers a) = a.b.fp os.profile by cases os <;> rfl]
  rw [show Geometry.lengthAt os.profile = 72 by cases os <;> rfl] at loc
  omega

theorem lengthEffects (e : Loaded load a) {m n o : Bytes}
    (v : View a.b m o) (sp : Spill (saveBase (buffers a)) (saved a) m)
    {w} (store : n = written m (a.b.length os.profile) w) :
    View a.b n o ∧ Spill (saveBase (buffers a)) (saved a) n ∧
    wordAt n (a.b.length os.profile) = w := by
  subst n
  exact ⟨v.stack e.geometry (Geometry.inStack e.geometry.length.1) w,lengthSpill e sp w,wordWritten _ _ _⟩

end Quic.RecordSent.ARM64
