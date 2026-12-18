import Proofs.QuicRecordSentX86RecordEntry
import Proofs.QuicRecordSentRecordDispatch

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem locatorSpill (e : Loaded load a) {m : Bytes}
    (spill : Spill (saveBase (buffers a)) (saved a) m) (v : Address) :
    Spill (saveBase (buffers a)) (saved a) (written m (a.b.locator os.profile) v) := by
  apply spill.keep
  intro j hj
  apply wordPreserved
  rw [save_address e j hj]
  have loc := e.geometry.locator.2.1

  have slot := e.geometry.slot (n := 8) (d := 40)
    (show saveBase (buffers a) = a.b.fp os.profile + BitVec.ofNat 64 40 by
      cases os <;> rfl) (by cases os <;> decide) (by decide) (by decide)
  have pos := slot.2.1
  rw [show locatorAt os.profile = 8 by cases os <;> rfl] at loc
  omega

theorem locatorEffects (e : Loaded load a) {m n o : Bytes}
    (v : View a.b m o) (sp : Spill (saveBase (buffers a)) (saved a) m)
    {w} (store : n = written m (a.b.locator os.profile) w) :
    View a.b n o ∧ Spill (saveBase (buffers a)) (saved a) n ∧
    wordAt n (a.b.locator os.profile) = w := by
  subst n
  exact ⟨v.stack e.geometry e.geometry.resultSlot w,locatorSpill e sp w,wordWritten _ _ _⟩

end Quic.RecordSent.X86_64
