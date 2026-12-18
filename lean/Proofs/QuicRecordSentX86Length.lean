import Proofs.QuicRecordSentX86PackSlot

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

theorem lenPos (b : Buffers) (os : OS) :
    frameBase b + 16 = b.length os.profile := by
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

  have slot := e.geometry.slot (n := 8) (d := 40)
    (show saveBase (buffers a) = a.b.fp os.profile + BitVec.ofNat 64 40 by
      cases os <;> rfl) (by cases os <;> decide) (by decide) (by decide)
  have pos := slot.2.1
  rw [show Geometry.lengthAt os.profile = 16 by cases os <;> rfl] at loc
  omega

theorem lengthEffects (e : Loaded load a) {m n o : Bytes}
    (v : View a.b m o) (sp : Spill (saveBase (buffers a)) (saved a) m)
    {w} (store : n = written m (a.b.length os.profile) w) :
    View a.b n o ∧ Spill (saveBase (buffers a)) (saved a) n ∧
    wordAt n (a.b.length os.profile) = w := by
  subst n
  exact ⟨v.stack e.geometry (Geometry.inStack e.geometry.length.1) w,lengthSpill e sp w,wordWritten _ _ _⟩

end Quic.RecordSent.X86_64
