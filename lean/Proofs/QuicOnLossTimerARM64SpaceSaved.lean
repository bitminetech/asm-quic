import Proofs.QuicOnLossTimerARM64SpaceEvidence
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def Saved (a : Invocation os) (m : Bytes) := Spill (saveBase a.b) (saved a) m

def Local (a : Invocation os) (v : Address) :=
  (frameBase a.b).toNat+96 ≤ v.toNat

theorem localInput (e : Loaded load a) : Local a (a.b.pnInput os.profile) := by
  unfold Local
  rw [frame_eq _ os,e.geometry.pn_input_nat,show workOffset os.profile = 96 by cases os <;> rfl]
  omega

theorem localOutput (e : Loaded load a) : Local a (a.b.pnOutput os.profile) := by
  unfold Local
  rw [frame_eq _ os,e.geometry.pn_output_nat,show workOffset os.profile = 96 by cases os <;> rfl]
  omega

theorem Saved.store {m : Bytes} (h : Saved a m) (e : Loaded load a)
    {v : Address} (allowed : Local a v) (w : Address) : Saved a (written m v w) := by
  apply Spill.keep h
  intro i hi
  apply wordPreserved
  rw [save_address e i hi]
  unfold saveBase buffers
  unfold Local at allowed
  change i < 8 at hi
  omega

theorem SpaceEvidence.write (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) (a.b.pnOutput os.profile) (Space.Registered.result x) := by
  exact store_at e h.framed (.inr e.geometry.pnOutput.write) ev.mem

theorem SpaceEvidence.restore (ev : SpaceEvidence a k x s t) (e : Loaded load a)
    (h : SpaceStart a k x s) (bank : Saved a (bytes s.mem))
    (view : View a.b (bytes s.mem) (original a)) :
    Framed a t ∧ Saved a (bytes t.mem) ∧ View a.b (bytes t.mem) (original a) ∧
      wordAt (bytes t.mem) (a.b.pnOutput os.profile) = Space.Registered.result x := by
  obtain ⟨f,eq⟩ := ev.write e h
  rw [eq]
  exact ⟨f,bank.store e (localOutput e) _,view.stack e.geometry e.geometry.pnOutput.read _,wordWritten _ _ _⟩

end Quic.OnLossTimer.ARM64
