import Proofs.QuicOnLossTimerARM64SpaceStart
import Proofs.QuicOnLossTimerWindow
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

theorem SpaceStart.image (h : SpaceStart a k x s) (e : Loaded load a) :
    readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
  exact (h.framed.text e).linked

theorem SpaceStart.linked (h : SpaceStart a k x s) (e : Loaded load a) :
    Space.Registered.LinkedCall os.profile (a.calls k.index)
      s.mem.read8
      (fun v n => s.mem.canExec v n = true)
      (a.b.pnOutput os.profile) := by
  apply e.bound.space_linked e.geometry k (h.image e)
  rw [MemoryFrame.executable h.framed]
  exact e.executable _ _ (e.bound.window e.geometry k)

theorem SpaceStart.child (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    Space.ARM64.HasImage (a.b.child .space) s.mem := by
  apply z.image
  · intro v hv
    apply MemoryFrame.outside h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv
  · exact MemoryFrame.perm h.framed

end Quic.OnLossTimer.ARM64
