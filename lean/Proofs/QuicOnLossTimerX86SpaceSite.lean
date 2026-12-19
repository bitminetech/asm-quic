import Proofs.QuicOnLossTimerX86SpaceStart
import Proofs.QuicOnLossTimerWindow
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

theorem SpaceStart.image (h : SpaceStart a k x s) (e : Loaded load a) :
    readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
  have im := (h.framed.text e).wrapper
  cases os <;> exact im

theorem SpaceStart.linked (h : SpaceStart a k x s) (e : Loaded load a) :
    Space.Registered.LinkedCall os.profile (a.calls k.index)
      s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
      (a.b.pnOutput os.profile) := by
  apply e.bound.space_linked e.geometry k (h.image e)
  intro i hi
  exact (e.executable _ (offset_in e.geometry.code (e.bound.window e.geometry k) hi)).1

theorem SpaceStart.child (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    Space.X86_64.memoryImage (a.b.child .space) s.mem = Space.Registered.image os.profile := by
  apply z.image
  · intro v hv
    apply h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv

end Quic.OnLossTimer.X86_64
