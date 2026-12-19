import Proofs.QuicPTOPeriodUncappedARM64Baseline
import Proofs.QuicOnLossTimerARM64SpaceChild
import Expected.QuicOnLossTimerARM64PeriodEnv
import Proofs.QuicOnLossTimerPeriodGeometry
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

variable {x : Address}

structure PeriodStart (a : Invocation os) (x : Address) (s : State) : Prop where
  framed : Framed a s
  pc : s.pc = a.b.child .period
  link : PTOPeriodUncapped.ARM64.ptr s 30 = a.b.resume os.profile 5
  sp : s.sp = a.b.fp os.profile
  running : s.status = .Running
  conn : PTOPeriodUncapped.ARM64.ptr s 0 = a.b.connection
  arg : PTOPeriodUncapped.ARM64.ptr s 1 = a.b.work os.profile
  out : PTOPeriodUncapped.ARM64.ptr s 2 = a.b.work os.profile + 8
  index : s.mem.read64 (a.b.work os.profile) = x

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

theorem PeriodStart.image (h : PeriodStart a x s) (e : Loaded load a) :
    readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
  exact (h.framed.text e).linked

theorem PeriodStart.child (h : PeriodStart a x s) (e : Loaded load a) (z : PeriodEnv a) :
    PTOPeriodUncapped.ARM64.HasImage (a.b.child .period) s.mem := by
  apply z.image
  · intro v hv
    apply MemoryFrame.outside h.framed
    rintro (state|scratch)
    · exact z.state v state hv
    · exact z.stack v (submem (Geometry.scratchStack _ _) scratch) hv
  · exact MemoryFrame.perm h.framed


theorem period_profile (os : OS) : periodProfile os.profile = (periodOS os).profile := by
  cases os <;> rfl

theorem period_equal (os : OS) :
    Equal (PTOPeriodUncapped.Registered.requirements (periodOS os).profile
      (PTOPeriodUncapped.ARM64.model (periodOS os))) := by
  cases os with
  | linux => exact PTOPeriodUncapped.ARM64.linux_baseline_equal
  | macos => exact PTOPeriodUncapped.ARM64.macos_baseline_equal
  | windows => exact PTOPeriodUncapped.ARM64.windows_baseline_equal

end Quic.OnLossTimer.ARM64
