import Expected.QuicOnLossTimerTrim
import Expected.QuicOnLossTimerARM64TidyEnv
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

open Quic.RingTidy.ARM64 (TraceEvent Fetched program)

abbrev TidyLog := List Quic.RingTidy.ARM64.TraceEvent

def tidyReturn (base ret : Address) (es : TidyLog) (s t : State) :=
  Fetched (Quic.RingTidy.ARM64.program base) es s t ∧ t.pc = ret ∧ ∀ e ∈ es, e.1 ≠ ret

def tidyRaw (base ret : Address) (s t : State) :=
  ∃ es, tidyReturn base ret es s t

def tidyTrace (b : Buffers) (r : DetectLoss.Registered.Ring) (n : Nat) (m : Bytes) (_p : Profile) : TidyLog :=
  let base := b.child .tidy
  let ptr := b.connection + 2200
  let atPC := RingTidy.ARM64.atSite base
  [(base, some (ptr, 8), none), (base + 4, some (ptr + 8, 8), none),
   (base + 8, some (ptr + 16, 8), none)] ++
  (RingTidy.ARM64.scanTrace base (infoWord b r) (recordLive b r m) r.capacity r.head n ++
   [(atPC 14, none, some (ptr + 8, 8)), (atPC 15, none, some (ptr + 16, 8)),
    (atPC 16, none, none), (atPC 17, none, none)])

end Quic.OnLossTimer.ARM64
