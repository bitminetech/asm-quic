import Expected.QuicOnLossTimerTrim
import Expected.QuicOnLossTimerX86TidyEnv
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

open Quic.RingTidy.X86_64 (TraceEvent Fetched)

abbrev TidyLog := List Quic.RingTidy.X86_64.TraceEvent

def tidyReturn (base ret : Address) (es : TidyLog) (s t : Cpu) :=
  Fetched base es s t ∧ t.rip = ret ∧ ∀ e ∈ es, e.1 ≠ ret

def tidyRaw (base ret : Address) (s t : Cpu) :=
  ∃ es, tidyReturn base ret es s t

def tidyTrace (b : Buffers) (r : DetectLoss.Registered.Ring) (n : Nat) (m : Bytes) (p : Profile) : TidyLog :=
  let base := b.child .tidy
  let ptr := b.connection + 2200
  [(base, 3, some (ptr, 8), none), (base + 3, 4, some (ptr + 8, 8), none),
   (base + 7, 4, some (ptr + 16, 8), none)] ++
  (RingTidy.X86_64.scanTrace base (infoWord b r) (recordLive b r m) r.capacity r.head n ++
   [(base + 55, 4, none, some (ptr + 8, 8)), (base + 59, 4, none, some (ptr + 16, 8)),
    (base + 63, 2, none, none), (base + 65, 1, some (b.childSP p, 8), none)])

end Quic.OnLossTimer.X86_64
