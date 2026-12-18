import Proofs.QuicDerTimeARM64DayTests
import Proofs.QuicDerTimeARM64ClockTests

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

open EthLib.Networking.Libp2p.Tls

theorem ordinary (y : Nat) (m : Address) (lo : 1 ≤ m.toNat)
    (hi : m.toNat ≤ 12) (ne : m ≠ 2#64) :
    ((m ^^^ (m >>> 3)) &&& 1#64) + 30 =
      BitVec.ofNat 64 (monthDays y m.toNat) := by
  have cases : m = 1#64 ∨ m = 3#64 ∨ m = 4#64 ∨ m = 5#64 ∨ m = 6#64 ∨ m = 7#64 ∨ m = 8#64 ∨ m = 9#64 ∨ m = 10#64 ∨ m = 11#64 ∨ m = 12#64 := by bv_omega
  rw [nonFeb y _ lo hi (by bv_omega)]
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.DerTime.ARM64
