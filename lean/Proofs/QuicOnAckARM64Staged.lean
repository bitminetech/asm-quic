import Proofs.QuicOnAckARM64MaximumTests
import Proofs.QuicOnAckMark

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}


def stageSlots (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes)
    (flags : Address) : List (Nat × Address) :=
  frozen a q m

structure Staged (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (f : Address) (s : Arm64.State) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b u (bytes s.mem) (stageSlots a q k m f)
  batch : reg s 25 = f
  ptr : reg s 26 = (k.ptr a.b)
  high : reg s 9 = (largest a.b m)

theorem Comparing.stage {i : Nat} (h : Comparing a q k m s i) :
    Staged a q k m m 0 s i := by
  exact ⟨h.active,h.bank,h.batch,h.ptr,h.high⟩

end Quic.OnAck.ARM64
