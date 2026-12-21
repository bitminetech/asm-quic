import Proofs.QuicOnAckARM64BeforeHistory
import Proofs.QuicOnAckARM64HistoryProbeLoop
import Proofs.QuicOnAckARM64HistorySites
import Proofs.QuicOnAckRows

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

def localSlots (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) :=
  match z.stamp with
  | none => stageSlots a q k m z.flags
  | some w => (0,w)::stageSlots a q k m z.flags

structure Sweep (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (s : Arm64.State) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b u (bytes s.mem) (localSlots a q k m z)
  batch : reg s 25 = z.flags
  selected : reg s 26 = k.ptr a.b

variable {u : Bytes} {z : Evidence} {i : Nat} {v n : Address}

theorem Staged.sweep {f : Address} (h : Staged a q k m u f s i) :
    Sweep a q k m u ⟨f,none⟩ s i :=
  ⟨h.active,h.bank,h.batch,h.ptr⟩

structure Walking (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (s : Arm64.State) (i : Nat) : Prop where
  sweep : Sweep a q k m u z s i
  ptr : reg s 9 = v
  left : reg s 10 = n

end Quic.OnAck.ARM64
