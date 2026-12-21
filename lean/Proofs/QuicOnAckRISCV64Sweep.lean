import Proofs.QuicOnAckRISCV64BeforeHistory
import Proofs.QuicOnAckRISCV64HistoryProbeLoop
import Proofs.QuicOnAckRISCV64HistorySites
import Proofs.QuicOnAckRows

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def localSlots (a : Invocation) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) :=
  match z.stamp with
  | none => stageSlots a q k m z.flags
  | some w => (112,w)::stageSlots a q k m z.flags

structure Sweep (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (s : RAMMachine) (i : Nat) (origin : RAMMachine := a.initial) : Prop where
  active : Active (origin := origin) l a q s i
  bank : Installed .linuxRV a.b u (bytes a s) (localSlots a q k m z)
  batch : HasWord s 23 z.flags
  selected : HasWord s 24 (k.ptr a.b)

variable {u : Bytes} {z : Evidence} {i : Nat} {v n : Address}

theorem Staged.sweep {f : Address} (h : Staged l a q k m u f s i) :
    Sweep l a q k m u ⟨f,none⟩ s i :=
  ⟨h.active,h.bank,h.batch,h.ptr⟩

structure Walking (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (s : RAMMachine) (i : Nat) : Prop where
  sweep : Sweep l a q k m u z s i
  ptr : HasWord s 5 v
  left : HasWord s 6 n

end Quic.OnAck.RISCV64
