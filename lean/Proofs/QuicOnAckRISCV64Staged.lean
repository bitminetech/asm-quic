import Proofs.QuicOnAckRISCV64MaximumTests
import Proofs.QuicOnAckMark
import Proofs.QuicOnAckRISCV64Or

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


def stageSlots (a : Invocation) (q : Request) (k : SpaceID) (m : Bytes)
    (flags : Address) : List (Nat × Address) :=
  frozen a q m

structure Staged (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (f : Address) (s : RAMMachine) (i : Nat) : Prop where
  active : Active l a q s i
  bank : Installed .linuxRV a.b u (bytes a s) (stageSlots a q k m f)
  batch : HasWord s 23 f
  ptr : HasWord s 24 (k.ptr a.b)
  high : HasWord s 5 (largest a.b m)

theorem Comparing.stage {i : Nat} (h : Comparing l a q k m s i) :
    Staged l a q k m m 0 s i := by
  exact ⟨h.active,h.bank,h.batch,h.ptr,h.high⟩

end Quic.OnAck.RISCV64
