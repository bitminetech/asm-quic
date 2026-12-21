import Proofs.QuicOnAckRISCV64Compare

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


structure Comparing (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m : Bytes)
    (s : RAMMachine) (i : Nat) : Prop where
  active : Active l a q s i
  bank : Installed .linuxRV a.b m (bytes a s) (frozen a q m)
  batch : HasWord s 23 0
  ptr : HasWord s 24 (k.ptr a.b)
  high : HasWord s 5 (largest a.b m)
  old : HasWord s 6 (prior a.b m k)

end Quic.OnAck.RISCV64
