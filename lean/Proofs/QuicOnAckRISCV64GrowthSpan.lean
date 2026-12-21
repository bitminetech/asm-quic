import Proofs.QuicOnAckRISCV64AtGrowth

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}

open Quic.Baseline (Region)

theorem GrowthImage.gateSpan (z : GrowthImage a) :
    inside (growthText a.b) (a.b.child .growth) 16 :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (by change 16 ≤ 136;decide) _⟩

theorem GrowthImage.bodySpan (z : GrowthImage a) :
    inside (growthText a.b) (CCAckedRFC.RISCV64.bodyBase (a.b.child .growth)) 120 :=
  inside_offset z.valid (d := 16) (by change 16+120 ≤ 136;decide) (by decide)

end Quic.OnAck.RISCV64
