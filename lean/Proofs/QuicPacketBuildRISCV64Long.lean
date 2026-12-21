import Proofs.QuicPacketBuildRISCV64Source

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def longLog (b : Buffers) :=
  destLog b ++ sourceLog b

theorem longScope (e : Loaded l a) : Scoped .linuxRV a.b (longLog a.b) :=
  (destScope e).append (sourceScope e)

theorem longCost {b : Buffers} (g : Geometry .linuxRV b) : (longLog b).length ≤ 217 := by
  rw [longLog,List.length_append]
  have := destCost g
  have := sourceCost b
  omega

theorem longPath (e : Loaded l a) (c : HeaderStart a l s 100) (long : a.b.space ≠ 2) :
    ∃ t, Path engine .linuxRV a.b (longLog a.b) s t ∧ LongHead l a t := by
  obtain ⟨u,head,step⟩ := destPath e c long
  obtain ⟨t,tail,result⟩ := sourcePath e step
  exact ⟨t,head.append tail,result⟩

end Quic.PacketBuild.RISCV64
