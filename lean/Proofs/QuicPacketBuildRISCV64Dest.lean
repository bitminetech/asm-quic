import Proofs.QuicPacketBuildRISCV64Fixed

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

structure Destination (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  active : Active l a s 162 a.b.cursor
  sprec : HasWord s 24 a.b.sprec
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a s) (kept a) (longDest a.b (bytes a a.initial))
  dst : HasWord s 10 (a.b.atByte (6+a.b.destinationSize))

def destLog (b : Buffers) :=
  fixedLog b ++ copyLog .long b (destMove b 6)

theorem destScope (e : Loaded l a) : Scoped .linuxRV a.b (destLog a.b) :=
  (fixedScope e).append (copyScope (j := .long) e (e.geometry.destRoom (n := 6) (by decide)))

theorem destCost {b : Buffers} (g : Geometry .linuxRV b) : (destLog b).length ≤ 154 := by
  simp only [destLog,List.length_append]
  have h := copyCost .long b (destMove b 6)
  change _ ≤ 7*b.destinationSize+1 at h
  have : (fixedLog b).length = 12 := rfl
  have := g.cid
  omega

theorem destPath (e : Loaded l a) (c : HeaderStart a l s 100) (long : a.b.space ≠ 2) :
    ∃ t, Path engine .linuxRV a.b (destLog a.b) s t ∧ Destination l a t := by
  obtain ⟨u,setup,ready⟩ := fixedSetup e c long
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready (e.geometry.destRoom (by decide)) rfl
  exact ⟨v,setup.append copy,h,sprec,put,dst⟩

end Quic.PacketBuild.RISCV64
