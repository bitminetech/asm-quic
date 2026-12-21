import Proofs.QuicPacketBuildRISCV64Prologue
import Proofs.QuicPacketBuildRISCV64Exit
import Proofs.QuicPacketBuildRestore
import Expected.QuicPacketBuildRISCV64ABI

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 488
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+488,fetchWidth (address b.entry 488) 488,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+490,fetchWidth (address b.entry 490) 490,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+492,fetchWidth (address b.entry 492) 492,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+494,fetchWidth (address b.entry 494) 494,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+496,fetchWidth (address b.entry 496) 496,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+498,fetchWidth (address b.entry 498) 498,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+500,fetchWidth (address b.entry 500) 500,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+502,fetchWidth (address b.entry 502) 502,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+504,fetchWidth (address b.entry 504) 504,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+506,fetchWidth (address b.entry 506) 506,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+508,fetchWidth (address b.entry 508) 508,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+510,fetchWidth (address b.entry 510) 510,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+512,fetchWidth (address b.entry 512) 512,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+514,fetchWidth (address b.entry 514) 514,[]⟩,
   ⟨b.entry+516,fetchWidth (address b.entry 516) 516,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 488) (d := 0) (by change 488 + _ ≤ 520;have := (fw 488).2;omega) (fw 488).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 490) (d := 8) (by change 490 + _ ≤ 520;have := (fw 490).2;omega) (fw 490).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 492) (d := 16) (by change 492 + _ ≤ 520;have := (fw 492).2;omega) (fw 492).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 494) (d := 24) (by change 494 + _ ≤ 520;have := (fw 494).2;omega) (fw 494).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 496) (d := 32) (by change 496 + _ ≤ 520;have := (fw 496).2;omega) (fw 496).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 498) (d := 40) (by change 498 + _ ≤ 520;have := (fw 498).2;omega) (fw 498).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 500) (d := 48) (by change 500 + _ ≤ 520;have := (fw 500).2;omega) (fw 500).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 502) (d := 56) (by change 502 + _ ≤ 520;have := (fw 502).2;omega) (fw 502).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 504) (d := 64) (by change 504 + _ ≤ 520;have := (fw 504).2;omega) (fw 504).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 506) (d := 72) (by change 506 + _ ≤ 520;have := (fw 506).2;omega) (fw 506).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 508) (d := 80) (by change 508 + _ ≤ 520;have := (fw 508).2;omega) (fw 508).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 510) (d := 88) (by change 510 + _ ≤ 520;have := (fw 510).2;omega) (fw 510).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 512) (d := 96) (by change 512 + _ ≤ 520;have := (fw 512).2;omega) (fw 512).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 514) (by change 514 + _ ≤ 520;have := (fw 514).2;omega) (fw 514).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 516) (by change 516 + _ ≤ 520;have := (fw 516).2;omega) (fw 516).1 noAccess) ?_
  exact Scoped.empty

end Quic.PacketBuild.RISCV64
