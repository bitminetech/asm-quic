import Proofs.QuicAppFramesRISCV64Prologue
import Proofs.QuicAppFramesRISCV64Exit
import Proofs.QuicAppFramesRestore
import Expected.QuicAppFramesRISCV64ABI

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 742
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+742,fetchWidth (address b.entry 742) 742,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+744,fetchWidth (address b.entry 744) 744,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+746,fetchWidth (address b.entry 746) 746,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+748,fetchWidth (address b.entry 748) 748,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+750,fetchWidth (address b.entry 750) 750,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+752,fetchWidth (address b.entry 752) 752,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+754,fetchWidth (address b.entry 754) 754,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+756,fetchWidth (address b.entry 756) 756,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+758,fetchWidth (address b.entry 758) 758,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+760,fetchWidth (address b.entry 760) 760,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+762,fetchWidth (address b.entry 762) 762,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+764,fetchWidth (address b.entry 764) 764,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+766,fetchWidth (address b.entry 766) 766,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+768,fetchWidth (address b.entry 768) 768,[]⟩,
   ⟨b.entry+770,fetchWidth (address b.entry 770) 770,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 742) (d := 0) (by change 742 + _ ≤ 774;have := (fw 742).2;omega) (fw 742).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 744) (d := 8) (by change 744 + _ ≤ 774;have := (fw 744).2;omega) (fw 744).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 746) (d := 16) (by change 746 + _ ≤ 774;have := (fw 746).2;omega) (fw 746).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 748) (d := 24) (by change 748 + _ ≤ 774;have := (fw 748).2;omega) (fw 748).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 750) (d := 32) (by change 750 + _ ≤ 774;have := (fw 750).2;omega) (fw 750).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 752) (d := 40) (by change 752 + _ ≤ 774;have := (fw 752).2;omega) (fw 752).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 754) (d := 48) (by change 754 + _ ≤ 774;have := (fw 754).2;omega) (fw 754).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 756) (d := 56) (by change 756 + _ ≤ 774;have := (fw 756).2;omega) (fw 756).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 758) (d := 64) (by change 758 + _ ≤ 774;have := (fw 758).2;omega) (fw 758).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 760) (d := 72) (by change 760 + _ ≤ 774;have := (fw 760).2;omega) (fw 760).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 762) (d := 80) (by change 762 + _ ≤ 774;have := (fw 762).2;omega) (fw 762).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 764) (d := 88) (by change 764 + _ ≤ 774;have := (fw 764).2;omega) (fw 764).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 766) (d := 96) (by change 766 + _ ≤ 774;have := (fw 766).2;omega) (fw 766).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 768) (by change 768 + _ ≤ 774;have := (fw 768).2;omega) (fw 768).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 770) (by change 770 + _ ≤ 774;have := (fw 770).2;omega) (fw 770).1 noAccess) ?_
  exact Scoped.empty

end Quic.AppFrames.RISCV64
