import Proofs.QuicStreamFrameRISCV64Prologue
import Proofs.QuicStreamFrameRISCV64Exit
import Proofs.QuicStreamFrameRestore
import Expected.QuicStreamFrameRISCV64ABI

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 392
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+392,fetchWidth (address b.entry 392) 392,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+394,fetchWidth (address b.entry 394) 394,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+396,fetchWidth (address b.entry 396) 396,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+398,fetchWidth (address b.entry 398) 398,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+400,fetchWidth (address b.entry 400) 400,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+402,fetchWidth (address b.entry 402) 402,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+404,fetchWidth (address b.entry 404) 404,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+406,fetchWidth (address b.entry 406) 406,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+408,fetchWidth (address b.entry 408) 408,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+410,fetchWidth (address b.entry 410) 410,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+412,fetchWidth (address b.entry 412) 412,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+414,fetchWidth (address b.entry 414) 414,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+416,fetchWidth (address b.entry 416) 416,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+418,fetchWidth (address b.entry 418) 418,[]⟩,
   ⟨b.entry+420,fetchWidth (address b.entry 420) 420,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 392) (d := 0) (by change 392 + _ ≤ 424;have := (fw 392).2;omega) (fw 392).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 394) (d := 8) (by change 394 + _ ≤ 424;have := (fw 394).2;omega) (fw 394).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 396) (d := 16) (by change 396 + _ ≤ 424;have := (fw 396).2;omega) (fw 396).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 398) (d := 24) (by change 398 + _ ≤ 424;have := (fw 398).2;omega) (fw 398).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 400) (d := 32) (by change 400 + _ ≤ 424;have := (fw 400).2;omega) (fw 400).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 402) (d := 40) (by change 402 + _ ≤ 424;have := (fw 402).2;omega) (fw 402).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 404) (d := 48) (by change 404 + _ ≤ 424;have := (fw 404).2;omega) (fw 404).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 406) (d := 56) (by change 406 + _ ≤ 424;have := (fw 406).2;omega) (fw 406).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 408) (d := 64) (by change 408 + _ ≤ 424;have := (fw 408).2;omega) (fw 408).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 410) (d := 72) (by change 410 + _ ≤ 424;have := (fw 410).2;omega) (fw 410).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 412) (d := 80) (by change 412 + _ ≤ 424;have := (fw 412).2;omega) (fw 412).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 414) (d := 88) (by change 414 + _ ≤ 424;have := (fw 414).2;omega) (fw 414).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 416) (d := 96) (by change 416 + _ ≤ 424;have := (fw 416).2;omega) (fw 416).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 418) (by change 418 + _ ≤ 424;have := (fw 418).2;omega) (fw 418).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 420) (by change 420 + _ ≤ 424;have := (fw 420).2;omega) (fw 420).1 noAccess) ?_
  exact Scoped.empty

end Quic.StreamFrame.RISCV64
