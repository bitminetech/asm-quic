import Proofs.QuicOnEERISCV64Prologue
import Proofs.QuicOnEERISCV64Exit
import Proofs.QuicOnEERestore
import Expected.QuicOnEERISCV64ABI

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 356
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+356,fetchWidth (address b.entry 356) 356,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+358,fetchWidth (address b.entry 358) 358,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+360,fetchWidth (address b.entry 360) 360,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+362,fetchWidth (address b.entry 362) 362,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+364,fetchWidth (address b.entry 364) 364,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+366,fetchWidth (address b.entry 366) 366,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+368,fetchWidth (address b.entry 368) 368,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+370,fetchWidth (address b.entry 370) 370,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+372,fetchWidth (address b.entry 372) 372,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+374,fetchWidth (address b.entry 374) 374,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+376,fetchWidth (address b.entry 376) 376,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+378,fetchWidth (address b.entry 378) 378,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+380,fetchWidth (address b.entry 380) 380,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+382,fetchWidth (address b.entry 382) 382,[]⟩,
   ⟨b.entry+384,fetchWidth (address b.entry 384) 384,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 356) (d := 0) (by change 356 + _ ≤ 388;have := (fw 356).2;omega) (fw 356).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 358) (d := 8) (by change 358 + _ ≤ 388;have := (fw 358).2;omega) (fw 358).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 360) (d := 16) (by change 360 + _ ≤ 388;have := (fw 360).2;omega) (fw 360).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 362) (d := 24) (by change 362 + _ ≤ 388;have := (fw 362).2;omega) (fw 362).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 364) (d := 32) (by change 364 + _ ≤ 388;have := (fw 364).2;omega) (fw 364).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 366) (d := 40) (by change 366 + _ ≤ 388;have := (fw 366).2;omega) (fw 366).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 368) (d := 48) (by change 368 + _ ≤ 388;have := (fw 368).2;omega) (fw 368).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 370) (d := 56) (by change 370 + _ ≤ 388;have := (fw 370).2;omega) (fw 370).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 372) (d := 64) (by change 372 + _ ≤ 388;have := (fw 372).2;omega) (fw 372).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 374) (d := 72) (by change 374 + _ ≤ 388;have := (fw 374).2;omega) (fw 374).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 376) (d := 80) (by change 376 + _ ≤ 388;have := (fw 376).2;omega) (fw 376).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 378) (d := 88) (by change 378 + _ ≤ 388;have := (fw 378).2;omega) (fw 378).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 380) (d := 96) (by change 380 + _ ≤ 388;have := (fw 380).2;omega) (fw 380).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 382) (by change 382 + _ ≤ 388;have := (fw 382).2;omega) (fw 382).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 384) (by change 384 + _ ≤ 388;have := (fw 384).2;omega) (fw 384).1 noAccess) ?_
  exact Scoped.empty

end Quic.OnEE.RISCV64
