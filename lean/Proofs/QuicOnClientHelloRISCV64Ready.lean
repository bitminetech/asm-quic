import Proofs.QuicOnClientHelloRISCV64Prologue
import Proofs.QuicOnClientHelloRISCV64Exit
import Proofs.QuicOnClientHelloRestore
import Expected.QuicOnClientHelloRISCV64ABI

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 1450
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+1450,fetchWidth (address b.entry 1450) 1450,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+1452,fetchWidth (address b.entry 1452) 1452,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+1454,fetchWidth (address b.entry 1454) 1454,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+1456,fetchWidth (address b.entry 1456) 1456,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+1458,fetchWidth (address b.entry 1458) 1458,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+1460,fetchWidth (address b.entry 1460) 1460,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+1462,fetchWidth (address b.entry 1462) 1462,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+1464,fetchWidth (address b.entry 1464) 1464,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+1466,fetchWidth (address b.entry 1466) 1466,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+1468,fetchWidth (address b.entry 1468) 1468,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+1470,fetchWidth (address b.entry 1470) 1470,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+1472,fetchWidth (address b.entry 1472) 1472,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+1474,fetchWidth (address b.entry 1474) 1474,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+1476,fetchWidth (address b.entry 1476) 1476,[]⟩,
   ⟨b.entry+1478,fetchWidth (address b.entry 1478) 1478,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 1450) (d := 0) (by change 1450 + _ ≤ 1482;have := (fw 1450).2;omega) (fw 1450).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1452) (d := 8) (by change 1452 + _ ≤ 1482;have := (fw 1452).2;omega) (fw 1452).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1454) (d := 16) (by change 1454 + _ ≤ 1482;have := (fw 1454).2;omega) (fw 1454).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1456) (d := 24) (by change 1456 + _ ≤ 1482;have := (fw 1456).2;omega) (fw 1456).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1458) (d := 32) (by change 1458 + _ ≤ 1482;have := (fw 1458).2;omega) (fw 1458).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1460) (d := 40) (by change 1460 + _ ≤ 1482;have := (fw 1460).2;omega) (fw 1460).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1462) (d := 48) (by change 1462 + _ ≤ 1482;have := (fw 1462).2;omega) (fw 1462).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1464) (d := 56) (by change 1464 + _ ≤ 1482;have := (fw 1464).2;omega) (fw 1464).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1466) (d := 64) (by change 1466 + _ ≤ 1482;have := (fw 1466).2;omega) (fw 1466).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1468) (d := 72) (by change 1468 + _ ≤ 1482;have := (fw 1468).2;omega) (fw 1468).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1470) (d := 80) (by change 1470 + _ ≤ 1482;have := (fw 1470).2;omega) (fw 1470).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1472) (d := 88) (by change 1472 + _ ≤ 1482;have := (fw 1472).2;omega) (fw 1472).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1474) (d := 96) (by change 1474 + _ ≤ 1482;have := (fw 1474).2;omega) (fw 1474).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1476) (by change 1476 + _ ≤ 1482;have := (fw 1476).2;omega) (fw 1476).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1478) (by change 1478 + _ ≤ 1482;have := (fw 1478).2;omega) (fw 1478).1 noAccess) ?_
  exact Scoped.empty

end Quic.OnClientHello.RISCV64
