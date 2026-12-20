import Proofs.QuicStreamOutRISCV64Prologue
import Proofs.QuicStreamOutRISCV64Exit
import Proofs.QuicStreamOutRestore
import Expected.QuicStreamOutRISCV64ABI

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 1008
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+1008,fetchWidth (address b.entry 1008) 1008,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+1010,fetchWidth (address b.entry 1010) 1010,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+1012,fetchWidth (address b.entry 1012) 1012,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+1014,fetchWidth (address b.entry 1014) 1014,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+1016,fetchWidth (address b.entry 1016) 1016,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+1018,fetchWidth (address b.entry 1018) 1018,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+1020,fetchWidth (address b.entry 1020) 1020,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+1022,fetchWidth (address b.entry 1022) 1022,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+1024,fetchWidth (address b.entry 1024) 1024,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+1026,fetchWidth (address b.entry 1026) 1026,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+1028,fetchWidth (address b.entry 1028) 1028,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+1030,fetchWidth (address b.entry 1030) 1030,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+1032,fetchWidth (address b.entry 1032) 1032,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+1034,fetchWidth (address b.entry 1034) 1034,[]⟩,
   ⟨b.entry+1036,fetchWidth (address b.entry 1036) 1036,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 1008) (d := 0) (by change 1008 + _ ≤ 1040;have := (fw 1008).2;omega) (fw 1008).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1010) (d := 8) (by change 1010 + _ ≤ 1040;have := (fw 1010).2;omega) (fw 1010).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1012) (d := 16) (by change 1012 + _ ≤ 1040;have := (fw 1012).2;omega) (fw 1012).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1014) (d := 24) (by change 1014 + _ ≤ 1040;have := (fw 1014).2;omega) (fw 1014).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1016) (d := 32) (by change 1016 + _ ≤ 1040;have := (fw 1016).2;omega) (fw 1016).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1018) (d := 40) (by change 1018 + _ ≤ 1040;have := (fw 1018).2;omega) (fw 1018).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1020) (d := 48) (by change 1020 + _ ≤ 1040;have := (fw 1020).2;omega) (fw 1020).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1022) (d := 56) (by change 1022 + _ ≤ 1040;have := (fw 1022).2;omega) (fw 1022).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1024) (d := 64) (by change 1024 + _ ≤ 1040;have := (fw 1024).2;omega) (fw 1024).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1026) (d := 72) (by change 1026 + _ ≤ 1040;have := (fw 1026).2;omega) (fw 1026).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1028) (d := 80) (by change 1028 + _ ≤ 1040;have := (fw 1028).2;omega) (fw 1028).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1030) (d := 88) (by change 1030 + _ ≤ 1040;have := (fw 1030).2;omega) (fw 1030).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1032) (d := 96) (by change 1032 + _ ≤ 1040;have := (fw 1032).2;omega) (fw 1032).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1034) (by change 1034 + _ ≤ 1040;have := (fw 1034).2;omega) (fw 1034).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1036) (by change 1036 + _ ≤ 1040;have := (fw 1036).2;omega) (fw 1036).1 noAccess) ?_
  exact Scoped.empty

end Quic.StreamOut.RISCV64
