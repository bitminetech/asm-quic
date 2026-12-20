import Proofs.QuicFramesOutRISCV64Prologue
import Proofs.QuicFramesOutRISCV64Exit
import Proofs.QuicFramesOutRestore
import Expected.QuicFramesOutRISCV64ABI

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 980
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+980,fetchWidth (address b.entry 980) 980,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+982,fetchWidth (address b.entry 982) 982,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+984,fetchWidth (address b.entry 984) 984,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+986,fetchWidth (address b.entry 986) 986,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+988,fetchWidth (address b.entry 988) 988,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+990,fetchWidth (address b.entry 990) 990,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+992,fetchWidth (address b.entry 992) 992,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+994,fetchWidth (address b.entry 994) 994,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+996,fetchWidth (address b.entry 996) 996,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+998,fetchWidth (address b.entry 998) 998,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+1000,fetchWidth (address b.entry 1000) 1000,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+1002,fetchWidth (address b.entry 1002) 1002,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+1004,fetchWidth (address b.entry 1004) 1004,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+1006,fetchWidth (address b.entry 1006) 1006,[]⟩,
   ⟨b.entry+1008,fetchWidth (address b.entry 1008) 1008,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 980) (d := 0) (by change 980 + _ ≤ 1012;have := (fw 980).2;omega) (fw 980).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 982) (d := 8) (by change 982 + _ ≤ 1012;have := (fw 982).2;omega) (fw 982).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 984) (d := 16) (by change 984 + _ ≤ 1012;have := (fw 984).2;omega) (fw 984).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 986) (d := 24) (by change 986 + _ ≤ 1012;have := (fw 986).2;omega) (fw 986).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 988) (d := 32) (by change 988 + _ ≤ 1012;have := (fw 988).2;omega) (fw 988).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 990) (d := 40) (by change 990 + _ ≤ 1012;have := (fw 990).2;omega) (fw 990).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 992) (d := 48) (by change 992 + _ ≤ 1012;have := (fw 992).2;omega) (fw 992).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 994) (d := 56) (by change 994 + _ ≤ 1012;have := (fw 994).2;omega) (fw 994).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 996) (d := 64) (by change 996 + _ ≤ 1012;have := (fw 996).2;omega) (fw 996).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 998) (d := 72) (by change 998 + _ ≤ 1012;have := (fw 998).2;omega) (fw 998).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1000) (d := 80) (by change 1000 + _ ≤ 1012;have := (fw 1000).2;omega) (fw 1000).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1002) (d := 88) (by change 1002 + _ ≤ 1012;have := (fw 1002).2;omega) (fw 1002).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 1004) (d := 96) (by change 1004 + _ ≤ 1012;have := (fw 1004).2;omega) (fw 1004).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1006) (by change 1006 + _ ≤ 1012;have := (fw 1006).2;omega) (fw 1006).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1008) (by change 1008 + _ ≤ 1012;have := (fw 1008).2;omega) (fw 1008).1 noAccess) ?_
  exact Scoped.empty

end Quic.FramesOut.RISCV64
