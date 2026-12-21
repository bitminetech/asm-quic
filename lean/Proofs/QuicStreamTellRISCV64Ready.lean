import Proofs.QuicStreamTellRISCV64Prologue
import Proofs.QuicStreamTellRISCV64Exit
import Proofs.QuicStreamTellRestore
import Expected.QuicStreamTellRISCV64ABI

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 870
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+870,fetchWidth (address b.entry 870) 870,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+872,fetchWidth (address b.entry 872) 872,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+874,fetchWidth (address b.entry 874) 874,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+876,fetchWidth (address b.entry 876) 876,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+878,fetchWidth (address b.entry 878) 878,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+880,fetchWidth (address b.entry 880) 880,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+882,fetchWidth (address b.entry 882) 882,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+884,fetchWidth (address b.entry 884) 884,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+886,fetchWidth (address b.entry 886) 886,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+888,fetchWidth (address b.entry 888) 888,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+890,fetchWidth (address b.entry 890) 890,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+892,fetchWidth (address b.entry 892) 892,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+894,fetchWidth (address b.entry 894) 894,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+896,fetchWidth (address b.entry 896) 896,[]⟩,
   ⟨b.entry+898,fetchWidth (address b.entry 898) 898,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 870) (d := 0) (by change 870 + _ ≤ 900;have := (fw 870).2;omega) (fw 870).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 872) (d := 8) (by change 872 + _ ≤ 900;have := (fw 872).2;omega) (fw 872).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 874) (d := 16) (by change 874 + _ ≤ 900;have := (fw 874).2;omega) (fw 874).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 876) (d := 24) (by change 876 + _ ≤ 900;have := (fw 876).2;omega) (fw 876).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 878) (d := 32) (by change 878 + _ ≤ 900;have := (fw 878).2;omega) (fw 878).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 880) (d := 40) (by change 880 + _ ≤ 900;have := (fw 880).2;omega) (fw 880).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 882) (d := 48) (by change 882 + _ ≤ 900;have := (fw 882).2;omega) (fw 882).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 884) (d := 56) (by change 884 + _ ≤ 900;have := (fw 884).2;omega) (fw 884).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 886) (d := 64) (by change 886 + _ ≤ 900;have := (fw 886).2;omega) (fw 886).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 888) (d := 72) (by change 888 + _ ≤ 900;have := (fw 888).2;omega) (fw 888).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 890) (d := 80) (by change 890 + _ ≤ 900;have := (fw 890).2;omega) (fw 890).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 892) (d := 88) (by change 892 + _ ≤ 900;have := (fw 892).2;omega) (fw 892).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 894) (d := 96) (by change 894 + _ ≤ 900;have := (fw 894).2;omega) (fw 894).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 896) (by change 896 + _ ≤ 900;have := (fw 896).2;omega) (fw 896).1 noAccess) ?_
  have align := e.aligned
  have odd : (address a.b.entry 898).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address a.b.entry 898)) 4 = false := by
    change (Int.tmod (Int.ofNat (address a.b.entry 898).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address a.b.entry 898).toNat).tmod 4 = Int.ofNat ((address a.b.entry 898).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address a.b.entry 898).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address a.b.entry 898) 898 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 898) = true by decide +kernel]
    rfl
  refine Scoped.cons (g.observed (d := 898) (by change 898 + _ ≤ 900;rw [len]; decide) (fw 898).1 noAccess) ?_
  exact Scoped.empty

end Quic.StreamTell.RISCV64
