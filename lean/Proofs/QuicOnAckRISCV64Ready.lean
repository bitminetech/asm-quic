import Proofs.QuicOnAckRISCV64Prologue
import Proofs.QuicOnAckRISCV64Exit
import Proofs.QuicOnAckRestore
import Expected.QuicOnAckRISCV64ABI

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 722
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+722,fetchWidth (address b.entry 722) 722,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+724,fetchWidth (address b.entry 724) 724,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+726,fetchWidth (address b.entry 726) 726,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+728,fetchWidth (address b.entry 728) 728,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+730,fetchWidth (address b.entry 730) 730,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+732,fetchWidth (address b.entry 732) 732,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+734,fetchWidth (address b.entry 734) 734,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+736,fetchWidth (address b.entry 736) 736,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+738,fetchWidth (address b.entry 738) 738,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+740,fetchWidth (address b.entry 740) 740,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+742,fetchWidth (address b.entry 742) 742,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+744,fetchWidth (address b.entry 744) 744,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+746,fetchWidth (address b.entry 746) 746,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+748,fetchWidth (address b.entry 748) 748,[]⟩,
   ⟨b.entry+750,fetchWidth (address b.entry 750) 750,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 722) (d := 0) (by change 722 + _ ≤ 752;have := (fw 722).2;omega) (fw 722).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 724) (d := 8) (by change 724 + _ ≤ 752;have := (fw 724).2;omega) (fw 724).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 726) (d := 16) (by change 726 + _ ≤ 752;have := (fw 726).2;omega) (fw 726).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 728) (d := 24) (by change 728 + _ ≤ 752;have := (fw 728).2;omega) (fw 728).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 730) (d := 32) (by change 730 + _ ≤ 752;have := (fw 730).2;omega) (fw 730).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 732) (d := 40) (by change 732 + _ ≤ 752;have := (fw 732).2;omega) (fw 732).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 734) (d := 48) (by change 734 + _ ≤ 752;have := (fw 734).2;omega) (fw 734).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 736) (d := 56) (by change 736 + _ ≤ 752;have := (fw 736).2;omega) (fw 736).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 738) (d := 64) (by change 738 + _ ≤ 752;have := (fw 738).2;omega) (fw 738).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 740) (d := 72) (by change 740 + _ ≤ 752;have := (fw 740).2;omega) (fw 740).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 742) (d := 80) (by change 742 + _ ≤ 752;have := (fw 742).2;omega) (fw 742).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 744) (d := 88) (by change 744 + _ ≤ 752;have := (fw 744).2;omega) (fw 744).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 746) (d := 96) (by change 746 + _ ≤ 752;have := (fw 746).2;omega) (fw 746).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 748) (by change 748 + _ ≤ 752;have := (fw 748).2;omega) (fw 748).1 noAccess) ?_
  have align := e.aligned
  have odd : (address a.b.entry 750).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address a.b.entry 750)) 4 = false := by
    change (Int.tmod (Int.ofNat (address a.b.entry 750).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address a.b.entry 750).toNat).tmod 4 = Int.ofNat ((address a.b.entry 750).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address a.b.entry 750).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address a.b.entry 750) 750 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 750) = true by decide +kernel]
    rfl
  refine Scoped.cons (g.observed (d := 750) (by change 750 + _ ≤ 752;rw [len]; decide) (fw 750).1 noAccess) ?_
  exact Scoped.empty

end Quic.OnAck.RISCV64
