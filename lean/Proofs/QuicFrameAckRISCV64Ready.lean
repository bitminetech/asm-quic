import Proofs.QuicFrameAckRISCV64Prologue
import Proofs.QuicFrameAckRISCV64Exit
import Proofs.QuicFrameAckRestore
import Expected.QuicFrameAckRISCV64ABI

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


structure Ready (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 506
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def restoreLog (b : Buffers) : List Event :=
  [⟨b.entry+506,fetchWidth (address b.entry 506) 506,[(.read,cell .linuxRV b 0,8)]⟩,
   ⟨b.entry+508,fetchWidth (address b.entry 508) 508,[(.read,cell .linuxRV b 8,8)]⟩,
   ⟨b.entry+510,fetchWidth (address b.entry 510) 510,[(.read,cell .linuxRV b 16,8)]⟩,
   ⟨b.entry+512,fetchWidth (address b.entry 512) 512,[(.read,cell .linuxRV b 24,8)]⟩,
   ⟨b.entry+514,fetchWidth (address b.entry 514) 514,[(.read,cell .linuxRV b 32,8)]⟩,
   ⟨b.entry+516,fetchWidth (address b.entry 516) 516,[(.read,cell .linuxRV b 40,8)]⟩,
   ⟨b.entry+518,fetchWidth (address b.entry 518) 518,[(.read,cell .linuxRV b 48,8)]⟩,
   ⟨b.entry+520,fetchWidth (address b.entry 520) 520,[(.read,cell .linuxRV b 56,8)]⟩,
   ⟨b.entry+522,fetchWidth (address b.entry 522) 522,[(.read,cell .linuxRV b 64,8)]⟩,
   ⟨b.entry+524,fetchWidth (address b.entry 524) 524,[(.read,cell .linuxRV b 72,8)]⟩,
   ⟨b.entry+526,fetchWidth (address b.entry 526) 526,[(.read,cell .linuxRV b 80,8)]⟩,
   ⟨b.entry+528,fetchWidth (address b.entry 528) 528,[(.read,cell .linuxRV b 88,8)]⟩,
   ⟨b.entry+530,fetchWidth (address b.entry 530) 530,[(.read,cell .linuxRV b 96,8)]⟩,
   ⟨b.entry+532,fetchWidth (address b.entry 532) 532,[]⟩,
   ⟨b.entry+534,fetchWidth (address b.entry 534) 534,[]⟩]

theorem restoreScope (e : Loaded l a) : Scoped .linuxRV a.b (restoreLog a.b) := by
  have g := e.geometry
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.restoreRead (off := 506) (d := 0) (by change 506 + _ ≤ 536;have := (fw 506).2;omega) (fw 506).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 508) (d := 8) (by change 508 + _ ≤ 536;have := (fw 508).2;omega) (fw 508).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 510) (d := 16) (by change 510 + _ ≤ 536;have := (fw 510).2;omega) (fw 510).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 512) (d := 24) (by change 512 + _ ≤ 536;have := (fw 512).2;omega) (fw 512).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 514) (d := 32) (by change 514 + _ ≤ 536;have := (fw 514).2;omega) (fw 514).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 516) (d := 40) (by change 516 + _ ≤ 536;have := (fw 516).2;omega) (fw 516).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 518) (d := 48) (by change 518 + _ ≤ 536;have := (fw 518).2;omega) (fw 518).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 520) (d := 56) (by change 520 + _ ≤ 536;have := (fw 520).2;omega) (fw 520).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 522) (d := 64) (by change 522 + _ ≤ 536;have := (fw 522).2;omega) (fw 522).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 524) (d := 72) (by change 524 + _ ≤ 536;have := (fw 524).2;omega) (fw 524).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 526) (d := 80) (by change 526 + _ ≤ 536;have := (fw 526).2;omega) (fw 526).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 528) (d := 88) (by change 528 + _ ≤ 536;have := (fw 528).2;omega) (fw 528).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.restoreRead (off := 530) (d := 96) (by change 530 + _ ≤ 536;have := (fw 530).2;omega) (fw 530).1
    (by decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 532) (by change 532 + _ ≤ 536;have := (fw 532).2;omega) (fw 532).1 noAccess) ?_
  have align := e.aligned
  have odd : (address a.b.entry 534).toNat % 4 = 2 := by
    simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have short : is_aligned_vaddr (.Virtaddr (address a.b.entry 534)) 4 = false := by
    change (Int.tmod (Int.ofNat (address a.b.entry 534).toNat) 4 == 0) = false
    have rem : (Int.ofNat (address a.b.entry 534).toNat).tmod 4 = Int.ofNat ((address a.b.entry 534).toNat % 4) :=
      (Int.tmod_eq_emod_of_nonneg (a := Int.ofNat (address a.b.entry 534).toNat) (b := 4)
        (Int.natCast_nonneg _)).trans (Int.ofNat_mod_ofNat _ _)
    rw [rem, odd]
    rfl
  have len : fetchWidth (address a.b.entry 534) 534 = 2 := by
    rw [fetchWidth,short,show isRVC (halfword 534) = true by decide +kernel]
    rfl
  refine Scoped.cons (g.observed (d := 534) (by change 534 + _ ≤ 536;rw [len]; decide) (fw 534).1 noAccess) ?_
  exact Scoped.empty

end Quic.FrameAck.RISCV64
