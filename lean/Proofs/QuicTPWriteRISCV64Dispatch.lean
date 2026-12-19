import Proofs.QuicTPWriteRISCV64Sites

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)
variable {dst : Address}

def sendLog (b : Buffers) (k : Fin 6) : List Event :=
  [⟨address b.entry (putBegin k),fetchWidth (address b.entry (putBegin k)) (putBegin k),[(.write,field .linuxRV b 24,8)]⟩,
   ⟨address b.entry (putBegin k + 2),fetchWidth (address b.entry (putBegin k + 2)) (putBegin k + 2),[(.write,field .linuxRV b 0,8)]⟩,
   ⟨address b.entry (putBegin k + 4),fetchWidth (address b.entry (putBegin k + 4)) (putBegin k + 4),[(.write,field .linuxRV b 8,8)]⟩,
   ⟨address b.entry (putBegin k + 6),fetchWidth (address b.entry (putBegin k + 6)) (putBegin k + 6),[]⟩,
   ⟨address b.entry (putBegin k + 8),fetchWidth (address b.entry (putBegin k + 8)) (putBegin k + 8),[]⟩,
   ⟨address b.entry (putBegin k + 10),fetchWidth (address b.entry (putBegin k + 10)) (putBegin k + 10),[]⟩,
   ⟨address b.entry (putBegin k + 12),fetchWidth (address b.entry (putBegin k + 12)) (putBegin k + 12),[]⟩,
   ⟨address b.entry (putBegin k + 14),fetchWidth (address b.entry (putBegin k + 14)) (putBegin k + 14),[]⟩]

structure Sent (a : Invocation) (k : Fin 6) (key v : Varint) (dst : Address) (s t : RAMMachine) : Prop where
  ready : Prepared a k key v t
  memory : Deposited .linuxRV a.b (bytes a s) (bytes a t) key v dst
  kept : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x1 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
    t.regs.get? r = s.regs.get? r

theorem slot_store (e : Loaded l a) {x w : Address} {off : Nat} (cell : Cell .linuxRV a.b x) :
    bytes a (storeStep l.actualEntry off s (a.physical x) 8 (w.setWidth (8*8))) =
      written (bytes a s) x w := by
  change bytes a (patch (stage l.actualEntry off s) (a.physical x) 8 (w.setWidth 64)) = _
  rw [BitVec.setWidth_eq]
  exact store_bytes (s := stage l.actualEntry off s) e cell.fit
    ⟨by decide,cell.aligned,.inr (.inr cell.write)⟩ w

theorem reg2 {v : Address} (h : HasWord s 2 v) : reg s .x2 = v := by
  change s.regs.get? .x2 = some v at h
  simp [reg,h]

theorem atSend0 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k)) (putBegin k) s =
      ⟨address b (putBegin k),fetchWidth (address b (putBegin k)) (putBegin k),[(.write,reg s .x2 + 136,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite0 (k : Fin 6) :
    (putBegin k) ∈ rvSites ∧ instructionWidth (putBegin k) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc0 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k))) = .STORE (136,r 10,r 2,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend2 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 2)) (putBegin k + 2) s =
      ⟨address b (putBegin k + 2),fetchWidth (address b (putBegin k + 2)) (putBegin k + 2),[(.write,reg s .x2 + 112,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite2 (k : Fin 6) :
    (putBegin k + 2) ∈ rvSites ∧ instructionWidth (putBegin k + 2) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc2 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 2))) = .STORE (112,r 11,r 2,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend4 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 4)) (putBegin k + 4) s =
      ⟨address b (putBegin k + 4),fetchWidth (address b (putBegin k + 4)) (putBegin k + 4),[(.write,reg s .x2 + 120,8)]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite4 (k : Fin 6) :
    (putBegin k + 4) ∈ rvSites ∧ instructionWidth (putBegin k + 4) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc4 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 4))) = .STORE (120,r 12,r 2,8) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend6 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 6)) (putBegin k + 6) s =
      ⟨address b (putBegin k + 6),fetchWidth (address b (putBegin k + 6)) (putBegin k + 6),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite6 (k : Fin 6) :
    (putBegin k + 6) ∈ rvSites ∧ instructionWidth (putBegin k + 6) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc6 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 6))) = .ITYPE (112,r 2,r 10,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend8 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 8)) (putBegin k + 8) s =
      ⟨address b (putBegin k + 8),fetchWidth (address b (putBegin k + 8)) (putBegin k + 8),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite8 (k : Fin 6) :
    (putBegin k + 8) ∈ rvSites ∧ instructionWidth (putBegin k + 8) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc8 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 8))) = .ITYPE (120,r 2,r 11,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend10 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 10)) (putBegin k + 10) s =
      ⟨address b (putBegin k + 10),fetchWidth (address b (putBegin k + 10)) (putBegin k + 10),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite10 (k : Fin 6) :
    (putBegin k + 10) ∈ rvSites ∧ instructionWidth (putBegin k + 10) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc10 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 10))) = .ITYPE (128,r 2,r 12,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend12 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 12)) (putBegin k + 12) s =
      ⟨address b (putBegin k + 12),fetchWidth (address b (putBegin k + 12)) (putBegin k + 12),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sendSite12 (k : Fin 6) :
    (putBegin k + 12) ∈ rvSites ∧ instructionWidth (putBegin k + 12) = 2 := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sendEnc12 (k : Fin 6) :
    Quic.HeapFree.RISCV64.expand (expand (instructionAt (putBegin k + 12))) = .ITYPE (144,r 2,r 13,.ADDI) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem atSend14 (k : Fin 6) (b : Address) (s : RAMMachine) :
    observe (address b (putBegin k + 14)) (putBegin k + 14) s =
      ⟨address b (putBegin k + 14),fetchWidth (address b (putBegin k + 14)) (putBegin k + 14),[]⟩ := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPWrite.RISCV64
