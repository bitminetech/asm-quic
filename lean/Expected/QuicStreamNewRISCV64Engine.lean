import Expected.QuicStreamNewRISCV64Program
import Expected.QuicStreamNewExecution
import Expected.QuicAllocSlotRISCV64
import Expected.QuicConnIndexRV
import Expected.QuicStreamIndexRV

noncomputable section

namespace Quic.StreamNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered

def retirePart : Part → SailM Bool
  | .wrapper => retire
  | .alloc => Quic.AllocSlot.RISCV64.retire
  | .conn => retireFetched Quic.ConnIndex.RISCV64.executeSite
  | .index => retireFetched Quic.StreamIndex.RISCV64.executeSite

def lookupEvent (half : Nat → BitVec 16) (store : Nat)
    (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  let width := if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (half off) then 4 else 2
  ⟨pc, width, if off = 0 then [(.read, reg s .x11, 8)]
    else if off = 2 then [(.read, reg s .x10, 8)]
    else if off = store then [(.write, reg s .x12, 8)] else []⟩

def observation (k : Part) (base pc : Address) (s : RAMMachine) : Event :=
  let off := (pc - base).toNat
  match k with
  | .wrapper => observe pc off s
  | .alloc => allocation (Quic.AllocSlot.RISCV64.observe pc off s)
  | .conn => lookupEvent Quic.ConnIndex.RISCV64.imageHalf 16 pc off s
  | .index => lookupEvent Quic.StreamIndex.RISCV64.imageHalf 20 pc off s

def engine : Engine RAMMachine where
  pc s := s.regs.get? .PC
  instruction k base s e u :=
    (retirePart k).run s = .ok true u ∧
    ∃ pc, s.regs.get? .PC = some pc ∧ e = observation k base pc s

end Quic.StreamNew.RISCV64
