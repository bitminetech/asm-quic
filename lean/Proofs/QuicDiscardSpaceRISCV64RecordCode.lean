import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64RecordFacts
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (restoreRegister restoreValue)

theorem present_record (s : RAMMachine) (r : Register) [Inhabited (RegisterType r)]
    (h : (s.regs.get? r).isSome) : s.regs.get? r = some (reg s r) := by
  unfold reg
  cases e : s.regs.get? r with
  | none => rw [e] at h; contradiction
  | some v => rfl

theorem RecordsStart.original (h : RecordsStart a s) (i : Fin 13) :
    s.regs.get? (restoreRegister i) = some (restoreValue i (recordSaved s i.val)) := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply present_record s .x1
    rw [show s.regs.get? .x1 = some _ from h.link];rfl
  · apply present_record s .x8
    exact h.scratch .x8 (by simp)
  · apply present_record s .x9
    exact h.scratch .x9 (by simp)
  · apply present_record s .x18
    exact h.scratch .x18 (by simp)
  · apply present_record s .x19
    exact h.scratch .x19 (by simp)
  · apply present_record s .x20
    exact h.scratch .x20 (by simp)
  · apply present_record s .x21
    exact h.scratch .x21 (by simp)
  · apply present_record s .x22
    exact h.scratch .x22 (by simp)
  · apply present_record s .x23
    exact h.scratch .x23 (by simp)
  · apply present_record s .x24
    exact h.scratch .x24 (by simp)
  · apply present_record s .x25
    rw [show s.regs.get? .x25 = some _ from h.base];rfl
  · apply present_record s .x26
    exact h.scratch .x26 (by simp)
  · apply present_record s .x27
    exact h.scratch .x27 (by simp)

end Quic.DiscardSpace.Machine.RISCV64
