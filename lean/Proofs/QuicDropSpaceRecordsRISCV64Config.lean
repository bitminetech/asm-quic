import Expected.QuicDropSpaceRecordsRISCV64Plan
import Proofs.QuicDropSpaceRecordsRISCV64RAM
import Proofs.QuicDropSpaceRecordsRISCV64Branch

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

structure Config (g : Guest) (d : Bytes) (m : RAMMachine) : Prop extends Current g d m where
  base : m.regs.get? .x9 = some (connection g.key)
  space : m.regs.get? .x18 = some (w g.a.q.space)
  statePtr : m.regs.get? .x25 = some g.out

structure Loop (g : Guest) (i : Nat) (d : Bytes) (m : RAMMachine) : Prop extends Config g d m where
  idx : m.regs.get? .x19 = some (w i)

structure Ready (g : Guest) (i : Nat) (d : Bytes) (m : RAMMachine) : Prop extends Loop g i d m where
  pc : At g m 40

theorem Current.goTo (f : Current g d m) (n : Nat) : Current g d (go g m n) :=
  ⟨f.toSafe.goTo n,f.state⟩
theorem Current.hopTo (f : Current g d m) (n dest : Nat) : Current g d (hop g m n dest) :=
  ⟨f.toSafe.hopTo n dest,f.state⟩

theorem Grants.alignedRAM (h : Grants g) {i : Nat} (hi : i+8 ≤ g.extent) (al : i%8 = 0) :
    (outAt g i).toNat % 8 = 0 := by
  have a := h.valid.layout.stateAligned
  rw [h.valid.state] at a
  change g.out.toNat % 8 = 0 at a
  unfold outAt
  rw [offNat _ _ (by have := h.outBound;omega)]
  omega

theorem Grants.header (h : Grants g) {j : Nat} (room : j+8 ≤ 2520) (al : j%8 = 0) :
    writer g (connection g.key + w j) ∧ (connection g.key + w j).toNat%8 = 0 := by
  have bound : g.a.q.connection + j + 8 ≤ g.extent := by
    have room' : g.a.q.connection + 2520 ≤ g.extent := h.valid.room
    omega
  have q : g.a.q.connection = 1480 + 2520*g.layout.connectionIndex := h.valid.layout.connectionOffset
  have aligned : (g.a.q.connection + j)%8 = 0 := by omega
  have eq : connection g.key + w j = outAt g (g.a.q.connection+j) := Registered.add _ _ _
  rw [eq]
  exact ⟨.inr ⟨_,bound,aligned,rfl⟩,h.alignedRAM bound aligned⟩

theorem Current.header (f : Current g d m) (h : Grants g) {j : Nat} (room : j+8 ≤ 2520) :
    g.word m (connection g.key + w j) = w (readWord d (g.a.q.connection+j)) := by
  have eq : connection g.key + w j = outAt g (g.a.q.connection+j) := Registered.add _ _ _
  rw [eq]
  have room' : g.a.q.connection + 2520 ≤ g.extent := h.valid.room
  exact f.word h (by omega)

theorem Current.count (f : Current g d m) (h : Grants g) (hr : ring d g.a.q = g.a.r) :
    g.word m (connection g.key + 2216) = w g.a.r.count :=
  by
    have val := congrArg (fun r : Ring => r.count) hr
    dsimp only [ring] at val
    exact (f.header h (j := 2216) (by decide)).trans (congrArg w val)

theorem Current.records (f : Current g d m) (h : Grants g) (hr : ring d g.a.q = g.a.r) :
    g.word m (connection g.key + 2192) = w g.a.r.records :=
  by
    have val := congrArg (fun r : Ring => r.records) hr
    dsimp only [ring] at val
    exact (f.header h (j := 2192) (by decide)).trans (congrArg w val)

theorem Current.info (f : Current g d m) (h : Grants g) (hi : i < g.a.r.count) :
    g.word m (atInfo g.key i) = w (DropSpaceRecords.info d g.a.r i) :=
  f.word h (h.valid.info hi)

theorem Grants.info (h : Grants g) (hi : i < g.a.r.count) :
    writer g (atInfo g.key i) ∧ (atInfo g.key i).toNat%8 = 0 ∧ (g.a.r.infoOffset i)%8 = 0 := by
  have al : (g.a.r.infoOffset i)%8 = 0 := by
    have := h.valid.layout.recordsAligned
    change (g.a.r.records + 128 * g.a.r.slot i + 16)%8 = 0
    omega
  exact ⟨.inr ⟨_,h.valid.info hi,al,rfl⟩,h.alignedRAM (h.valid.info hi) al,al⟩


end Quic.DropSpaceRecords.RISCV64
