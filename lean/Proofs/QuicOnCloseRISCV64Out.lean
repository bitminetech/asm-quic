import Proofs.QuicOnCloseRISCV64Writes
import Expected.QuicOnCloseRISCV64World

noncomputable section
namespace Quic.OnClose.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)


theorem lowStores (_r : Passed c s) (x : Store) (hit : x ∈ ConnClose.RISCV64.scratch (transition c s)) :
    Temp c.g.d x.1 := by
  simp only [ConnClose.RISCV64.scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩

theorem highStores (_r : Passed c s) (x : Store) (hit : x ∈ ConnClose.RISCV64.scratchResult (placement c) (transition c s)) :
    Temp c.g.d x.1 := by
  unfold ConnClose.RISCV64.scratchResult at hit
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨4,by decide,rfl⟩

theorem stores (yes : c.g.d.active) (r : Passed c s)
    (args : Arguments c.g.d (fun a => mappedBytes (mapping c.g s) a 8)) (g : Installation c) :
    ∃ xs, Plan c.g.d xs ∧ (ConnClose.RISCV64.expectedMemory (placement c) (transition c s)).mem =
      (xs.foldl (writes c g yes).patch s).mem := by
  have life : ConnClose.RISCV64.lifecycle (placement c) (transition c s) = c.g.d.selected.state := by
    exact args.state
  let count := if ConnClose.RISCV64.priorReason (placement c) (transition c s) = 0#64 then 4 else 3
  refine ⟨_,planned count (lowStores c r) (highStores c r),?_⟩
  unfold ConnClose.RISCV64.expectedMemory
  have proved : (ConnClose.outcome (fun a => mappedBytes
      (Quic.CloseTimer.RISCV64.view (placement c) (transition c s).timer.initial) a 8)
      (transition c s).timer.conn (transition c s).timer.clock (transition c s).error
      (transition c s).reason).2 = Quic.OnClose.changes c.g.d := by
    have eq := args.outcome yes
    rw [Data.reason,outputEq] at eq
    exact eq
  dsimp only
  rw [life,if_neg (Nat.not_le.mpr yes.2),proved]
  rfl

end Quic.OnClose.RVBody
