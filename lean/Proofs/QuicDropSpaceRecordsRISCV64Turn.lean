import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Lookup
import Proofs.QuicDropSpaceRecordsRISCV64Decide
import Proofs.QuicDropSpaceRecordsRISCV64Test

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

theorem turn (h : Platform g) (i : Nat) (hi : i < g.a.r.count) (s : RAMMachine)
    (f : Ready g i (progress g.a.data g.a.q g.a.r i) s) :
    ∃ t, Chain g s (visit g.key i) t ∧
      Ready g (i+1) (iteration (progress g.a.data g.a.q g.a.r i) g.a.q g.a.r i) t := by
  have hr := (progressRing h.valid.layout g.a.data (Nat.le_of_lt hi)).trans h.valid.ring
  obtain ⟨a,guard,conf,pc⟩ := tested h.toGrants f hr (Nat.le_of_lt hi)
  rw [if_neg (by omega : ¬g.a.r.count ≤ i)] at pc
  obtain ⟨u,p,ok,loc,slot⟩ := invokeLookup h conf pc hi hr
  obtain ⟨v,q,seen,whereV⟩ := observeRow h.toGrants ok hi loc slot
  have balance : g.key.bytesInFlight - paid g.key i =
      readWord (progress g.a.data g.a.q g.a.r i) (flight g.a.q) := by
    have initial : g.key.bytesInFlight = readWord g.a.data (flight g.a.q) := by
      dsimp only [Guest.key,Registered.Input.key]
    rw [progressFlight,initial,Guest.key,paidSum g i (Nat.le_of_lt hi)]
  obtain ⟨t,tail,next⟩ := decideRow h.toGrants seen hi balance whereV
  rw [visit,Guest.key,h.valid.fields hi]
  exact ⟨t,guard.append (p.append (q.append tail)),next⟩

end Quic.DropSpaceRecords.RISCV64
