import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Select
import Proofs.QuicDropSpaceRecordsRISCV64Clear
import Proofs.QuicDropSpaceRecordsRISCV64Debit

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

theorem paidSum (g : Guest) (i : Nat) (hi : i ≤ g.a.r.count) :
    paid g.a.key i = (sweep g.a.data g.a.q g.a.r i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have row : g.a.key.record i = publicRecord (info g.a.data g.a.r i) := by
      simp only [Registered.Input.key,info,if_pos (show i < g.a.r.count from hi)]
    simp only [paid,row,ih (by omega),sweep]
    rfl

theorem decideRow (grant : Grants g) (h : Seen g i d m) (hi : i < g.a.r.count)
    (balance : g.key.bytesInFlight - paid g.key i = readWord d (flight g.a.q))
    (pc : At g m (if live (info d g.a.r i) then 88 else 40)) :
    ∃ t, Chain g m (choose g.key i (publicRecord (info d g.a.r i))) t ∧
      Ready g (i+1) (iteration d g.a.q g.a.r i) t := by
  let row := info d g.a.r i
  have room := grant.valid.layout.infoAfter hi
  rw [connectionSize] at room
  have sep : flight g.a.q + 8 ≤ g.a.r.infoOffset i := by unfold flight;omega
  have old : readWord (writeWord d (g.a.r.infoOffset i) (retire row)) (flight g.a.q) =
      readWord d (flight g.a.q) := readWord_writeWord_outside _ _ _ _ (.inl sep)
  by_cases l : live (info d g.a.r i) = true
  · rw [if_pos l] at pc
    obtain ⟨u,p,k,whereU⟩ := compareSpace grant h pc
    by_cases eq : packetSpace (info d g.a.r i) = g.a.q.space
    · rw [if_pos eq] at whereU
      obtain ⟨v,q,updated,x,whereV⟩ := clearRecord grant k whereU hi l
      have yes : DropSpaceRecords.selected g.a.q.space (info d g.a.r i) = true := by simp only [DropSpaceRecords.selected,l,eq,beq_self_eq_true,Bool.and_self]
      by_cases f : inFlight (info d g.a.r i) = true
      · rw [if_pos f] at whereV
        obtain ⟨t,post,result⟩ := deduct grant updated whereV row x (readBound _ _) (balance.trans old.symm)
        rw [old] at result
        simp only [choose,show g.key.q.space = g.a.q.space from rfl,publicRecord,iteration,
          l,eq,yes,if_true,f]
        exact ⟨t,p.append (q.append post),result⟩
      · rw [if_neg f] at whereV
        simp only [choose,show g.key.q.space = g.a.q.space from rfl,publicRecord,iteration,
          l,eq,yes,if_true,if_neg f,List.append_nil]
        exact ⟨v,p.append q,⟨updated,whereV⟩⟩
    · rw [if_neg eq] at whereU
      have no : DropSpaceRecords.selected g.a.q.space (info d g.a.r i) ≠ true := by simp [DropSpaceRecords.selected,eq]
      simp only [choose,show g.key.q.space = g.a.q.space from rfl,publicRecord,iteration,
        l,if_true,if_neg eq,if_neg no,List.append_nil]
      exact ⟨u,p,⟨k.toLoop,whereU⟩⟩
  · rw [if_neg l] at pc
    have no : DropSpaceRecords.selected g.a.q.space (info d g.a.r i) ≠ true := by simp [DropSpaceRecords.selected,l]
    simp only [choose,show g.key.q.space = g.a.q.space from rfl,publicRecord,iteration,if_neg l,if_neg no]
    exact ⟨m,Chain.done _,⟨h.toLoop,pc⟩⟩


end Quic.DropSpaceRecords.RISCV64
