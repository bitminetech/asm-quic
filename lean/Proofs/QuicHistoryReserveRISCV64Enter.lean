import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Data
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail

theorem enterCopy {data next : Bytes} {dest cap i : Nat} (it : Iteration c.g.d dest i data next)
    (h : Invariant c (.copying dest cap i) data s) :
    ∃ t, At c next 276 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (cpu c.g.d.key 248 [] :: recordEvents c.g.d dest i) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,left⟩ := regs
  let v := BitVec.ofNat 64 (c.g.d.key.g.count - i)
  let q := phase c s 252
  let t := setReg q .PC (Offset c.g.d.b.entry 252)
  have route : Route c s [cpu c.g.d.key 248 []] t := by
    refine tick (c := c) (i := 248) (t := q) 84 (by decide) rfl (by decide) pc ready.stable
      252 (by decide +kernel) (Offset c.g.d.b.entry 252) rfl ?_ ?_ (read_put _ _ _)
    · intro op hit;cases hit
    · have val : q.regs.get? .x6 = some v := (read_put_other _ _ _ _ (by decide)).trans left
      have rd : (rX_bits (.Regidx 6)).run q = .ok v q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ val]
      have z : (rX_bits (.Regidx 0)).run q = .ok 0#64 q := rfl
      have ne : (v == 0#64) = false := by rw [beq_eq_false_iff_ne];exact it.positive
      change (execute_BTYPE 36 (.Regidx 0) (.Regidx 6) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,z,ne,Bool.false_eq_true,if_false]
      all_goals rfl
  have front : At c data 252 t := (ready.phaseAt 252).atPC 252
  have keep : Registers c t (.copying dest cap i) := by
    simp (config := {decide := true}) [Registers,t,q,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,src,dst,left]
  obtain ⟨u,hu,ru,path⟩ := copyData it front keep
  exact ⟨u,hu,ru,route.cons path⟩

end Quic.HistoryReserve.RVBody
