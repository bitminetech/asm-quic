import Proofs.QuicIdleResetRISCV64Scalar
import Proofs.QuicHistoryReserveScale
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64AllocTail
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Quic.IdleReset.RISCV64 (executeMul)
open Sail.ConcurrencyInterfaceV1.PreSail

def scaled (c : Call) (s : RAMMachine) :=
  let a := setReg (setReg (phase c s 194) .x5 24) .PC (Offset c.g.d.b.entry 194)
  setReg (setReg (phase c a 198) .x10 (BitVec.ofNat 64 (requestBytes c.g.d.a))) .PC (Offset c.g.d.b.entry 198)

theorem scaleRequest (h : At c c.g.d.a.readByte 192 s)
    (n : s.regs.get? .x6 = some (BitVec.ofNat 64 (c.g.d.key.g.slots+c.g.d.key.g.count))) :
    Route c s [cpu c.g.d.key 192 [],cpu c.g.d.key 194 []] (scaled c s) ∧
    At c c.g.d.a.readByte 198 (scaled c s) := by
  let a := setReg (setReg (phase c s 194) .x5 24) .PC (Offset c.g.d.b.entry 194)
  have first : Route c s [cpu c.g.d.key 192 []] a := by
    refine tick (c := c) (i := 192) (t := setReg (phase c s 194) .x5 24) 64
      (by decide) rfl (by decide) h.2 h.1.stable 194 (by decide +kernel) _ rfl ?_ ?_ ?_
    · intro op hit;cases hit
    · exact add_immediate 24 (.Regidx 0) (.Regidx 5) 0 rfl rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ha : At c c.g.d.a.readByte 194 a :=
    ((h.1.phaseAt 194).set .x5 24 (by simp [scratch]) (by decide)).atPC 194
  let q := phase c a 198
  let v := BitVec.ofNat 64 (c.g.d.key.g.slots+c.g.d.key.g.count)
  let x := BitVec.ofNat 64 (requestBytes c.g.d.a)
  have lhs : q.regs.get? .x6 = some v := by
    simp (config := {decide := true}) [q,a,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,v,n]
  have rhs : q.regs.get? .x5 = some (24#64) := by
    simp (config := {decide := true}) [q,a,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert]
  have rd : (rX_bits (.Regidx 6)).run q = .ok v q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ lhs]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok (24#64) q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ rhs]
  refine ⟨.append first (tick (c := c) (i := 194) (t := setReg q .x10 x) 65 (by decide) rfl
    (by decide) ha.2 ha.1.stable 198 (by decide +kernel) _ rfl ?_ ?_ ?_),
    ((ha.1.phaseAt 198).set .x10 x (by simp [scratch]) (by decide)).atPC 198⟩
  · intro op hit;cases hit
  · refine executeMul q (.Regidx 6) (.Regidx 5) (.Regidx 10) v 24 rd rd' _ ?_
    rw [show v * 24 = x from scaleBytes c.g.d];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.HistoryReserve.RVBody
