import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Step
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

variable {data : Bytes} {dest cap : Nat}
open Sail.ConcurrencyInterfaceV1.PreSail

theorem stable.set {g : Guest} (h : stable g s) (r : Register) (v : RegisterType r)
    (changed : scratch r ∨ r ∈ saved) : stable g (setReg s r v) := by
  refine ⟨fun q nq ns => (h.1 q nq ns).trans (read_put_other _ _ _ _ ?_).symm,h.2,h.retains⟩
  exact fun eq => changed.elim (fun bad => nq (eq.symm ▸ bad)) (fun bad => ns (eq.symm ▸ bad))

theorem setupCopy (h : Invariant c (.setup dest cap) data s) :
    Reaches c s .setup (.copying dest cap 0) data := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r25,r19,r20,r22,r24,r21,r23,r5⟩ := regs
  let v := BitVec.ofNat 64 c.g.d.key.g.count
  let q := phase c s 248
  let a := setReg q .x6 v
  let t := setReg a .PC (Offset c.g.d.b.entry 248)
  have src : q.regs.get? .x22 = some v := (read_put_other _ _ _ _ (by decide)).trans r22
  have route : Route c s (events c.g.d.key .setup) t := by
    refine tick (c := c) (i := 246) (t := a) 83 (by decide) rfl (by decide) pc ready.stable
      248 (by decide +kernel) (Offset c.g.d.b.entry 248) rfl ?_ ?_ ?_
    · intro op hit;cases hit
    · have rd : (rX_bits (.Regidx 22)).run q = .ok v q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x22 _ src]
      have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
      change (execute_RTYPE (.Regidx 22) (.Regidx 0) (.Regidx 6) .ADD).run q =
        .ok (.Retire_Success ()) a
      simp only [execute_RTYPE,run_bind,run_pure,rd,z]
      erw [BitVec.zero_add]
      rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  refine finishBlock ?_ route trivial
  have st := ((ready.stable.set .nextPC (Offset c.g.d.b.entry 248) (by simp [scratch])).set
    .x6 v (by simp [scratch])).set .PC (Offset c.g.d.b.entry 248) (by simp [scratch])
  refine ⟨⟨ready.view,st,ready.frame,?_⟩,read_put _ _ _,?_⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide)).trans ready.sp))
  · simp (config := {decide := true}) [Registers,t,a,q,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,v,r25,r19,r20,r22,r24,r21,r23,r5]

end Quic.HistoryReserve.RVBody
