import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Setup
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

theorem finishCopy {data : Bytes} {dest cap : Nat}
    (h : Invariant c (.copying dest cap (retained c.g.d.a).length) data s) :
    Reaches c s .finish (.publishing dest cap) data := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_,_,left⟩ := regs
  have countEq : c.g.d.key.g.count = (retained c.g.d.a).length := (scanCount c.g.d.l).1
  simp only [countEq,Nat.sub_self] at left
  let q := phase c s 252
  let a := setReg q .nextPC (Offset c.g.d.b.entry 284)
  let t := setReg a .PC (Offset c.g.d.b.entry 284)
  have sq : stable c.g q :=
    ready.stable.set .nextPC (Offset c.g.d.b.entry 252) (by simp [scratch])
  have route : Route c s (events c.g.d.key .finish) t := by
    refine tick (c := c) (i := 248) (t := a) 84 (by decide) rfl (by decide) pc ready.stable
      252 (by decide +kernel) (Offset c.g.d.b.entry 284) rfl ?_ ?_ (read_put _ _ _)
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 248) :=
        (read_put_other _ _ _ _ (by decide)).trans pc
      have src : q.regs.get? .x6 = some 0#64 := (read_put_other _ _ _ _ (by decide)).trans left
      have rd : (rX_bits (.Regidx 6)).run q = .ok 0#64 q := by
        simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ src]
      have z : (rX_bits (.Regidx 0)).run q = .ok 0#64 q := rfl
      have delta : Offset c.g.d.b.entry 248 + sign_extend (m := 64) (36 : BitVec 13) =
          Offset c.g.d.b.entry 284 := by
        change c.g.d.b.entry + 248#64 + 36#64 = c.g.d.b.entry + 284#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 284) (alignedCode c (by decide))
        (c.loaded.live q sq).2.1
      change (execute_BTYPE 36 (.Regidx 0) (.Regidx 6) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,z,beq_self_eq_true,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  refine finishBlock ?_ route trivial
  have st := (sq.set .nextPC (Offset c.g.d.b.entry 284) (by simp [scratch])).set .PC
    (Offset c.g.d.b.entry 284) (by simp [scratch])
  refine ⟨⟨ready.view,st,ready.frame,?_⟩,read_put _ _ _,?_⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide)).trans ready.sp))
  · simp (config := {decide := true}) [Registers,t,a,q,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆]

end Quic.HistoryReserve.RVBody
