import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Exit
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
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run312 {data : Bytes} (h : At c data 312 s) :
    let t := setReg (setReg (phase c s 314) .x10 (0#64)) .PC (Offset c.g.d.b.entry 314)
    Route c s [cpu c.g.d.key 312 []] t ∧ At c data 314 t := by
  let q := phase c s 314
  refine ⟨tick (c := c) (i := 312) (t := setReg q .x10 (0#64)) 104 (by decide) rfl
    (by decide) h.2 h.1.stable 314 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 0 (.Regidx 0) (.Regidx 10) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 314).set .x10 (0#64) (by simp [scratch,saved]) (by decide)).atPC 314

theorem run314 {data : Bytes} (h : At c data 314 s) :
    let t := setReg (phase c (phase c s 316) 318) .PC (Offset c.g.d.b.entry 318)
    Route c s [cpu c.g.d.key 314 []] t ∧ At c data 318 t := by
  let q := phase c s 316
  refine ⟨tick (c := c) (i := 314) (t := phase c q 318) 105 (by decide) rfl
    (by decide) h.2 h.1.stable 316 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),?_⟩
  · intro op hit;cases hit
  · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 314) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have delta : Offset c.g.d.b.entry 314 + sign_extend (m := 64) (4 : BitVec 21) =
        Offset c.g.d.b.entry 318 := by
      change c.g.d.b.entry + 314#64 + (4#64) = c.g.d.b.entry + 318#64
      bv_omega
    have permit := permit_jump q (Offset c.g.d.b.entry 318) (alignedCode c (by decide))
      (c.loaded.live q (h.1.phaseAt 316).stable).2.1
    have next : q.regs.get? .nextPC = some (Offset c.g.d.b.entry 316) := read_put _ _ _
    change (execute_JAL (4) (.Regidx 0)).run q = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact ((h.1.phaseAt 316).phaseAt 318).atPC 318

theorem run316 {data : Bytes} (h : At c data 316 s) :
    let t := setReg (setReg (phase c s 318) .x10 (1#64)) .PC (Offset c.g.d.b.entry 318)
    Route c s [cpu c.g.d.key 316 []] t ∧ At c data 318 t := by
  let q := phase c s 318
  refine ⟨tick (c := c) (i := 316) (t := setReg q .x10 (1#64)) 106 (by decide) rfl
    (by decide) h.2 h.1.stable 318 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 1 (.Regidx 0) (.Regidx 10) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 318).set .x10 (1#64) (by simp [scratch,saved]) (by decide)).atPC 318

theorem success {data : Bytes} (inv : Invariant c .success data s) :
    Reaches c s .success (.returned 0) data := by
  have h : At c data 312 s := ⟨inv.1,inv.2.1⟩
  obtain ⟨p,hq⟩ := run312 h
  obtain ⟨b,hb⟩ := run314 hq
  obtain ⟨t,done,last⟩ := exitBlock (status := 0) hb (by
    simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert])
  exact finishBlock done (p.cons (b.cons last)) trivial

theorem failure (inv : Invariant c .failure c.g.d.a.readByte s) :
    Reaches c s .failure (.returned 1) c.g.d.a.readByte := by
  have h : At c c.g.d.a.readByte 316 s := ⟨inv.1,inv.2.1⟩
  obtain ⟨p,hq⟩ := run316 h
  obtain ⟨t,done,last⟩ := exitBlock (status := 1) hq (by
    simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,Std.ExtDHashMap.get?_insert])
  exact finishBlock done (p.cons last) trivial

end Quic.HistoryReserve.RVBody
