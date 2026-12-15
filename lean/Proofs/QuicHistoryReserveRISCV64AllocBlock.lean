import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Scale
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
set_option linter.unusedSimpArgs false

theorem run198 {data : Bytes} {x : Address}
    (h : At c data 198 s)
    (src : s.regs.get? .x10 = some x)
    (fit : ScratchSlot .linuxRV 112) :
    let t := setReg (spill c (phase c s 200) 112 x) .PC (Offset c.g.d.b.entry 200)
    Route c s [cpu c.g.d.key 198 [(.write,Offset (frame c.g.d.b).base 112,8)]] t ∧ At c data 200 t := by
  let q := phase c s 200
  have ready := h.1.phaseAt 200
  have access : canWrite c.g.d.b (Offset (frame c.g.d.b).base 112) 8 := spillSafe c fit
  have ptr := h.1.sp
  have get : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have get' : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 10)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ get']
  refine ⟨tick (c := c) (i := 198) (t := spill c (phase c s 200) 112 x) 66 (by decide) rfl
    (by decide) h.2 h.1.stable 200 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 112,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · have effect := storeWord c ready.stable 112 (.Regidx 2) (.Regidx 10) (frame c.g.d.b).base x rd value access (slotAlign c.g.d (i := 112) (by decide) (by decide))
    rw [show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at effect
    exact effect
  · exact read_put _ _ _
  · exact (ready.spilled fit x).atPC 200

theorem run200 {data : Bytes} {x : Address} (h : At c data 200 s)
    (ptr : s.regs.get? .x25 = some x) :
    let t := setReg (setReg (phase c s 202) .x10 x) .PC (Offset c.g.d.b.entry 202)
    Route c s [cpu c.g.d.key 200 []] t ∧ At c data 202 t := by
  let q := phase c s 202
  have get : q.regs.get? .x25 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 25)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ get]
  refine ⟨tick (c := c) (i := 200) (t := setReg q .x10 x) 67 (by decide) rfl
    (by decide) h.2 h.1.stable 202 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 25) (.Regidx 0) (.Regidx 10) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 202).set .x10 x (by simp [scratch,saved]) (by decide)).atPC 202

theorem run202 {data : Bytes} {x : Address} (h : At c data 202 s)
    (ptr : s.regs.get? .x2 = some x) :
    let t := setReg (setReg (phase c s 204) .x11 (x+112)) .PC (Offset c.g.d.b.entry 204)
    Route c s [cpu c.g.d.key 202 []] t ∧ At c data 204 t := by
  let q := phase c s 204
  have get : q.regs.get? .x2 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  refine ⟨tick (c := c) (i := 202) (t := setReg q .x11 (x+112)) 68 (by decide) rfl
    (by decide) h.2 h.1.stable 204 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 112 (.Regidx 2) (.Regidx 11) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 204).set .x11 (x+112) (by simp [scratch,saved]) (by decide)).atPC 204

theorem run204 {data : Bytes} {x : Address} (h : At c data 204 s)
    (ptr : s.regs.get? .x2 = some x) :
    let t := setReg (setReg (phase c s 206) .x12 (x+120)) .PC (Offset c.g.d.b.entry 206)
    Route c s [cpu c.g.d.key 204 []] t ∧ At c data 206 t := by
  let q := phase c s 206
  have get : q.regs.get? .x2 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  refine ⟨tick (c := c) (i := 204) (t := setReg q .x12 (x+120)) 69 (by decide) rfl
    (by decide) h.2 h.1.stable 206 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 120 (.Regidx 2) (.Regidx 12) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 206).set .x12 (x+120) (by simp [scratch,saved]) (by decide)).atPC 206

theorem allocateBlock (small : c.g.d.a.requestSlots ≤ c.g.d.a.heap.bytes)
    (h : Invariant c .allocate c.g.d.a.readByte s) :
    Reaches c s .allocate .allocated ((response c.g.d.a).after c.g.d.a.readByte) := by
  obtain ⟨ready,pc,state,_,trailer,old,_,count,src,n⟩ := h
  have hs : At c c.g.d.a.readByte 192 s := ⟨ready,pc⟩
  let x := BitVec.ofNat 64 (requestBytes c.g.d.a)
  have f : ScratchSlot .linuxRV 112 := argumentSlot _
  obtain ⟨p₀,h₀⟩ := scaleRequest hs n
  obtain ⟨p₁,h₁⟩ := run198 h₀ (x := x) ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) f
  obtain ⟨p₂,h₂⟩ := run200 h₁ (x := c.g.d.b.state)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,spillRegs,scaled,state])
  obtain ⟨p₃,h₃⟩ := run202 h₂ h₂.1.sp
  obtain ⟨p₄,h₄⟩ := run204 h₃ h₃.1.sp
  have req : HeapAlloc.Registered.requestWord (mappedBytesView c.g.physical (spill c s 112 x))
      c.g.d.allocBuffers = requestBytes c.g.d.a := (spillRead c s f x).trans (scaledFits _ small)
  have result := allocTail h₄
  have tail : ∃ t, Invariant c .allocated ((response c.g.d.a).after c.g.d.a.readByte) t ∧
      Route c s (events c.g.d.key .allocate) t ∧ (allocEvents c.g.d.key).length ≤ 1400 := by
    obtain ⟨t,ht,tail,bound⟩ := result
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled,state];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled,trailer];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled,old];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled,count];try rfl)
      (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,spillRegs,scaled,src];try rfl) req
    have path := Route.append p₀ (p₁.cons (p₂.cons (p₃.cons (p₄.cons tail))))
    exact ⟨t,ht,path,bound⟩
  obtain ⟨t,ht,path,bound⟩ := tail
  exact finishBlock ht path bound

end Quic.HistoryReserve.RVBody
