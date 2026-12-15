import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64ReleaseBlock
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

theorem allocTail (h : At c c.g.d.a.readByte 206 s)
    (state : s.regs.get? .x10 = some c.g.d.allocBuffers.state)
    (ptr : s.regs.get? .x11 = some c.g.d.allocBuffers.requested)
    (outPtr : s.regs.get? .x12 = some c.g.d.allocBuffers.payload)
    (r1 : s.regs.get? .x25 = some (c.g.d.b.state))
    (r2 : s.regs.get? .x19 = some (Offset c.g.d.b.state (c.g.d.key.g.trailer)))
    (r3 : s.regs.get? .x20 = some (BitVec.ofNat 64 (c.g.d.key.g.old)))
    (r4 : s.regs.get? .x22 = some (BitVec.ofNat 64 (c.g.d.key.g.count)))
    (r5 : s.regs.get? .x23 = some (Offset c.g.d.b.state (c.g.d.key.g.source)))
    (rq : HeapAlloc.Registered.requestWord (mappedBytesView c.g.physical s) c.g.d.allocBuffers =
      requestBytes c.g.d.a) :
    ∃ t, Invariant c .allocated ((response c.g.d.a).after c.g.d.a.readByte) t ∧
      Route c s (cpu c.g.d.key 206 [] :: allocEvents c.g.d.key) t ∧
      (allocEvents c.g.d.key).length ≤ 1400 := by
  let link := HeapAlloc.Registered.returnPC c.g.d.allocLoad
  let q := invoke c s 210 c.g.d.b.allocator link
  obtain ⟨first,ready⟩ := allocCall h
  have a0 : q.regs.get? .x10 = some c.g.d.allocBuffers.state := by
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,state]
  have a1 : q.regs.get? .x11 = some c.g.d.allocBuffers.requested := by
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ptr]
  have a2 : q.regs.get? .x12 = some c.g.d.allocBuffers.payload := by
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,outPtr]
  have l : q.regs.get? .x1 = some link := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have sp : q.regs.get? .x2 = some c.g.d.allocBuffers.stack := ready.sp
  have args : HeapAlloc.RISCV64.buffers c.g.d.allocLoad.actualEntry (allocInvocation c q) =
      c.g.d.allocBuffers := by
    simp only [HeapAlloc.RISCV64.buffers,allocInvocation,HeapAlloc.RISCV64.reg,a0,a1,a2,sp,l,
      Option.getD_some,c.loaded.entry.loaded.allocatorPC]
    rfl
  obtain ⟨t,out⟩ := runAllocator (s := q) (read_put _ _ _) ready.stable a0 a1 a2 sp l args ready.view.state rq
  have stack : t.regs.get? .x2 = some (frame c.g.d.b).base :=
    (out.frame.1 .x2 (by simp [ScratchRegister])).symm.trans ready.sp
  refine ⟨t,⟨⟨ready.view.afterAlloc out.memory out.result,ready.stable.extend (restrictFrame out.frame),
    ready.frame.extend out.frame,stack⟩,out.pc.trans (congrArg some (allocLink c).2),
    ?_,?_,?_,?_,?_,out.payload⟩,first.cons out.run,out.bound⟩
  · rw [← out.frame.1 .x25 (by simp [ScratchRegister])]
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r1]
  · rw [← out.frame.1 .x19 (by simp [ScratchRegister])]
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r2]
  · rw [← out.frame.1 .x20 (by simp [ScratchRegister])]
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r3]
  · rw [← out.frame.1 .x22 (by simp [ScratchRegister])]
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r4]
  · rw [← out.frame.1 .x23 (by simp [ScratchRegister])]
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r5]

end Quic.HistoryReserve.RVBody
