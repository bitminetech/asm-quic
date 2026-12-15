import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Link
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

variable {base want order : Nat}

theorem releaseTail (ok : selection c.g.d.l.resources = some (want,order,base))
    (h : At c (acquired c.g.d.a c.g.d.l.cap base want) 308 s)
    (state : s.regs.get? .x10 = some c.g.d.freeBuffers.state)
    (ptr : s.regs.get? .x11 = some c.g.d.freeBuffers.offset)
    (rq : HeapFree.Registered.offsetWord (mappedBytesView c.g.physical s) c.g.d.freeBuffers =
      payload c.g.d.a.historyBlock) :
    ∃ t, Invariant c .success (replacement c.g.d.l ok).bytes t ∧
      Route c s (cpu c.g.d.key 308 [] :: freeEvents c.g.d.key base want order) t ∧
      (freeEvents c.g.d.key base want order).length ≤ 2400 := by
  let link := HeapFree.Registered.returnPC c.g.d.freeLoad
  let q := invoke c s 312 c.g.d.b.release link
  obtain ⟨first,ready⟩ := freeCall h
  have a : q.regs.get? .x10 = some c.g.d.freeBuffers.state := by
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,state]
  have b : q.regs.get? .x11 = some c.g.d.freeBuffers.offset := by
    simp (config := {decide := true}) [q,invoke,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,ptr]
  have l : q.regs.get? .x1 = some link := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have sp : q.regs.get? .x2 = some c.g.d.freeBuffers.stack := ready.sp
  have args : releaseBuffers c q = c.g.d.freeBuffers := by
    simp only [releaseBuffers,reg,a,b,sp,l,Option.getD_some,c.loaded.entry.loaded.releasePC]
    rfl
  obtain ⟨t,out⟩ := runRelease (s := q) (read_put _ _ _) ready.stable a b sp l args ok ready.view.state rq
  have stack : t.regs.get? .x2 = some (frame c.g.d.b).base :=
    (out.frame.1 .x2 (by simp [ScratchRegister])).symm.trans ready.sp
  exact ⟨t,⟨⟨ready.view.afterRelease out.outside out.result,ready.stable.extend (restrictFrame out.frame),
    ready.frame.extend out.frame,stack⟩,out.pc.trans (congrArg some (freeLink c).2),trivial⟩,
    first.cons out.run,out.bound⟩

end Quic.HistoryReserve.RVBody
