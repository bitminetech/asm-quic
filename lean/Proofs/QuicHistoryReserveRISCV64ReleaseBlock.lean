import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Arguments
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

set_option linter.unusedSimpArgs false

theorem spillRegs (c : Call) (s : RAMMachine) (i : Nat) (v : Address) :
    (spill c s i v).regs = s.regs := rfl

theorem releaseBlock {base want order : Nat}
    (ok : selection c.g.d.l.resources = some (want,order,base))
    (h : Invariant c .release (acquired c.g.d.a c.g.d.l.cap base want) s) :
    Reaches c s (.release base want order) .success (replacement c.g.d.l ok).bytes := by
  obtain ⟨ready,pc,state,old⟩ := h
  have hs : At c (acquired c.g.d.a c.g.d.l.cap base want) 300 s := ⟨ready,pc⟩
  let x := BitVec.ofNat 64 c.g.d.key.g.old
  have val : x.toNat = payload c.g.d.a.historyBlock := by
    change (BitVec.ofNat 64 (payload c.g.d.a.historyBlock)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (oldFits c.g.d)]
  have f : ScratchSlot .linuxRV 128 := releaseSlot _
  obtain ⟨p₁,h₁⟩ := run300 hs (x := x) old
  obtain ⟨p₂,h₂⟩ := run302 h₁ (x := x) ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) f
  obtain ⟨p₃,h₃⟩ := run304 h₂ h₂.1.sp
  obtain ⟨p₄,h₄⟩ := run306 h₃ (x := c.g.d.b.state)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,spillRegs,state])
  have rq : HeapFree.Registered.offsetWord (mappedBytesView c.g.physical (spill c s 128 x))
      c.g.d.freeBuffers = payload c.g.d.a.historyBlock := (spillRead c s f x).trans val
  obtain ⟨t,ht,tail,bound⟩ := releaseTail ok h₄
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,spillRegs];try rfl) rq
  exact finishBlock ht (p₁.cons (p₂.cons (p₃.cons (p₄.cons tail)))) bound

end Quic.HistoryReserve.RVBody
