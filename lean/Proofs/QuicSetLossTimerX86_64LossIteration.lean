import Expected.QuicSetLossTimerX86_64LossIteration
import Expected.QuicSetLossTimerX86_64LookupMemory
import Proofs.QuicSetLossTimerX86_64LossRead
import Proofs.QuicSetLossTimerX86_64Space

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.X86_64 (address)
open Quic.CloseTimer.X86_64 (foldRead subApart read_write_word)

set_option maxRecDepth 4096

theorem lookupMemory_frame (base : Val) (probe : Bool) (s : Cpu) (region : Val) (width : Nat)
    (frame : apart region width (s.regs.rsp - 8) 24) :
    ∀ i, i < width → (lookupMemory base probe s).read (address region i) = s.mem.read (address region i) := by
  let stack := s.regs.rsp - 8
  have indexAt : stack + BitVec.ofNat 64 8 = s.regs.rsp := by unfold stack; bv_omega
  have outputAt : stack + BitVec.ofNat 64 16 = s.regs.rsp + 8#64 := by unfold stack; bv_omega
  have slot (j : Nat) (hj : j + 8 ≤ 24) : apart region width (stack + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart frame (i := 0) (j := j)
      (m := width) (n := 8) (by omega) hj
  apply foldRead (lookupWrites base probe s) region width s.mem
  intro p hp
  simp [lookupWrites] at hp
  rcases hp with rfl | rfl | rfl
  · rw [← indexAt]
    exact slot 8 (by decide)
  · simpa only [BitVec.add_zero] using slot 0 (by decide)
  · rw [← outputAt]
    exact slot 16 (by decide)

theorem afterLookup_frame (base : Val) (s : Cpu) (region : Val) (width : Nat)
    (frame : apart region width (s.regs.rsp - 8) 24) :
    ∀ i, i < width → (afterLookup base s).read (address region i) = s.mem.read (address region i) :=
  lookupMemory_frame base false s region width frame

theorem loss_iteration_with_ambient :
  ∀ base s, LossIterationEntry base s →
    let loss := s.mem.readSize .q (lossAddress s)
    ∃ trace t, LinkedFetched base s trace t ∧
      trace.length = (if loss.toNat < s.regs.r12.toNat then 20 else 19) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp + 1 ∧
      t.regs.r12 = earlier loss s.regs.r12 ∧ t.mem = afterLookup base s ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s e
  obtain ⟨timer, leaf, u, v, fetched, leafRun, firstLen, vPC, vRsp, vLive, _, nv, vMem, vAmbient⟩ :=
    lookup_return_with_ambient base false s e.toLookupEntry
  have vMem' : v.mem = afterLookup base s := vMem
  have vRBX : v.regs.rbx = s.regs.rbx := congrArg (·.1) nv
  have vRBP : v.regs.rbp = s.regs.rbp := congrArg (·.2.1) nv
  have vR12 : v.regs.r12 = s.regs.r12 := congrArg (·.2.2.1) nv
  have vImg : memoryImage base v.mem = image := by
    rw [vMem', ← e.timerImage]
    unfold memoryImage
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (afterLookup_frame base s base image.length e.timerFrame i (List.mem_range.mp hi))
  have vOut : v.mem.readSize .q (v.regs.rsp + 8) = Quic.Space.Registered.result s.regs.rbp := by
    rw [vMem, vRsp]
    exact read_write_word _ _ _
  have vSpace : spaceAddress v + spaceLossOffset = lossAddress s := by
    unfold spaceAddress lossAddress
    rw [vRBX, vOut]
  have vLoss : v.mem.readSize .q (spaceAddress v + spaceLossOffset) = s.mem.readSize .q (lossAddress s) := by
    rw [vSpace, vMem']
    apply Mem.readN_congr
    exact afterLookup_frame base s (lossAddress s) 8 e.lossFrame
  obtain ⟨tail, t, tailRun, tailLen, tPC, tLive, tRegs, tMem, tAmbient⟩ :=
    loss_tail_with_ambient base v vLive vPC vImg e.branch e.again
  refine ⟨timer ++ (leaf ++ (tail ++ [])), t,
    .timer fetched (.space leafRun (.timer tailRun (.done _))), ?_, ?_, tLive, ?_, ?_, ?_, ?_, tMem.trans vMem', tAmbient.trans vAmbient⟩
  · simp only [List.length_append, List.length_nil, Nat.add_zero]
    rw [← Nat.add_assoc, firstLen, tailLen, vLoss, vR12]
    split <;> rfl
  · rw [tPC, vRBP]
  · rw [tRegs]
    exact vRsp
  · rw [tRegs]
    exact vRBX
  · rw [tRegs]
    exact congrArg (· + 1) vRBP
  · rw [tRegs]
    change earlier (v.mem.readSize .q (spaceAddress v + spaceLossOffset)) v.regs.r12 = _
    rw [vLoss, vR12]

theorem loss_iteration_equal : LossIterationExpected := by
  intro base s entry
  obtain ⟨trace, t, run, timing, pc, alive, sp, conn, index, value, mem, _⟩ := loss_iteration_with_ambient base s entry
  exact ⟨trace, t, run, timing, pc, alive, sp, conn, index, value, mem⟩

end Quic.SetLossTimer.X86_64
