import Expected.QuicCopyRISCV64Loop
import Proofs.QuicCopyRISCV64RAM
import Init.Data.BitVec.Bitblast

noncomputable section
set_option maxRecDepth 4096
namespace Quic.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem pcIncrement (base : Address) (pc delta : Nat) :
    base + BitVec.ofNat 64 pc + BitVec.ofNat 64 delta = base + BitVec.ofNat 64 (pc + delta) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem otherViaSetPCs (s : RAMMachine) (pc : Address) (reg : Register)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) :
    (setPCs s pc).regs.get? reg = s.regs.get? reg := by
  simp [setPCs, read_put_other, notPC, notNextPC]

private theorem otherViaAdvance (s : RAMMachine) (pc : Address) (reg written : Register)
    (value : RegisterType written) (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC)
    (diff : reg ≠ written) :
    (advanceRegister s pc written value).regs.get? reg = s.regs.get? reg := by
  simp [advanceRegister, read_put_other, notPC, notNextPC, diff]

private theorem dstWordRegs (p : LoopInput) (map : LinuxMapping) (reg : Register)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) (diff : reg ≠ .x15) :
    (p.dstState map true).regs.get? reg = p.state.regs.get? reg := by
  simp [LoopInput.dstState, LoopInput.storeState, patchedWordRegs, read_put_other, notPC, notNextPC,
    otherViaAdvance, otherViaSetPCs, LoopInput.loadState, diff]

theorem wordIteration : WordIterationExpected := by
  intro p map ready
  have pc12 : p.entry + 12#64 + 4#64 = p.entry + 16#64 := pcIncrement p.entry 12 4
  have pc16 : p.entry + 16#64 + 2#64 = p.entry + 18#64 := pcIncrement p.entry 16 2
  have pc18 : p.entry + 18#64 + 2#64 = p.entry + 20#64 := pcIncrement p.entry 18 2
  have pc20 : p.entry + 20#64 + 2#64 = p.entry + 22#64 := pcIncrement p.entry 20 2
  have pc22 : p.entry + 22#64 + 2#64 = p.entry + 24#64 := pcIncrement p.entry 22 2
  have pc24 : p.entry + 24#64 + 2#64 = p.entry + 26#64 := pcIncrement p.entry 24 2
  have pc26 : p.entry + 26#64 + (-14 : Address) = p.entry + 12#64 := by bv_omega
  have skip : ¬ p.remaining.toNat < (8 : Address).toNat := by
    exact Nat.not_lt.mpr ready.enough
  have guard : fetchedStep.run p.state = .ok true (p.loadState true) := by
    have h := branch.2.1 map p.state (p.entry + 12#64) p.remaining 8 ready.guardLive ready.count ready.width ready.exitEven
    simpa only [skip, decide_false, branchResult, Bool.false_eq_true, if_false, pc12,
      LoopInput.loadState, if_true, setPCs] using h
  have load : fetchedStep.run (p.loadState true) = .ok true (p.storeState map true) := by
    have source : (p.loadState true).regs.get? .x11 = some p.src :=
      (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.src
    have read := mappedRead.1 map _ _ p.src 16 .x11 rfl (.inr ⟨rfl, rfl⟩)
      ready.loadLive source ready.srcAligned
    have result := read (by simpa only [pc16] using ready.readable)
    simpa only [pc16, if_false, LoopInput.storeState, if_true, LoopInput.transferred, advanceRegister] using result
  have store : fetchedStep.run (p.storeState map true) = .ok true (p.dstState map true) := by
    have pointer : (p.storeState map true).regs.get? .x10 = some p.dst :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst)
    have word : (p.storeState map true).regs.get? .x15 = some (p.transferred map true) := by
      unfold LoopInput.storeState advanceRegister
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have write := mappedWrite.1 map _ _ p.dst p.physical _ ready.storeLive pointer word ready.dstAligned
    have result := write (by simpa only [pc18] using ready.writable)
    simpa only [pc18, LoopInput.dstState, if_true] using result
  have moveDst : fetchedStep.run (p.dstState map true) = .ok true (p.srcState map true) := by
    have value := (dstWordRegs p map .x10 (by decide) (by decide) (by decide)).trans ready.dst
    have result := advance map _ _ p.dst 8 20 .x10 rfl .dstWord ready.dstLive.atPC value
      ready.dstLive.aligned (zca_enabled _ ready.dstLive.misa)
      (landing_pads_disabled _ ready.dstLive.user
        (user_landing_disabled _ ready.dstLive.misa ready.dstLive.supervisor ready.dstLive.machine))
      ready.dstLive.image
    simpa only [pc20, LoopInput.srcState, if_true, advanceRegister] using result
  have moveSrc : fetchedStep.run (p.srcState map true) = .ok true (p.countState map true) := by
    have value : (p.srcState map true).regs.get? .x11 = some p.src :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((dstWordRegs p map .x11 (by decide) (by decide) (by decide)).trans ready.src)
    have result := advance map _ _ p.src 8 22 .x11 rfl .srcWord ready.srcLive.atPC value
      ready.srcLive.aligned (zca_enabled _ ready.srcLive.misa)
      (landing_pads_disabled _ ready.srcLive.user
        (user_landing_disabled _ ready.srcLive.misa ready.srcLive.supervisor ready.srcLive.machine))
      ready.srcLive.image
    simpa only [pc22, LoopInput.countState, if_true, advanceRegister] using result
  have decrease : fetchedStep.run (p.countState map true) = .ok true (p.jumpState map true) := by
    have value : (p.countState map true).regs.get? .x12 = some p.remaining :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((dstWordRegs p map .x12 (by decide) (by decide) (by decide)).trans ready.count))
    have result := advance map _ _ p.remaining (-8) 24 .x12 rfl .countWord ready.countLive.atPC value
      ready.countLive.aligned (zca_enabled _ ready.countLive.misa)
      (landing_pads_disabled _ ready.countLive.user
        (user_landing_disabled _ ready.countLive.misa ready.countLive.supervisor ready.countLive.machine))
      ready.countLive.image
    simpa only [pc24, LoopInput.jumpState, if_true, advanceRegister] using result
  have back : fetchedStep.run (p.jumpState map true) = .ok true (p.loopState map true) := by
    have even : Sail.BitVec.access (p.entry + 26#64 + (-14 : Address)) 0 = 0#1 := by
      rw [pc26]
      exact ready.loopEven
    have result := backwardJump map (p.jumpState map true) (p.entry + 26#64) 26 (-14)
      (.inl ⟨rfl, rfl⟩) ready.jumpLive even
    rw [pc26] at result
    exact result
  exact .step guard (.step load (.step store (.step moveDst (.step moveSrc (.step decrease (.step back (.done _)))))))

private theorem dstByteRegs (p : LoopInput) (map : LinuxMapping) (reg : Register)
    (notPC : reg ≠ .PC) (notNextPC : reg ≠ .nextPC) (diff : reg ≠ .x15) :
    (p.dstState map false).regs.get? reg = p.state.regs.get? reg := by
  simp [LoopInput.dstState, LoopInput.storeState, patchRAM, read_put_other, notPC, notNextPC,
    otherViaAdvance, otherViaSetPCs, LoopInput.loadState, diff]

theorem byteIteration : ByteIterationExpected := by
  intro p map ready
  have pc28 : p.entry + 28#64 + 2#64 = p.entry + 30#64 := pcIncrement p.entry 28 2
  have pc30 : p.entry + 30#64 + 4#64 = p.entry + 34#64 := pcIncrement p.entry 30 4
  have pc34 : p.entry + 34#64 + 4#64 = p.entry + 38#64 := pcIncrement p.entry 34 4
  have pc38 : p.entry + 38#64 + 2#64 = p.entry + 40#64 := pcIncrement p.entry 38 2
  have pc40 : p.entry + 40#64 + 2#64 = p.entry + 42#64 := pcIncrement p.entry 40 2
  have pc42 : p.entry + 42#64 + 2#64 = p.entry + 44#64 := pcIncrement p.entry 42 2
  have pc44 : p.entry + 44#64 + (-16 : Address) = p.entry + 28#64 := by bv_omega
  have skip : (p.remaining == 0) = false := by simpa using ready.enough
  have guard : fetchedStep.run p.state = .ok true (p.loadState false) := by
    have h := branch.2.2 map p.state (p.entry + 28#64) p.remaining ready.guardLive ready.count ready.exitEven
    simpa only [skip, branchResult, Bool.false_eq_true, if_false, pc28,
      LoopInput.loadState, setPCs] using h
  have load : fetchedStep.run (p.loadState false) = .ok true (p.storeState map false) := by
    have source : (p.loadState false).regs.get? .x11 = some p.src :=
      (otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.src
    have read := mappedRead.2 map _ _ p.src ready.loadLive source
    have result := read (by simpa only [pc30] using ready.readable)
    simpa only [pc30, if_false, LoopInput.storeState, LoopInput.transferred, advanceRegister] using result
  have store : fetchedStep.run (p.storeState map false) = .ok true (p.dstState map false) := by
    have pointer : (p.storeState map false).regs.get? .x10 = some p.dst :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaSetPCs _ _ _ (by decide) (by decide)).trans ready.dst)
    have word : (p.storeState map false).regs.get? .x15 = some (p.transferred map false) := by
      unfold LoopInput.storeState advanceRegister
      exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have write := mappedWrite.2 map _ _ p.dst p.physical _ ready.storeLive pointer word
    have result := write (by simpa only [pc34] using ready.writable)
    simpa only [pc34, LoopInput.dstState, if_false] using result
  have moveDst : fetchedStep.run (p.dstState map false) = .ok true (p.srcState map false) := by
    have value := (dstByteRegs p map .x10 (by decide) (by decide) (by decide)).trans ready.dst
    have result := advance map _ _ p.dst 1 38 .x10 rfl .dstByte ready.dstLive.atPC value
      ready.dstLive.aligned (zca_enabled _ ready.dstLive.misa)
      (landing_pads_disabled _ ready.dstLive.user
        (user_landing_disabled _ ready.dstLive.misa ready.dstLive.supervisor ready.dstLive.machine))
      ready.dstLive.image
    simpa only [pc38, LoopInput.srcState, if_false, advanceRegister] using result
  have moveSrc : fetchedStep.run (p.srcState map false) = .ok true (p.countState map false) := by
    have value : (p.srcState map false).regs.get? .x11 = some p.src :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((dstByteRegs p map .x11 (by decide) (by decide) (by decide)).trans ready.src)
    have result := advance map _ _ p.src 1 40 .x11 rfl .srcByte ready.srcLive.atPC value
      ready.srcLive.aligned (zca_enabled _ ready.srcLive.misa)
      (landing_pads_disabled _ ready.srcLive.user
        (user_landing_disabled _ ready.srcLive.misa ready.srcLive.supervisor ready.srcLive.machine))
      ready.srcLive.image
    simpa only [pc40, LoopInput.countState, if_false, advanceRegister] using result
  have decrease : fetchedStep.run (p.countState map false) = .ok true (p.jumpState map false) := by
    have value : (p.countState map false).regs.get? .x12 = some p.remaining :=
      (otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherViaAdvance _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((dstByteRegs p map .x12 (by decide) (by decide) (by decide)).trans ready.count))
    have result := advance map _ _ p.remaining (-1) 42 .x12 rfl .countByte ready.countLive.atPC value
      ready.countLive.aligned (zca_enabled _ ready.countLive.misa)
      (landing_pads_disabled _ ready.countLive.user
        (user_landing_disabled _ ready.countLive.misa ready.countLive.supervisor ready.countLive.machine))
      ready.countLive.image
    simpa only [pc42, LoopInput.jumpState, if_false, advanceRegister] using result
  have back : fetchedStep.run (p.jumpState map false) = .ok true (p.loopState map false) := by
    have even : Sail.BitVec.access (p.entry + 44#64 + (-16 : Address)) 0 = 0#1 := by
      rw [pc44]
      exact ready.loopEven
    have result := backwardJump map (p.jumpState map false) (p.entry + 44#64) 44 (-16)
      (.inr ⟨rfl, rfl⟩) ready.jumpLive even
    rw [pc44] at result
    exact result
  exact .step guard (.step load (.step store (.step moveDst (.step moveSrc (.step decrease (.step back (.done _)))))))

end Quic.Copy.RISCV64
