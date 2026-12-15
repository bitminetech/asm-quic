import Expected.QuicSetLossTimerRFCARM64PeerGate
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicRd8ARM64
import Proofs.QuicSetLossTimerRFCARM64AckGate
import Proofs.QuicSetLossTimerRFCARM64Amplification

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (observe)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

private def maskFlags (v : Word) (old : PState) : PState :=
  (evalLogical .W64 .ANDS v 8 old).2.getD old

private theorem maskZero (v : Word) (old : PState) :
    (maskFlags v old).z = decide (v &&& 8#64 = 0#64) := rfl

theorem peerPrefixRun : PeerPrefixExpected := by
  intro base s image running pc readServer readFlags
  let server := s.mem.read64 (serverAddress s)
  let flags := s.mem.read64 (peerFlagsAddress s)
  let c := (s.writeReg64 (.gpr 9) server).setPC (addr base 82)
  let d := c.setPC (addr base 83)
  let e := (d.writeReg64 (.gpr 9) flags).setPC (addr base 84)
  let f := (e.setPState (maskFlags flags e.pstate)).setPC (addr base 85)
  have minClear {trace final} (rest : Retired (program base) c trace final) :
      Retired (program base) s ((addr base 81, [(serverAddress s, 8)], []) :: trace) final := by
    refine fetchedAt ⟨81, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16))
      (by decide +kernel) ?_ (t := c) ?_ rest
    · simp [observe, Quic.PTOPeriod.ARM64.observe, serverAddress, ptr, pc]
    · change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
      rw [Quic.Rd8.ARM64.wordLoad base s 9 19 16 readServer]
      simp [c, server, serverAddress, ptr, pc, State.writeReg64, State.advancePC,
        State.setPC, addr, BitVec.add_assoc]
  by_cases client : server = 0#64
  · have isClient : s.mem.read64 (serverAddress s) = 0#64 := client
    have readConfirmed := readFlags isClient
    have clientPath {trace final} (rest : Retired (program base) f trace final) :
        Retired (program base) s ([(addr base 81, [(serverAddress s, 8)], []), (addr base 82, [], []),
          (addr base 83, [(peerFlagsAddress s, 8)], []), (addr base 84, [], [])] ++ trace) final := by
      refine minClear ?_
      refine fetchedAt ⟨82, by decide⟩ image running rfl
        (i := .cbz .W64 true (.gpr 9) 100) (by decide +kernel) rfl (t := d) ?_ ?_
      · have value : c.readReg64 (.gpr 9) = 0#64 := client
        simp only [Program.evalInst, execInstWithSvc, State.readReg]
        rw [value]
        simp only [beq_self_eq_true, if_true, bne_self_eq_false, Bool.false_eq_true, if_false]
        simp [c, d, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
      refine fetchedAt ⟨83, by decide⟩ image running rfl
        (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72))
        (by decide +kernel) rfl (t := e) ?_ ?_
      · have word := Quic.Rd8.ARM64.wordLoad base d 9 19 72 readConfirmed
        change (Quic.Rd8.ARM64.program base).evalInst _ _ = _
        rw [word]
        simp [c, d, e, flags, peerFlagsAddress, ptr, State.advancePC, State.setPC,
          State.setPState, State.writeReg64, State.writeReg, State.readReg64,
          RegFile.read, RegFile.write, addr, BitVec.add_assoc]
      refine fetchedAt ⟨84, by decide⟩ image running rfl
        (i := .logicalImm .W64 .ANDS .xzr (.gpr 9) 8) (by decide +kernel) rfl (t := f) ?_ rest
      simp [Program.evalInst, execInstWithSvc, execLogicalImm, maskFlags,
        State.readReg, State.readReg64, RegFile.read, RegFile.write,
        State.writeReg, State.writeReg64, evalLogical, e, f, State.advancePC,
        State.setPC, State.setPState, addr, BitVec.add_assoc]
    let t := f.setPC (addr base (if flags &&& 8#64 = 0#64 then 86 else 107))
    refine ⟨t, ?_, ?_, running, rfl, rfl, ?_⟩
    · rw [peerPrefix, if_neg (by simpa using isClient)]
      refine clientPath ?_
      refine fetchedAt ⟨85, by decide⟩ image running rfl (i := .bCond .NE 88)
        (by decide +kernel) rfl (t := t) ?_ (.done _)
      have bit : f.pstate.z = decide (flags &&& 8#64 = 0#64) := maskZero flags e.pstate
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds, bit]
      by_cases missing : flags &&& 8#64 = 0#64 <;>
        simp [missing, f, t, State.advancePC, State.setPC, State.setPState, addr, BitVec.add_assoc]
    · simp [peerUnconfirmed, isClient, t, State.setPC, flags]
    · intro reg ne9
      simp [t, f, e, d, c, ptr, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write, ne9]
  · have isServer : s.mem.read64 (serverAddress s) ≠ 0#64 := client
    have rejected : ¬peerUnconfirmed s := fun h => client h.1
    let t := c.setPC (addr base 107)
    refine ⟨t, ?_, ?_, running, rfl, rfl, ?_⟩
    · rw [peerPrefix, if_pos isServer, List.append_nil]
      refine minClear ?_
      refine fetchedAt ⟨82, by decide⟩ image running rfl
        (i := .cbz .W64 true (.gpr 9) 100) (by decide +kernel) rfl ?_ (.done _)
      have value : c.readReg64 (.gpr 9) ≠ 0#64 := client
      simp only [Program.evalInst, execInstWithSvc, State.readReg]
      have bit : (c.readReg64 (.gpr 9) == 0#64) = false := by
        exact beq_eq_false_iff_ne.mpr value
      rw [bit]
      simp
      simp [c, t, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
    · rw [if_neg rejected]
      rfl
    · intro reg ne9
      simp [t, c, ptr, State.setPC, State.setPState, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write, ne9]

theorem peerGate : PeerGateExpected := by
  intro base s image running pc readRole readFlags readAck
  obtain ⟨u, prefixRun, nextPC, uRunning, uMem, uSP, uRegs⟩ :=
    peerPrefixRun base s image running pc readRole readFlags
  by_cases unconfirmed : peerUnconfirmed s
  · have pcAck : u.pc = addr base 86 := by simpa only [unconfirmed, if_true] using nextPC
    have ackEq : ackAddress u = ackAddress s := by
      unfold ackAddress
      rw [uRegs 19 (by decide)]
    have canRead : u.mem.canRead (ackAddress u) 8 = true := by
      rw [uMem, ackEq]
      exact readAck unconfirmed
    obtain ⟨t, ackRun, after, tRunning, tMem, tSP, tRegs⟩ :=
      ackGate base u (uMem ▸ image) uRunning pcAck canRead
    refine ⟨t, ?_, ?_, tRunning, tMem.trans uMem, tSP.trans uSP, ?_⟩
    · simp only [peerGateTrace, unconfirmed, if_true]
      apply fetchedAppend prefixRun
      simpa only [ackEq] using ackRun
    · simpa only [unconfirmed, true_and, uMem, ackEq] using after
    · intro reg different
      exact (tRegs reg different).trans (uRegs reg different)
  · refine ⟨u, ?_, ?_, uRunning, uMem, uSP, uRegs⟩
    · simpa only [peerGateTrace, unconfirmed, if_false, List.append_nil] using prefixRun
    · simpa only [unconfirmed, false_and, if_false] using nextPC

end Quic.SetLossTimer.RFC9002.ARM64
