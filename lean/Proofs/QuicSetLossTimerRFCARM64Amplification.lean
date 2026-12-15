import Expected.QuicSetLossTimerRFCARM64Amplification
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicSetLossTimerRFCARM64CreditRun
import Proofs.QuicRd8ARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event observe)
set_option maxRecDepth 5000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem amplificationPrefix : AmplificationPrefixExpected := by
  intro base s image running pc conn role flags readRole readFlags
  let a := (s.writeReg64 (.gpr 9) role).setPC (addr base 27)
  have roleFetch {trace final} (rest : Retired (program base) a trace final) :
      Retired (program base) s ((addr base 26, [(conn + roleOffset, 8)], []) :: trace) final := by
    refine fetchedAt ⟨26, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)) (by decide +kernel) ?_ (t := a) ?_ rest
    · simp [observe, Quic.PTOPeriod.ARM64.observe, conn, roleOffset, ptr, pc]
    · rw [show (program base).evalInst _ s = (Quic.Rd8.ARM64.program base).evalInst _ s from rfl]
      rw [Quic.Rd8.ARM64.wordLoad base s 9 19 16 readRole]
      simp [a, role, conn, roleOffset, ptr, pc, State.writeReg64, State.advancePC,
        State.setPC, addr, BitVec.add_assoc]
  have roleReg : a.readReg64 (.gpr 9) = role := by
    simp [a, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  by_cases client : role = 0#64
  · let t := a.setPC (addr base 40)
    refine ⟨t, ?_, ?_, running, rfl, rfl, ?_⟩
    · change Retired (program base) s (amplificationPrefixTrace base conn role) t
      simp [amplificationPrefixTrace, client]
      refine roleFetch ?_
      refine fetchedAt ⟨27, by decide⟩ image running rfl
        (i := .cbz .W64 false (.gpr 9) 52) (by decide +kernel) rfl (t := t) ?_ (.done _)
      simp [Program.evalInst, execInstWithSvc, State.readReg, roleReg, client, a, t, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        State.setPC, addr, BitVec.add_assoc]
    · change t.pc = addr base (if role = 0 ∨ flags.getLsbD 5 = true then 40 else 30)
      simp [t, State.setPC, client] <;> rfl
    · intro reg n9
      simp [t, a, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, n9]
  · let b := a.setPC (addr base 28)
    let c := (b.writeReg64 (.gpr 9) flags).setPC (addr base 29)
    let t := c.setPC (addr base (if flags.getLsbD 5 then 40 else 30))
    have bConn : b.readReg64 (.gpr 19) = conn := by
      simp [b, a, conn, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    have cFlag : c.readReg64 (.gpr 9) = flags := by
      simp [c, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    refine ⟨t, ?_, ?_, running, rfl, rfl, ?_⟩
    · change Retired (program base) s (amplificationPrefixTrace base conn role) t
      simp [amplificationPrefixTrace, client]
      refine roleFetch ?_
      refine fetchedAt ⟨27, by decide⟩ image running rfl
        (i := .cbz .W64 false (.gpr 9) 52) (by decide +kernel) rfl (t := b) ?_ ?_
      · simp [Program.evalInst, execInstWithSvc, State.readReg, roleReg, client, a, b, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
          State.setPC, State.advancePC, addr, BitVec.add_assoc]
      refine fetchedAt ⟨28, by decide⟩ image running rfl
        (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72)) (by decide +kernel) ?_ (t := c) ?_ ?_
      · change (addr base 28, [(b.readReg64 (.gpr 19) + 72, 8)], []) = _
        rw [bConn]
        rfl
      · have readable : b.mem.canRead (b.readReg64 (.gpr 19) + 72) 8 = true := by
          rw [bConn]
          exact readFlags client
        rw [show (program base).evalInst _ b = (Quic.Rd8.ARM64.program base).evalInst _ b from rfl]
        rw [Quic.Rd8.ARM64.wordLoad base b 9 19 72 readable, bConn]
        simp [c, b, a, flags, flagsOffset, State.writeReg64, State.advancePC, State.setPC, addr, BitVec.add_assoc]
      refine fetchedAt ⟨29, by decide⟩ image running rfl
        (i := .tbz .W32 true (.gpr 9) 5 44) (by decide +kernel) rfl (t := t) ?_ (.done _)
      cases h : flags[5] <;>
        simp [Program.evalInst, execInstWithSvc, State.readReg, cFlag, h, c, t, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
          State.setPC, State.advancePC, addr, BitVec.add_assoc, State.readReg32]
    · change t.pc = addr base (if role = 0 ∨ flags.getLsbD 5 = true then 40 else 30)
      simp [t, State.setPC, client] <;> rfl
    · intro reg n9
      simp [t, c, b, a, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, n9]

theorem fetchedAppend {p : Program} {s u t : State} {first last : List Event}
    (prefixRun : Retired p s first u) (suffixRun : Retired p u last t) :
    Retired p s (first ++ last) t := by
  induction prefixRun with
  | done => exact suffixRun
  | next running encoded stable _ ih => exact .next running encoded stable (ih suffixRun)

theorem amplificationGate : AmplificationExpected := by
  intro base s image running pc conn i readRole readFlags readCounts
  let role := i.recovery.role
  let flags := i.recovery.flags
  obtain ⟨u, prefixRun, prefixPC, uRunning, uMem, uSP, uRegs⟩ :=
    amplificationPrefix base s image running pc readRole readFlags
  have connU : ptr u 19 = conn := uRegs 19 (by decide)
  change u.pc = addr base (if role = 0 ∨ flags.getLsbD 5 = true then 40 else 30) at prefixPC
  by_cases bypass : role = 0 ∨ flags.getLsbD 5 = true
  · have target : u.pc = addr base 40 := by simpa only [bypass, if_true] using prefixPC
    have openGate : ¬ amplificationBlocked i := by
      rcases bypass with client | validated
      · simp [amplificationBlocked, show i.recovery.role = 0 from client]
      · intro h
        exact Bool.noConfusion (validated.symm.trans h.2.1)
    refine ⟨u, ?_, ?_, uRunning, uMem, uSP, ?_⟩
    · change Retired (program base) s (amplificationTrace base conn role flags) u
      simpa only [amplificationTrace, bypass, if_true, List.append_nil] using prefixRun
    · simpa only [openGate, if_false] using target
    · intro reg keep
      exact uRegs reg (by bv_omega)
  · have roleNZ : role ≠ 0 := fun h => bypass (Or.inl h)
    have invalid : flags.getLsbD 5 = false := Bool.eq_false_iff.mpr fun h => bypass (Or.inr h)
    have atCredit : u.pc = addr base 30 := by simpa only [bypass, if_false] using prefixPC
    obtain ⟨rx, tx⟩ := readCounts roleNZ invalid
    have rxU : u.mem.canRead (ptr u 19 + receiveOffset) 8 = true := by rwa [uMem, connU]
    have txU : u.mem.canRead (ptr u 19 + transmitOffset) 8 = true := by rwa [uMem, connU]
    obtain ⟨t, credit, target, tRunning, tMem, tSP, tRegs⟩ :=
      creditRun base u (uMem ▸ image) uRunning atCredit rxU txU
    refine ⟨t, ?_, ?_, tRunning, tMem.trans uMem, tSP.trans uSP, ?_⟩
    · change Retired (program base) s (amplificationTrace base conn role flags) t
      simp only [amplificationTrace, bypass, if_false]
      apply fetchedAppend prefixRun
      simpa only [connU] using credit
    · have blocked : amplificationBlocked i ↔
          3 * i.received.toNat < i.transmitted.toNat + datagramSize :=
        ⟨fun h => h.2.2, fun h => ⟨roleNZ, invalid, h⟩⟩
      simp only [blocked]
      rw [target, uMem, connU]
      rfl
    · intro reg keep
      exact (tRegs reg keep).trans (uRegs reg (by bv_omega))

end Quic.SetLossTimer.RFC9002.ARM64
