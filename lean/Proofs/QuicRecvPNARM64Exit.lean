import Proofs.QuicRecvPNARM64Entry

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

def offsetRestore (a b : BitVec 5) (off : Word) : Instr :=
  .ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)

def offsetRestored (s : State) (a b : BitVec 5) (off : Word) : State :=
  let p := s.sp + off
  ((s.writeReg64 (.gpr a) (s.mem.read64 p)).writeReg64
    (.gpr b) (s.mem.read64 (p + 8#64))).advancePC

theorem offsetRestoreExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (a b : BitVec 5) (off : Word) (decoded : instAt site = some (offsetRestore a b off))
    (aligned : s.spAligned = true) (lo : s.mem.canRead (s.sp + off) 8 = true)
    (hi : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    Fragment l s [pairRead l.actualEntry (4 * site.val) (s.sp + off)] []
      (offsetRestored s a b off) := by
  have eval : (slice l .recv).evalInst (offsetRestore a b off) s = offsetRestored s a b off := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8#64) 8)
      then _ else _) = _
    rw [lo, hi]
    rfl
  have executed := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc decoded) (recvScalar site decoded) (Fragment.done ((slice l .recv).evalInst (offsetRestore a b off) s))
  rw [eval] at executed
  simpa [callsAt, observe, offsetRestore, evalAddrMode, State.readReg64, pairRead, pc] using executed

def lastRestore : Instr := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 112)

def lastRestored (s : State) : State :=
  (((s.writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64
    .lr (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + 112#64)).advancePC

theorem lastRestoreExec {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 272)
    (aligned : s.spAligned = true) (lo : s.mem.canRead s.sp 8 = true)
    (hi : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Fragment l s [pairRead l.actualEntry 272 s.sp] [] (lastRestored s) := by
  have eval : (slice l .recv).evalInst lastRestore s = lastRestored s := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8) then _ else _) = _
    rw [lo, hi]
    rfl
  let site : Fin 70 := ⟨68, by decide⟩
  have executed := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc (by decide +kernel : instAt site = some lastRestore))
    (recvScalar site (by decide +kernel : instAt site = some lastRestore)) (Fragment.done ((slice l .recv).evalInst lastRestore s))
  rw [eval] at executed
  simpa [callsAt, observe, lastRestore, evalAddrMode, State.readReg64, pairRead, pc] using executed

theorem returnExecuted {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 276) (link : s.readReg64 .lr = retPC l) :
    Executes l s [plain l.actualEntry 276] [] (s.setPC (retPC l)) := by
  let site : Fin 70 := ⟨69, by decide⟩
  let instruction : Instr := .ret .lr
  have eval : (slice l .recv).evalInst instruction s = s.setPC (retPC l) := by
    change s.setPC (s.readReg64 .lr) = _
    rw [link]
  have returned : Executes l ((slice l .recv).evalInst instruction s) [] []
      (s.setPC (retPC l)) := by
    rw [eval]
    exact Executes.done _ rfl
  have executed := Executes.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc (by decide +kernel : instAt site = some instruction)) returned
  simpa [instruction, callsAt, observe, plain, pc] using executed

theorem frameRestoresDecode :
    instAt ⟨63, by decide⟩ = some (offsetRestore 27 28 80) ∧
    instAt ⟨64, by decide⟩ = some (offsetRestore 25 26 64) ∧
    instAt ⟨65, by decide⟩ = some (offsetRestore 23 24 48) ∧
    instAt ⟨66, by decide⟩ = some (offsetRestore 21 22 32) ∧
    instAt ⟨67, by decide⟩ = some (offsetRestore 19 20 16) := by decide +kernel

def epilogueEvents (base fp : Address) : List Access :=
  [pairRead base 252 (fp + 80), pairRead base 256 (fp + 64),
   pairRead base 260 (fp + 48), pairRead base 264 (fp + 32),
   pairRead base 268 (fp + 16), pairRead base 272 fp, plain base 276]

def RestoreReadable (s : State) : Prop :=
  s.spAligned = true ∧ ∀ i < 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true

private theorem restoreReadableNext (s : State) (a b : BitVec 5) (off : Word)
    (h : RestoreReadable s) : RestoreReadable (offsetRestored s a b off) := h

private theorem savedReturn (s : State) :
    (lastRestored s).readReg64 .lr = s.mem.read64 (s.sp + 8#64) := by
  simp [lastRestored, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem restoreOther (s : State) (a b r : BitVec 5) (off : Word)
    (ha : r ≠ a) (hb : r ≠ b) :
    w (offsetRestored s a b off) r = w s r := by
  have writeOther (q : State) (dst : BitVec 5) (d : Word) (h : r ≠ dst) :
      w (q.writeReg64 (.gpr dst) d) r = w q r := by
    by_cases dst31 : dst = 31#5
    · subst dst
      rfl
    · simp [w, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, dst31, h]
  exact (writeOther _ _ _ hb).trans (writeOther _ _ _ ha)

private theorem lastRestoreZero (s : State) : w (lastRestored s) 0 = w s 0 := by
  simp [lastRestored, w, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]

private theorem pcKeepsW (s : State) (pc : Address) (r : BitVec 5) : w (s.setPC pc) r = w s r := rfl

private def restoreFrame (s : State) : State :=
  lastRestored (offsetRestored (offsetRestored (offsetRestored
    (offsetRestored (offsetRestored s 27 28 80) 25 26 64) 23 24 48) 21 22 32) 19 20 16)

private theorem restoresRead (s : State) (i : Nat) (inside : i < 12) :
    (restoreFrame s).readReg64 (frameRegister i) = s.mem.read64 (addr s.sp (8*i)) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [restoreFrame, frameRegister, lastRestored, offsetRestored, State.readReg64,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write, addr, BitVec.add_assoc]

set_option maxHeartbeats 1000000 in
theorem epilogue {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 252)
    (readable : RestoreReadable s) (link : s.mem.read64 (s.sp + 8#64) = retPC l) :
    ∃ t, Executes l s (epilogueEvents l.actualEntry s.sp) [] t ∧
      t.sp = s.sp + 112#64 ∧ t.mem = s.mem ∧ t.status = s.status ∧ w t 0 = w s 0 ∧
      t.pc = retPC l ∧ KeepsDormant s t ∧
      (∀ i < 12, t.readReg64 (frameRegister i) = s.mem.read64 (addr s.sp (8*i))) := by
  let q1 := offsetRestored s 27 28 80
  have step0 := offsetRestoreExec ⟨63, by decide⟩ ready pc 27 28 80
    frameRestoresDecode.1 readable.1
    (show s.mem.canRead (s.sp + 80#64) 8 = true from readable.2 10 (by decide))
    (by rw [BitVec.add_assoc]
        exact readable.2 11 (by decide))
  have ready1 : Ready l q1 := readyTransport ready rfl rfl
  have readable1 : RestoreReadable q1 := restoreReadableNext s 27 28 80 readable
  have pc1 : q1.pc = addr l.actualEntry 256 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [addr, BitVec.add_assoc]
  let q2 := offsetRestored q1 25 26 64
  have step1 := offsetRestoreExec ⟨64, by decide⟩ ready1 pc1 25 26 64
    frameRestoresDecode.2.1 readable1.1
    (show q1.mem.canRead (q1.sp + 64#64) 8 = true from readable1.2 8 (by decide))
    (by rw [BitVec.add_assoc]
        exact readable1.2 9 (by decide))
  have ready2 : Ready l q2 := readyTransport ready1 rfl rfl
  have readable2 : RestoreReadable q2 := restoreReadableNext q1 25 26 64 readable1
  have pc2 : q2.pc = addr l.actualEntry 260 := by
    change q1.pc + 4#64 = _
    rw [pc1]
    simp [addr, BitVec.add_assoc]
  let q3 := offsetRestored q2 23 24 48
  have step2 := offsetRestoreExec ⟨65, by decide⟩ ready2 pc2 23 24 48
    frameRestoresDecode.2.2.1 readable2.1
    (show q2.mem.canRead (q2.sp + 48#64) 8 = true from readable2.2 6 (by decide))
    (by rw [BitVec.add_assoc]
        exact readable2.2 7 (by decide))
  have ready3 : Ready l q3 := readyTransport ready2 rfl rfl
  have readable3 : RestoreReadable q3 := restoreReadableNext q2 23 24 48 readable2
  have pc3 : q3.pc = addr l.actualEntry 264 := by
    change q2.pc + 4#64 = _
    rw [pc2]
    simp [addr, BitVec.add_assoc]
  let q4 := offsetRestored q3 21 22 32
  have step3 := offsetRestoreExec ⟨66, by decide⟩ ready3 pc3 21 22 32
    frameRestoresDecode.2.2.2.1 readable3.1
    (show q3.mem.canRead (q3.sp + 32#64) 8 = true from readable3.2 4 (by decide))
    (by rw [BitVec.add_assoc]
        exact readable3.2 5 (by decide))
  have ready4 : Ready l q4 := readyTransport ready3 rfl rfl
  have readable4 : RestoreReadable q4 := restoreReadableNext q3 21 22 32 readable3
  have pc4 : q4.pc = addr l.actualEntry 268 := by
    change q3.pc + 4#64 = _
    rw [pc3]
    simp [addr, BitVec.add_assoc]
  let q5 := offsetRestored q4 19 20 16
  have step4 := offsetRestoreExec ⟨67, by decide⟩ ready4 pc4 19 20 16
    frameRestoresDecode.2.2.2.2 readable4.1
    (show q4.mem.canRead (q4.sp + 16#64) 8 = true from readable4.2 2 (by decide))
    (by rw [BitVec.add_assoc]
        exact readable4.2 3 (by decide))
  have ready5 : Ready l q5 := readyTransport ready4 rfl rfl
  have readable5 : RestoreReadable q5 := restoreReadableNext q4 19 20 16 readable4
  have pc5 : q5.pc = addr l.actualEntry 272 := by
    change q4.pc + 4#64 = _
    rw [pc4]
    simp [addr, BitVec.add_assoc]
  let q6 := lastRestored q5
  have step5 := lastRestoreExec ready5 pc5 readable5.1
    (by simpa using readable5.2 0 (by decide))
    (show q5.mem.canRead (q5.sp + 8#64) 8 = true from readable5.2 1 (by decide))
  have ready6 : Ready l q6 := readyTransport ready5 rfl rfl
  have pc6 : q6.pc = addr l.actualEntry 276 := by
    change q5.pc + 4#64 = _
    rw [pc5]
    simp [addr, BitVec.add_assoc]
  have step6 := returnExecuted ready6 pc6 ((savedReturn q5).trans link)
  refine ⟨q6.setPC (retPC l), ?_, rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · have whole := (((((step0.append step1).append step2).append step3).append step4).append step5).finish step6
    simpa [epilogueEvents] using whole
  · have h1 : w q1 0 = w s 0 := restoreOther s 27 28 0 80 (by decide) (by decide)
    have h2 : w q2 0 = w q1 0 := restoreOther q1 25 26 0 64 (by decide) (by decide)
    have h3 : w q3 0 = w q2 0 := restoreOther q2 23 24 0 48 (by decide) (by decide)
    have h4 : w q4 0 = w q3 0 := restoreOther q3 21 22 0 32 (by decide) (by decide)
    have h5 : w q5 0 = w q4 0 := restoreOther q4 19 20 0 16 (by decide) (by decide)
    exact (pcKeepsW q6 _ 0).trans ((lastRestoreZero q5).trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))
  · have retKeeps : KeepsDormant q6 (q6.setPC (retPC l)) := ⟨rfl, rfl, rfl⟩
    have prefixKeeps : KeepsDormant s q6 :=
      (((((step0.append step1).append step2).append step3).append step4).append step5).keepsDormant
    exact prefixKeeps.trans retKeeps
  · exact restoresRead s

end Quic.RecvPN.ARM64
