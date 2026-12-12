import Expected.QuicIdleResetRISCV64Ping
import Proofs.QuicIdleResetRISCV64Deadline

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

theorem ping_equal : PingExpected := by
  intro c e s frame pc sp clockSaved keepSaved
  let ms := (inputs c).keepAliveMs
  let a := doneReg c s 51 .x12 c.keep
  have e51 := stackLoad c e s frame 51 0x01813603 3 24 (r 12) .x12 c.keep c.keep
    (by decide) rfl pc sp rfl keepSaved rfl (by decide) (by simp [preserved,ScratchRegister])
  have pcA : a.regs.get? .PC = some (address c.base 208) := regNext c s 51 .x12 _
  have keepA : a.regs.get? .x12 = some c.keep := regValue c s 51 .x12 _ (by decide)
  let z := staged c a 52
  have zFrame : Frame c z := frameReg e51.2 .nextPC _ (by simp [preserved,ScratchRegister])
  have kept : c.keep ∈ inputsLocations c := by simp [inputsLocations]
  have grant := e.inputRead z zFrame c.keep kept (inputUnchanged e zFrame kept)
  have valueZ : mappedBytes (liveMap c z) c.keep 8 = ms := inputStable c z e zFrame c.keep kept
  have wr : (wX_bits (r 5) (mappedBytes (liveMap c z) c.keep 8)).run z =
      .ok () (put z .x5 ms) := by rw [valueZ]; rfl
  let b := doneReg c a 52 .x5 ms
  have e52 := dataAt c e a e51.2 52 0x00063283 0 (r 12) (r 5) .x5 ms c.keep c.keep rfl
    pcA (BitVec.add_zero _) (readX12 _ _ keepA)
    (readX12 _ _ (stageReg c a 52 .x12 (by decide) _ keepA)) grant wr (by decide)
    (by simp [preserved,ScratchRegister])
  have pcB : b.regs.get? .PC = some (address c.base 212) := regNext c a 52 .x5 _
  have atMs : b.regs.get? .x5 = some ms := regValue c a 52 .x5 _ (by decide)
  let test := branchResult ms 0 .BEQ
  let d := branchState c b 216 284 test
  have e53 := branchAt c e b e52.2 53 71 0x04028463 72 (r 5) (r 0) .BEQ ms 0 rfl
    (Or.inr (Or.inr (Or.inl rfl))) pcB (addressAdd c.base 212 72)
    (readX5 _ _ (stageReg c b 53 .x5 (by decide) _ atMs)) rfl
  have head := join e51.1 (join e52.1 e53.1)
  have dSP : d.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [d,b,a,branchState,doneReg,staged,read_put_other]
    exact sp
  have dPtr : d.regs.get? .x13 = s.regs.get? .x13 := by
    simp (disch := decide) only [d,b,a,branchState,doneReg,staged,read_put_other]
  by_cases zero : ms = 0
  · have yes : test = true := decide_eq_true zero
    let t := doneReg c d 71 .x5 disabled
    have e71 := addImmediateStep c e d e53.2 71 0xfff00293 (-1) (r 0) (r 5) .x5 0 disabled
      rfl (takenPc c b _ _ yes) rfl rfl (by decide) (by simp [preserved,ScratchRegister])
    have spT := (regOther c d 71 .x5 disabled .x2 (by decide) (by decide) (by decide)).trans dSP
    have ptrT := (regOther c d 71 .x5 disabled .x13 (by decide) (by decide) (by decide)).trans dPtr
    refine ⟨t, ?_, e71.2, rfl, regNext c d 71 .x5 _, ?_, spT, ptrT⟩
    · unfold pingTrace
      rw [if_pos (show (inputs c).keepAliveMs = 0 from zero)]
      exact join head e71.1
    · have hv := regValue c d 71 .x5 disabled (by decide)
      rw [checkedPing, if_pos (show (inputs c).keepAliveMs = 0 from zero)]
      exact hv
  · have no : test = false := decide_eq_false zero
    obtain ⟨g, buildLimit, frameG, memG, pcG, limit, keepG⟩ := threshold_equal c e d 54
      (Or.inr rfl) e53.2 (fallPc c b _ _ no)
    have g5 : g.regs.get? .x5 = some ms :=
      (keepG .x5 (by decide) (by decide) (by decide)).trans
      ((branchReg c b _ _ _ .x5 (by decide) (by decide)).trans atMs)
    let exceeds := branchResult thresholdWord ms .BLTU
    let k := branchState c g 244 276 exceeds
    have e60 := branchAt c e g frameG 60 69 0x0253e263 36 (r 7) (r 5) .BLTU thresholdWord ms rfl
      (Or.inr (Or.inl rfl)) pcG (addressAdd c.base 240 36)
      (readX7 _ _ (stageReg c g 60 .x7 (by decide) _ limit))
      (readX5 _ _ (stageReg c g 60 .x5 (by decide) _ g5))
    have early := join head (join buildLimit e60.1)
    have kSP : k.regs.get? .x2 = some (frameBase c) :=
      (branchReg c g _ _ _ .x2 (by decide) (by decide)).trans
      ((keepG .x2 (by decide) (by decide) (by decide)).trans dSP)
    have kPtr : k.regs.get? .x13 = s.regs.get? .x13 :=
      (branchReg c g _ _ _ .x13 (by decide) (by decide)).trans
      ((keepG .x13 (by decide) (by decide) (by decide)).trans dPtr)
    have flag : exceeds = decide (maxMilliseconds < ms.toNat) := by
      change decide (thresholdWord.toNat < ms.toNat) = _
      rw [show thresholdWord.toNat = maxMilliseconds by decide]
    have zero' : (inputs c).keepAliveMs ≠ 0 := zero
    by_cases above : maxMilliseconds < ms.toNat
    · have yes : exceeds = true := flag.trans (decide_eq_true above)
      obtain ⟨t,run,ft,mt,pt,vt,preserve⟩ := clamp_equal c e k .ping e60.2 (takenPc c g _ _ yes)
      refine ⟨t, ?_, ft, mt.trans memG, pt, ?_, ?_, ?_⟩
      · unfold pingTrace
        rw [if_neg zero', if_pos (show maxMilliseconds < (inputs c).keepAliveMs.toNat from above)]
        simpa only [List.append_assoc] using join early run
      · rw [checkedPing, if_neg zero', if_pos (show maxMilliseconds < (inputs c).keepAliveMs.toNat from above)]
        exact vt
      · exact (preserve .x2 (by decide) (by decide) (by decide)).trans kSP
      · exact (preserve .x13 (by decide) (by decide) (by decide)).trans kPtr
    · have no : exceeds = false := flag.trans (decide_eq_false above)
      let m := doneReg c k 61 .x7 1000
      have e61 := addImmediateStep c e k e60.2 61 0x3e800393 1000 (r 0) (r 7) .x7 0 1000
        rfl (fallPc c g _ _ no) rfl rfl (by decide) (by simp [preserved,ScratchRegister])
      have m5 : m.regs.get? .x5 = some ms :=
        (regOther c k 61 .x7 1000 .x5 (by decide) (by decide) (by decide)).trans
        ((branchReg c g _ _ _ .x5 (by decide) (by decide)).trans g5)
      have m7 := regValue c k 61 .x7 1000 (by decide)
      let n := doneReg c m 62 .x5 (ms * 1000)
      have e62 := multiplyStep c e m e61.2 62 0x027282b3 (r 5) (r 7) (r 5) .x5
        ms 1000 (ms * 1000) rfl (regNext c k 61 .x7 _)
        (readX5 _ _ (stageReg c m 62 .x5 (by decide) _ m5))
        (readX7 _ _ (stageReg c m 62 .x7 (by decide) _ m7))
        rfl (by decide) (by simp [preserved,ScratchRegister])
      have nSP : n.regs.get? .x2 = some (frameBase c) := by
        simp (disch := decide) only [n,m,doneReg,staged,read_put_other]
        exact kSP
      have nPtr : n.regs.get? .x13 = s.regs.get? .x13 := by
        simp (disch := decide) only [n,m,doneReg,staged,read_put_other]
        exact kPtr
      have saved : mappedBytes (liveMap c n) (slot c 2) 8 = c.clock :=
        (mappedMemEq c n s _ memG).trans clockSaved
      obtain ⟨t,run,ft,mt,pt,vt,spT,_,ptrT⟩ := sum_equal c e n .ping (ms * 1000) e62.2
        (regNext c m 62 .x5 _) nSP (regValue c m 62 .x5 _ (by decide)) saved
      refine ⟨t, ?_, ft, mt.trans memG, pt, ?_, spT, ptrT.trans nPtr⟩
      · unfold pingTrace
        rw [if_neg zero', if_neg (show ¬maxMilliseconds < (inputs c).keepAliveMs.toNat from above)]
        simpa only [List.append_assoc] using join early (join e61.1 (join e62.1 run))
      · rw [checkedPing, if_neg zero', if_neg (show ¬maxMilliseconds < (inputs c).keepAliveMs.toNat from above)]
        exact vt

end Quic.IdleReset.RISCV64
