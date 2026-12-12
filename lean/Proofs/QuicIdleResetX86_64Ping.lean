import Expected.QuicIdleResetX86_64Ping
import Proofs.QuicIdleResetX86_64Cap
import Proofs.QuicIdleResetX86_64Deadline
import Proofs.QuicIdleResetX86_64Straight

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 2400
set_option maxHeartbeats 85000

theorem timerFrame_mathFrame {s t : Cpu} (h : mathFrame s = mathFrame t) :
    timerFrame s = timerFrame t := by
  have memory : s.mem = t.mem := congrArg Prod.fst h
  have live : s.ms = t.ms := congrArg (Prod.fst ∘ Prod.snd) h
  have sp : s.regs.rsp = t.regs.rsp := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
  have conn : s.regs.rdi = t.regs.rdi := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
  have keep : s.regs.rdx = t.regs.rdx := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
  have nv : Quic.PTOPeriodUncapped.X86_64.nonvolatile s = Quic.PTOPeriodUncapped.X86_64.nonvolatile t := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
  have am : Quic.PTOPeriodUncapped.X86_64.ambient s = Quic.PTOPeriodUncapped.X86_64.ambient t := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
  unfold timerFrame
  rw [memory, live, sp, conn, keep, nv, am]

private theorem pc254InImage : 254 < byteImage.length := by decide
private theorem pc245InImage : 245 < byteImage.length := by decide
private theorem pc261InImage : 261 < byteImage.length := by decide

private theorem decodedLimit :
    decode (byteImage.drop 207) = some ⟨.mov .q (.reg .r8) (.imm 0x4189374bc6a7ef),10⟩ := rfl

private theorem decodedCompare :
    decode (byteImage.drop 217) = some ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩ := rfl

private theorem decodedThresholdBranch :
    decode (byteImage.drop 220) = some ⟨.jcc .a 23,2⟩ := rfl

private theorem decodedDisableBranch :
    decode (byteImage.drop 205) = some ⟨.jcc .e 47,2⟩ := rfl

private theorem frameRip (s : Cpu) (pc : Word) : timerFrame (s.setRip pc) = timerFrame s := rfl

private theorem frameTest (s : Cpu) : timerFrame (tested s .rax) = timerFrame s := by
  simp only [timerFrame, tested, Quic.PTOPeriodUncapped.X86_64.nonvolatile,
    Quic.PTOPeriodUncapped.X86_64.ambient, Cpu.undefBit, Oracle.draw, Cpu.setRip, Cpu.setFlags,
    Flags.logic, Flags.fromResult]

private theorem frameCompare (s : Cpu) (a b pc : Word) :
    timerFrame (compare s a b pc) = timerFrame s := by
  simp only [timerFrame, compare, Quic.PTOPeriodUncapped.X86_64.nonvolatile,
    Quic.PTOPeriodUncapped.X86_64.ambient, Flags.sub, Flags.fromResult]

private theorem frameR8 (s : Cpu) (value pc : Word) :
    timerFrame (move s .r8 value pc) = timerFrame s := rfl

private theorem frameRsi (s : Cpu) (value pc : Word) :
    timerFrame (move s .rsi value pc) = timerFrame s := rfl

private theorem frameScale (s : Cpu) (factor : Word) :
    timerFrame (scaled factor s) = timerFrame s := rfl

private theorem traceExceeds (base stack clock now ms : Word) (nonzero : ms ≠ 0)
    (exceeds : maxMilliseconds < ms.toNat) :
    pingTrace base stack clock now ms = ([202,205,207,217,220].map (plain base) ++ Timer.ping.clampTrace base) := by
  simp only [pingTrace, if_neg nonzero, if_pos exceeds, List.map_cons, List.map_nil, List.cons_append, List.nil_append]

private theorem valueExceeds (now ms : Word) (nonzero : ms ≠ 0) (exceeds : maxMilliseconds < ms.toNat) :
    checkedPing now ms = finite := by
  simp only [checkedPing, if_neg nonzero, if_pos exceeds]

private theorem packagePing (base : Word) (s t : Cpu) (clock : Word)
    (run : Fetched base s
      (pingTrace base s.regs.rsp clock (s.mem.readSize .q clock) s.regs.rax) t)
    (atEnd : t.rip = address base 261)
    (value : t.regs.rax = checkedPing (s.mem.readSize .q clock) s.regs.rax)
    (frame : timerFrame t = timerFrame s) :
    ∃ u, Fetched base s
      (pingTrace base s.regs.rsp clock (s.mem.readSize .q clock) s.regs.rax) u ∧
      u.rip = address base 261 ∧ u.regs.rax = checkedPing (s.mem.readSize .q clock) s.regs.rax ∧
      timerFrame u = timerFrame s :=
  ⟨t, run, atEnd, value, frame⟩

private theorem pingLimit (base : Word) (q207 : Cpu)
    (ip : q207.rip = address base 207) (live : q207.ms = none)
    (image : memoryImage base q207.mem = byteImage)
    (can : canonical (address base 245) = true) :
    ∃ q, Fetched base q207 ([207,217,220].map (plain base)) q ∧
      q.rip = address base (if maxMilliseconds < q207.regs.rax.toNat then 245 else 222) ∧
      q.regs.rax = q207.regs.rax ∧ timerFrame q = timerFrame q207 := by
  let limit : Word := 0x4189374bc6a7ef
  let q217 := move q207 .r8 limit (address base 217)
  let q220 := compare q217 q207.regs.rax limit (address base 220)
  have e207 : Fetched base q207 [plain base 207] q217 :=
    fetchedImmediate base q207 .r8 limit 10 207 live ip image decodedLimit (by decide)
  have e217 : Fetched base q217 [plain base 217] q220 := by
    refine fetched base 217 q217 q220 ⟨.bin .cmp .q (.reg .rax) (.reg .r8),3⟩ _
      image live rfl decodedCompare (by decide) rfl ?_
    have compared := cmpReg q217 .rax .r8 live
    refine compared.trans ?_
    change compare q217 q207.regs.rax limit (address base 217+BitVec.ofNat 64 3) = _
    rw [sumAddr]
  have e220 := fetchedJump base q220 .a 23 220 245 live rfl image decodedThresholdBranch (by decide)
    ((congrArg (·+23#64) (sumAddr base 220 2)).trans (sumAddr base 222 23)) can
  have limitValue : limit.toNat = maxMilliseconds := by decide
  have boundFlag : Cc.eval .a q220.flags = decide (maxMilliseconds < q207.regs.rax.toNat) := by
    change Cc.eval .a (Flags.sub .q q207.regs.rax limit q217.flags) = _
    rw [above,limitValue]
  let target := if maxMilliseconds < q207.regs.rax.toNat then 245 else 222
  let q := q220.setRip (address base target)
  have targetEq : (if Cc.eval .a q220.flags then 245 else 220+2) = target := by
    unfold target
    rw [boundFlag]
    simp only [decide_eq_true_eq]
  have tail : Fetched base q220 [plain base 220] q := by
    have cast := congrArg (fun n : Nat =>
      Fetched base q220 [plain base 220] (q220.setRip (address base n))) targetEq
    exact Eq.mp cast e220
  have frame : timerFrame q = timerFrame q207 :=
    (frameRip q220 _).trans ((frameCompare q217 _ _ _).trans (frameR8 q207 _ _))
  have path : Fetched base q207 ([207,217,220].map (plain base)) q :=
    append e207 (append e217 tail)
  exact ⟨q,path,rfl,rfl,frame⟩

private theorem pingHead (base : Word) (s : Cpu)
    (ip : s.rip = address base 202) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage)
    (can : ∀ i < byteImage.length, canonical (address base i) = true)
    (nonzero : s.regs.rax ≠ 0) :
    ∃ q, Fetched base s ([202,205,207,217,220].map (plain base)) q ∧
      q.rip = address base (if maxMilliseconds < s.regs.rax.toNat then 245 else 222) ∧
      q.regs.rax = s.regs.rax ∧ timerFrame q = timerFrame s := by
  let q205 := (tested s .rax).setRip (address base 205)
  have e202 : Fetched base s [plain base 202] q205 :=
    fetchedTest base s .rax 202 live ip image rfl (by decide)
  have e205 := fetchedJump base q205 .e 47 205 254 live rfl image decodedDisableBranch (by decide)
    ((congrArg (· + 47#64) (sumAddr base 205 2)).trans (sumAddr base 207 47))
    (can 254 pc254InImage)
  have keepFlag : Cc.eval .e q205.flags = decide (s.regs.rax = 0) := testZero s .rax
  let q207 := q205.setRip (address base 207)
  have branch : Fetched base q205 [plain base 205] q207 := by
    simpa only [keepFlag, nonzero, decide_false, Bool.false_eq_true, if_false] using e205
  obtain ⟨q, tail, atPC, value, frame⟩ := pingLimit base q207 rfl live image (can 245 pc245InImage)
  have frameIn : timerFrame q207 = timerFrame s :=
    (frameRip q205 _).trans ((frameRip (tested s .rax) _).trans (frameTest s))
  have path : Fetched base s ([202,205,207,217,220].map (plain base)) q :=
    append e202 (append branch tail)
  exact ⟨q,path,atPC,value,frame.trans frameIn⟩

theorem ping_equal : PingExpected := by
  intro base s clock ip live image can clockSaved
  let q205 := (tested s .rax).setRip (address base 205)
  have e202 : Fetched base s [plain base 202] q205 :=
    fetchedTest base s .rax 202 live ip image rfl (by decide)
  have e205 := fetchedJump base q205 .e 47 205 254 live rfl image decodedDisableBranch (by decide)
    ((congrArg (· + 47#64) (sumAddr base 205 2)).trans (sumAddr base 207 47))
    (can 254 pc254InImage)
  have keepFlag : Cc.eval .e q205.flags = decide (s.regs.rax = 0) := testZero s .rax
  by_cases zeroKeep : s.regs.rax = 0
  · let q254 := q205.setRip (address base 254)
    have branch : Fetched base q205 [plain base 205] q254 := by
      simpa only [keepFlag, zeroKeep, decide_true, if_true] using e205
    obtain ⟨t, hrun, pc, cap, frame⟩ := disabled_equal .ping base q254 rfl live image
    have path := append e202 (append branch hrun)
    have frameOut := timerFrame_mathFrame (s := t) (t := q254) frame
    have frameIn : timerFrame q254 = timerFrame s := by simp only [q254, q205, frameRip, frameTest]
    exact ⟨t, by unfold pingTrace; rw [if_pos zeroKeep]; exact path,
      pc, by rw [cap]; simp only [checkedPing, zeroKeep, if_true], frameOut.trans frameIn⟩
  · obtain ⟨q, path, ipQ, raxQ, frameQ⟩ := pingHead base s ip live image can zeroKeep
    have memQ : q.mem = s.mem := congrArg Prod.fst frameQ
    have liveQ : q.ms = none := (congrArg (fun x => x.2.1) frameQ).trans live
    have imageQ : memoryImage base q.mem = byteImage :=
      (congrArg (memoryImage base) memQ).trans image
    have spQ : q.regs.rsp = s.regs.rsp := congrArg (fun x => x.2.2.1) frameQ
    by_cases exceeds : maxMilliseconds < s.regs.rax.toNat
    · rw [if_pos exceeds] at ipQ
      obtain ⟨t, hrun, pc, cap, frame⟩ := clamp_equal .ping base q ipQ liveQ imageQ (can 261 pc261InImage)
      have frameOut := timerFrame_mathFrame (s := t) (t := q) frame
      have traceEq := traceExceeds base s.regs.rsp clock (s.mem.readSize .q clock) s.regs.rax zeroKeep exceeds
      have run : Fetched base s (pingTrace base s.regs.rsp clock (s.mem.readSize .q clock) s.regs.rax) t := by
        rw [traceEq]
        exact append path hrun
      have capEq := valueExceeds (s.mem.readSize .q clock) s.regs.rax zeroKeep exceeds
      exact packagePing base s t clock run pc (cap.trans capEq.symm) (frameOut.trans frameQ)
    · rw [if_neg exceeds] at ipQ
      let q229 := (scaled 1000 q).setRip (address base 229)
      let q234 := move q229 .rsi clock (address base 234)
      have e222 : Fetched base q [plain base 222] q229 := by
        refine fetched base 222 q q229 (scale 1000) _ imageQ liveQ ipQ rfl (by decide) ?_ ?_
        · change (q.rip,none,none) = _
          rw [ipQ]
          rfl
        · refine (scale_effect 1000 q liveQ).trans ?_
          change (scaled 1000 q).setRip (q.rip + BitVec.ofNat 64 7) = _
          rw [ipQ,sumAddr]
      have e229 : Fetched base q229 [(address base 229, some (s.regs.rsp+8,8), none)] q234 := by
        have h := fetchedLoad base q229 .rsi .rsp 8 5 229 liveQ rfl imageQ rfl (by decide)
        change Fetched base q229 [(address base 229, some (q.regs.rsp+8,8), none)]
          (move q229 .rsi (q.mem.readSize .q (q.regs.rsp+8)) (address base 234)) at h
        rwa [spQ,memQ,clockSaved] at h
      obtain ⟨u, runAdd, ipAdd, ra, frame⟩ :=
        add_equal .pingDeadline base q234 rfl liveQ imageQ (can 245 pc245InImage)
      have v : q234.regs.rax = s.regs.rax*1000 := congrArg (· * 1000) raxQ
      have rhs : AddStage.pingDeadline.rhs q234 = s.mem.readSize .q clock := congrArg (fun m => m.readSize .q clock) memQ
      rw [v, rhs] at ipAdd ra
      have imageU : memoryImage base u.mem = byteImage :=
        (congrArg (memoryImage base) (congrArg Prod.fst frame)).trans imageQ
      have liveU : u.ms = none := (congrArg (fun f => f.2.1) frame).trans liveQ
      have path := append path (append e222 (append e229 runAdd))
      generalize h : checkedAdd (s.regs.rax*1000) (s.mem.readSize .q clock) = sumValue at ipAdd
      cases sumValue with
      | none =>
        simp only [if_true] at ipAdd
        obtain ⟨t, finish, atEnd, val, preserved⟩ := clamp_equal .ping base u ipAdd liveU imageU (can 261 pc261InImage)
        have frameOut := timerFrame_mathFrame (s := t) (t := q234) (preserved.trans frame)
        have frameIn : timerFrame q234 = timerFrame s := by
          simp only [q234, q229, frameRsi, frameRip, frameScale, frameQ]
        refine ⟨t, ?_, atEnd, ?_, frameOut.trans frameIn⟩
        · unfold pingTrace
          rw [if_neg zeroKeep, if_neg exceeds, h]
          have whole := append path finish
          exact whole
        · rw [val]
          simp only [checkedPing, if_neg zeroKeep, if_neg exceeds, h, reserveDisabled]
      | some sum =>
        simp only [Option.some_ne_none, if_false] at ipAdd
        have value : u.regs.rax = sum := by
          unfold checkedAdd at h
          split at h
          · contradiction
          · exact ra.trans (Option.some.inj h)
        obtain ⟨t, finish, atEnd, val, preserved⟩ := cap_equal .ping base u ipAdd liveU imageU (can 261 pc261InImage)
        rw [value] at finish val
        have frameOut := timerFrame_mathFrame (s := t) (t := q234) (preserved.trans frame)
        have frameIn : timerFrame q234 = timerFrame s := by
          simp only [q234, q229, frameRsi, frameRip, frameScale, frameQ]
        refine ⟨t, ?_, atEnd, ?_, frameOut.trans frameIn⟩
        · unfold pingTrace
          rw [if_neg zeroKeep, if_neg exceeds, h]
          have whole := append path finish
          exact whole
        · rw [val]
          simp only [checkedPing, if_neg zeroKeep, if_neg exceeds, h]

end Quic.IdleReset.X86_64
