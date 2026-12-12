import Proofs.QuicAppPendingX86_64Execution
import Proofs.QuicAppPending

namespace Quic.AppPending.X86_64

open X86

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def CanonicalCode (base : Val) : Prop := ∀ i < 286, canonical (address base i) = true

private def bodyRegs (r : Regs) : Regs := {r with rax := 0, r10 := 0, r11 := 0}

private def BodyFrame (s t : Cpu) : Prop :=
  t.ms = s.ms ∧ t.mem = s.mem ∧ bodyRegs t.regs = bodyRegs s.regs

private theorem BodyFrame.trans {s q t : Cpu} (a : BodyFrame s q) (b : BodyFrame q t) :
    BodyFrame s t :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private def BodyRun (base : Val) (s : Cpu) (pending : Bool) (bound : Nat) : Prop :=
  ∃ count t, ExactSteps base count s t ∧ count ≤ bound ∧
    t.rip = address base (if pending then 266 else 86) ∧ BodyFrame s t

private theorem BodyRun.prepend {base : Val} {s q : Cpu} {n bound : Nat} {pending : Bool}
    (prefixRun : ExactSteps base n s q) (frame : BodyFrame s q)
    (body : BodyRun base q pending bound) : BodyRun base s pending (n + bound) := by
  obtain ⟨count, t, path, limit, pc, restFrame⟩ := body
  exact ⟨_, t, prefixRun.append path, by omega, pc, frame.trans restFrame⟩

private theorem BodyRun.weaken {base : Val} {s : Cpu} {pending : Bool} {a b : Nat}
    (run : BodyRun base s pending a) (larger : a ≤ b) : BodyRun base s pending b := by
  obtain ⟨count, t, path, limit, pc, frame⟩ := run
  exact ⟨count, t, path, Nat.le_trans limit larger, pc, frame⟩

private theorem frameSame {s t : Cpu} (live : t.ms = s.ms) (mem : t.mem = s.mem)
    (regs : t.regs = s.regs) : BodyFrame s t := ⟨live, mem, congrArg bodyRegs regs⟩

private def wordAt (s : Cpu) (ptr off : Val) : Val := s.mem.readSize .q (ptr + off)

private def fin (flags : Val) : Bool := flags &&& 0x30 == 0x10
private def lost (s : Cpu) : Bool := s.mem.read (s.regs.r9 + 128) != 0
private def sent (s : Cpu) : Val := wordAt s s.regs.r9 104
private def written (s : Cpu) : Val := wordAt s s.regs.r9 96
private def streamLimit (s : Cpu) : Val := wordAt s s.regs.r9 120
private def connectionSent (s : Cpu) : Val := wordAt s s.regs.rsi 2120
private def connectionLimit (s : Cpu) : Val := wordAt s s.regs.rsi 2112

private theorem finBody (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 252) :
    BodyRun base s (fin s.regs.r10) 3 := by
  obtain ⟨t, run, liveT, memT, regsT, pcT⟩ :=
    fetched_fin_bits base s loaded live entry (code 86 (by decide))
  exact ⟨3, t, run, Nat.le_refl _, pcT,
    ⟨liveT.trans live.symm, memT, by simp [bodyRegs, regsT]⟩⟩

private theorem strictFin (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 212) :
    BodyRun base s ((s.regs.r10 &&& 128 != 0) || fin s.regs.r10) 6 := by
  obtain ⟨q, work, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_stream_fin_lost base s loaded live entry (code 266 (by decide))
  have frame := frameSame (liveQ.trans live.symm) memQ regsQ
  let verdict := s.regs.r10 &&& 128 != 0
  change q.rip = address base (if verdict then 266 else 221) at pcQ
  change BodyRun base s (verdict || fin s.regs.r10) 6
  by_cases yes : verdict = true
  · simp only [yes, Bool.true_or]
    exact ⟨2, q, work, by decide, by simpa only [yes, if_true] using pcQ, frame⟩
  have no := Bool.eq_false_iff.mpr yes
  have atJump : q.rip = address base 221 := by simpa only [no, Bool.false_eq_true, if_false] using pcQ
  let t := {q with rip := address base 252}
  have go : ExactSteps base 1 q t :=
    fetched_fin_selector base q (memQ.symm ▸ loaded) liveQ atJump (code 252 (by decide))
  have result := finBody base t code (memQ.symm ▸ loaded) liveQ rfl
  change BodyRun base t (fin q.regs.r10) 3 at result
  rw [regsQ] at result
  simp only [no, Bool.false_or]
  exact (result.prepend go ⟨rfl, rfl, rfl⟩).prepend work frame

private theorem heuristicWritten (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 242) :
    BodyRun base s (decide (sent s < written s) || fin s.regs.r10) 6 := by
  let q := {s with regs := s.regs.set .r11 (sent s), rip := address base 246}
  have load : ExactSteps base 1 s q := fetched_heuristic_sent base s loaded live entry
  have frameQ : BodyFrame s q := by simp [BodyFrame, bodyRegs, q, Regs.set]
  obtain ⟨t, cmp, liveT, memT, regsT, _, _, pcT⟩ :=
    fetched_heuristic_written base q loaded live rfl (code 266 (by decide))
  simp only [q, Regs.set, show ∀ q : Cpu, Regs.get q.regs .r9 = q.regs.r9 from fun _ => rfl,
    readWord] at pcT
  change t.rip = address base (if decide (sent s < written s) then 266 else 252) at pcT
  have frameT := frameQ.trans (frameSame (liveT.trans live.symm) memT regsT)
  by_cases less : sent s < written s
  · refine ⟨3, t, load.append cmp, by decide, ?_, frameT⟩
    simpa only [less, decide_true, Bool.true_or, if_true] using pcT
  have resume : t.rip = address base 252 := by simpa only [less, if_false] using pcT
  have result := finBody base t code (memT.symm ▸ loaded) liveT resume
  have flags : t.regs.r10 = s.regs.r10 := by simp [regsT, q, Regs.set]
  rw [flags] at result
  simp only [less, decide_false, Bool.false_or]
  exact result.prepend (load.append cmp) frameT

theorem fetched_heuristic_body (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 223) :
    BodyRun base s ((s.regs.r10 &&& 4224 != 0) || lost s ||
      decide (sent s < written s) || fin s.regs.r10) 10 := by
  obtain ⟨q, flags, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_stream_heuristic_flags base s loaded live entry (code 266 (by decide))
  have frameQ := frameSame (liveQ.trans live.symm) memQ regsQ
  let mask := s.regs.r10 &&& 4224 != 0
  change q.rip = address base (if mask then 266 else 232) at pcQ
  by_cases yes : mask = true
  · change BodyRun base s (mask || lost s || _ || _) 10
    simp only [yes, Bool.true_or]
    exact ⟨2, q, flags, by decide, by simpa only [yes, if_true] using pcQ, frameQ⟩
  have no := Bool.eq_false_iff.mpr yes
  have testAt : q.rip = address base 232 := by simpa only [no, Bool.false_eq_true, if_false] using pcQ
  obtain ⟨t, test, liveT, memT, regsT, pcT⟩ :=
    fetched_heuristic_lost base q (memQ.symm ▸ loaded) liveQ testAt (code 266 (by decide))
  change t.rip = address base (if lost q then 266 else 242) at pcT
  have sameLost : lost q = lost s := by simp only [lost, memQ, regsQ]
  rw [sameLost] at pcT
  have frameT := frameQ.trans (frameSame (liveT.trans liveQ.symm) memT regsT)
  change BodyRun base s (mask || lost s || _ || _) 10
  simp only [no, Bool.false_or]
  by_cases gap : lost s = true
  · simp only [gap, Bool.true_or]
    exact ⟨4, t, flags.append test, by decide, by simpa only [gap, if_true] using pcT, frameT⟩
  have skipped := Bool.eq_false_iff.mpr gap
  have atSent : t.rip = address base 242 := by simpa only [skipped, Bool.false_eq_true, if_false] using pcT
  have result := heuristicWritten base t code (frameT.2.1.symm ▸ loaded) liveT atSent
  have regsS := regsT.trans regsQ
  have memS := memT.trans memQ
  simp only [sent, written, wordAt, regsS, memS] at result
  simpa only [skipped, Bool.false_or, sent, written, wordAt] using result.prepend (flags.append test) frameT

private theorem fetched_credit (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 188) :
    BodyRun base s (decide (s.regs.r11 < streamLimit s) &&
      decide (connectionSent s < connectionLimit s)) 6 := by
  obtain ⟨q, first, liveQ, memQ, regsQ, _, _, pcQ⟩ :=
    fetched_stream_limit base s loaded live entry (code 86 (by decide))
  have frameQ := frameSame (liveQ.trans live.symm) memQ regsQ
  change q.rip = address base (if decide (streamLimit s ≤ s.regs.r11) then 86 else 194) at pcQ
  by_cases grant : s.regs.r11 < streamLimit s
  · have notBlocked : ¬streamLimit s ≤ s.regs.r11 := by bv_omega
    have atLoad : q.rip = address base 194 := by
      simpa only [notBlocked, decide_false, Bool.false_eq_true, if_false] using pcQ
    let u := {q with regs := q.regs.set .rax (connectionSent s), rip := address base 201}
    have readEq : readWord q .rsi 2120 = connectionSent s := by
      simp [readWord, wordAt, connectionSent, regsQ, memQ, Regs.get]
    have load : ExactSteps base 1 q u := by
      simpa only [readEq] using fetched_connection_sent base q (memQ.symm ▸ loaded) liveQ atLoad
    have frameU : BodyFrame q u := by simp [BodyFrame, bodyRegs, u, Regs.set]
    obtain ⟨t, second, liveT, memT, regsT, _, _, pcT⟩ :=
      fetched_connection_limit base u (memQ.symm ▸ loaded) liveQ rfl (code 266 (by decide))
    have pr : readWord u .rsi 2112 = connectionLimit s := by
      simp [u, readWord, wordAt, connectionLimit, regsQ, memQ, Regs.get, Regs.set]
    have cSent : u.regs.rax = connectionSent s := rfl
    rw [pr, cSent] at pcT
    have frameT := (frameQ.trans frameU).trans (frameSame (liveT.trans liveQ.symm) memT regsT)
    simp only [grant, decide_true, Bool.true_and]
    by_cases cGrant : connectionSent s < connectionLimit s
    · exact ⟨5, t, (first.append load).append second, by decide,
        by simpa only [cGrant, decide_true, if_true] using pcT, frameT⟩
    have atJump : t.rip = address base 210 := by
      simpa only [cGrant, decide_false, Bool.false_eq_true, if_false] using pcT
    have next := fetched_connection_next base t (frameT.2.1.symm ▸ loaded) liveT atJump (code 86 (by decide))
    exact ⟨6, _, ((first.append load).append second).append next, by decide,
      by simp only [cGrant, decide_false, Bool.false_eq_true, if_false], frameT⟩
  have blocked : streamLimit s ≤ s.regs.r11 := by bv_omega
  simp only [grant, decide_false, Bool.false_and]
  exact ⟨2, q, first, by decide, by simpa only [blocked, decide_true, if_true] using pcQ, frameQ⟩

private def strictAfterLost (s : Cpu) : Bool :=
  if sent s == written s then s.regs.r10 &&& 128 != 0 || fin s.regs.r10
  else decide (sent s < written s) && decide (sent s < streamLimit s) &&
    decide (connectionSent s < connectionLimit s)

private theorem fetched_strict_written_body (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 176) :
    BodyRun base s (strictAfterLost s) 10 := by
  let q := {s with regs := s.regs.set .r11 (sent s), rip := address base 180}
  have load : ExactSteps base 1 s q := fetched_strict_sent base s loaded live entry
  have frameQ : BodyFrame s q := by simp [BodyFrame, bodyRegs, q, Regs.set]
  obtain ⟨t, cmp, liveT, memT, regsT, zeroT, belowT, pcT⟩ :=
    fetched_strict_written base q loaded live rfl (code 212 (by decide))
  have frameT := frameQ.trans (frameSame (liveT.trans live.symm) memT regsT)
  have r11 : q.regs.r11 = sent s := rfl
  have writtenQ : readWord q .r9 96 = written s := rfl
  rw [r11, writtenQ] at zeroT belowT pcT
  have flags : t.regs.r10 = s.regs.r10 := by simp [regsT, q, Regs.set]
  by_cases same : sent s = written s
  · have yes : (sent s == written s) = true := beq_iff_eq.mpr same
    have atFin : t.rip = address base 212 := by simpa only [yes, if_true] using pcT
    have finish := strictFin base t code (frameT.2.1.symm ▸ loaded) liveT atFin
    rw [flags] at finish
    simpa only [strictAfterLost, yes, if_true] using
      (finish.prepend (load.append cmp) frameT).weaken (show 9 ≤ 10 by decide)
  have different : (sent s == written s) = false := by simpa using same
  have atAbove : t.rip = address base 186 := by
    simpa only [different, Bool.false_eq_true, if_false] using pcT
  have test := fetched_strict_past_written base t (frameT.2.1.symm ▸ loaded) liveT atAbove
    (code 86 (by decide)) (zeroT.trans different)
  let u := {t with rip := address base (if !t.flags.cf then 86 else 188)}
  have stepU : ExactSteps base 1 t u := test
  have frameU : BodyFrame s u := frameT
  simp only [strictAfterLost, different, Bool.false_eq_true, if_false]
  by_cases before : sent s < written s
  · have atCredit : u.rip = address base 188 := by simp [u, belowT, before]
    have result := fetched_credit base u code (frameU.2.1.symm ▸ loaded) liveT atCredit
    have sameReg : u.regs = q.regs := regsT
    have sameMem : u.mem = s.mem := frameU.2.1
    have c11 : u.regs.r11 = sent s := by rw [sameReg, r11]
    have sameStream : streamLimit u = streamLimit s := by simp [streamLimit, wordAt, sameMem, sameReg, q, Regs.set]
    have sameSent : connectionSent u = connectionSent s := by simp [connectionSent, wordAt, sameMem, sameReg, q, Regs.set]
    have sameLimit : connectionLimit u = connectionLimit s := by simp [connectionLimit, wordAt, sameMem, sameReg, q, Regs.set]
    rw [c11, sameStream, sameSent, sameLimit] at result
    simpa only [before, decide_true, Bool.true_and] using result.prepend ((load.append cmp).append stepU) frameU
  have atLoop : u.rip = address base 86 := by simp [u, belowT, before]
  simp only [before, decide_false, Bool.false_and]
  exact ⟨4, u, (load.append cmp).append stepU, by decide, atLoop, frameU⟩

private theorem strictLost (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 166) :
    BodyRun base s (lost s || strictAfterLost s) 12 := by
  obtain ⟨q, check, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_strict_lost base s loaded live entry (code 266 (by decide))
  have frame := frameSame (liveQ.trans live.symm) memQ regsQ
  change q.rip = address base (if lost s then 266 else 176) at pcQ
  by_cases yes : lost s = true
  · simp only [yes, Bool.true_or]
    exact ⟨2, q, check, by decide, by simpa only [yes, if_true] using pcQ, frame⟩
  have no := Bool.eq_false_iff.mpr yes
  have atWritten : q.rip = address base 176 := by simpa only [no, Bool.false_eq_true, if_false] using pcQ
  have work := fetched_strict_written_body base q code (memQ.symm ▸ loaded) liveQ atWritten
  simp only [strictAfterLost, sent, written, streamLimit, connectionSent, connectionLimit, wordAt,
    regsQ, memQ] at work
  simpa only [no, Bool.false_or, strictAfterLost, sent, written, streamLimit, connectionSent,
    connectionLimit, wordAt] using work.prepend check frame

private theorem strictReset (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 157) :
    BodyRun base s ((s.regs.r10 &&& 2048 == 0) && (lost s || strictAfterLost s)) 14 := by
  obtain ⟨q, check, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_stream_send_reset base s loaded live entry (code 86 (by decide))
  have frame := frameSame (liveQ.trans live.symm) memQ regsQ
  let reset := s.regs.r10 &&& 2048 != 0
  change q.rip = address base (if reset then 86 else 166) at pcQ
  have complement : (!reset) = (s.regs.r10 &&& 2048 == 0) := by simp [reset, bne]
  rw [← complement]
  by_cases yes : reset = true
  · simp only [yes, Bool.not_true, Bool.false_and]
    exact ⟨2, q, check, by decide, by simpa only [yes, if_true] using pcQ, frame⟩
  have no := Bool.eq_false_iff.mpr yes
  have atLost : q.rip = address base 166 := by simpa only [no, Bool.false_eq_true, if_false] using pcQ
  have work := strictLost base q code (memQ.symm ▸ loaded) liveQ atLost
  simp only [strictAfterLost, lost, sent, written, streamLimit, connectionSent, connectionLimit,
    wordAt, regsQ, memQ] at work
  simpa only [no, Bool.not_false, Bool.true_and, strictAfterLost, lost, sent, written, streamLimit,
    connectionSent, connectionLimit, wordAt] using work.prepend check frame

theorem fetched_strict_body (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 139) :
    BodyRun base s (((s.regs.r10 &&& 4096 != 0) && (s.regs.r10 &&& 256 == 0)) ||
      ((s.regs.r10 &&& 2048 == 0) && (lost s || strictAfterLost s))) 18 := by
  obtain ⟨q, first, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_stream_max_credit base s loaded live entry (code 157 (by decide))
  have frameQ := frameSame (liveQ.trans live.symm) memQ regsQ
  let absent := s.regs.r10 &&& 4096 == 0
  let openRecv := s.regs.r10 &&& 256 == 0
  change q.rip = address base (if absent then 157 else 148) at pcQ
  change BodyRun base s ((!absent && openRecv) ||
    ((s.regs.r10 &&& 2048 == 0) && (lost s || strictAfterLost s))) 18
  by_cases noCredit : absent = true
  · have atReset : q.rip = address base 157 := by simpa only [noCredit, if_true] using pcQ
    have work := strictReset base q code (memQ.symm ▸ loaded) liveQ atReset
    simp only [strictAfterLost, lost, sent, written, streamLimit, connectionSent, connectionLimit,
      wordAt, regsQ, memQ] at work
    simpa only [noCredit, Bool.not_true, Bool.false_and, Bool.false_or, strictAfterLost, lost,
      sent, written, streamLimit, connectionSent, connectionLimit, wordAt] using
      (work.prepend first frameQ).weaken (show 16 ≤ 18 by decide)
  have credit := Bool.eq_false_iff.mpr noCredit
  have atOpen : q.rip = address base 148 := by simpa only [credit, Bool.false_eq_true, if_false] using pcQ
  obtain ⟨t, check, liveT, memT, regsT, pcT⟩ :=
    fetched_stream_receive_closed base q (memQ.symm ▸ loaded) liveQ atOpen (code 266 (by decide))
  have frameT := frameQ.trans (frameSame (liveT.trans liveQ.symm) memT regsT)
  rw [regsQ] at pcT
  change t.rip = address base (if openRecv then 266 else 157) at pcT
  simp only [credit, Bool.not_false, Bool.true_and]
  by_cases yes : openRecv = true
  · simp only [yes, Bool.true_or]
    exact ⟨4, t, first.append check, by decide, by simpa only [yes, if_true] using pcT, frameT⟩
  have no := Bool.eq_false_iff.mpr yes
  have atReset : t.rip = address base 157 := by simpa only [no, Bool.false_eq_true, if_false] using pcT
  have work := strictReset base t code (frameT.2.1.symm ▸ loaded) liveT atReset
  simp only [strictAfterLost, lost, sent, written, streamLimit, connectionSent, connectionLimit, wordAt,
    regsT, regsQ, memT, memQ] at work
  simpa only [no, Bool.false_or, strictAfterLost, lost, sent, written, streamLimit,
    connectionSent, connectionLimit, wordAt] using work.prepend (first.append check) frameT

private def scanRegs (r : Regs) : Regs := {bodyRegs r with r8 := 0, r9 := 0}

private def ScanFrame (s t : Cpu) : Prop :=
  t.ms = s.ms ∧ t.mem = s.mem ∧ scanRegs t.regs = scanRegs s.regs

private theorem ScanFrame.trans {s q t : Cpu} (a : ScanFrame s q) (b : ScanFrame q t) :
    ScanFrame s t :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem BodyFrame.scan {s t : Cpu} (frame : BodyFrame s t) : ScanFrame s t :=
  ⟨frame.1, frame.2.1, congrArg (fun r : Regs => {r with r8 := 0, r9 := 0}) frame.2.2⟩

def slotPointer (table slot : Val) : Val := table + slot * 352

private def streamView (s : Cpu) (pointer : Val) : Cpu :=
  {s with regs := {s.regs with r9 := pointer, r10 := s.mem.readSize .q (pointer + 48)}}

private def strict (s : Cpu) : Bool :=
  (s.regs.r10 &&& 4096 != 0 && s.regs.r10 &&& 256 == 0) ||
    (s.regs.r10 &&& 2048 == 0 && (lost s || strictAfterLost s))

private def heuristic (s : Cpu) : Bool :=
  (s.regs.r10 &&& 4224 != 0) || lost s || decide (sent s < written s) || fin s.regs.r10

def slotPending (s : Cpu) (pointer : Val) : Bool :=
  let u := streamView s pointer
  (wordAt s pointer 32 != -1) &&
    ((u.regs.r10 &&& 1536 != 0) ||
      if s.regs.rdx = 0 then heuristic u else strict u)

theorem fetched_iteration (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 86)
    (valid : s.regs.r8 ≠ -1) :
    let pointer := slotPointer s.regs.rdi s.regs.r8
    ∃ n t, ExactSteps base n s t ∧ n ≤ 30 ∧
      t.rip = address base (if slotPending s pointer then 266 else 86) ∧
      t.regs.r8 = wordAt s pointer 24 ∧ ScanFrame s t := by
  intro pointer
  obtain ⟨q, sentinel, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_slot_sentinel base s loaded live entry (code 276 (by decide))
  have headQ : q.rip = address base 96 := by simpa only [valid, if_false] using pcQ
  obtain ⟨u, addressRun, liveU, memU, pcU, regsU⟩ :=
    fetched_slot_address base q (memQ.symm ▸ loaded) liveQ headQ
  have memS := memU.trans memQ
  rw [memQ, regsQ] at regsU
  change u.regs = {s.regs with r9 := pointer, r8 := wordAt s pointer 24} at regsU
  have frameU : ScanFrame s u := ⟨liveU.trans live.symm, memS, by simp [scanRegs, bodyRegs, regsU]⟩
  obtain ⟨v, check, liveV, memV, regsV, pcV⟩ :=
    fetched_slot_id base u (memS.symm ▸ loaded) liveU pcU (code 86 (by decide))
  have frameV := frameU.trans (frameSame (liveV.trans liveU.symm) memV regsV).scan
  have pre := (sentinel.append addressRun).append check
  have nextV : v.regs.r8 = wordAt s pointer 24 := by simp [regsV, regsU]
  let empty := wordAt s pointer 32 == -1
  simp only [readWord, memS, regsU, Regs.get] at pcV
  change v.rip = address base (if empty then 86 else 117) at pcV
  by_cases dead : empty = true
  · have pending : slotPending s pointer = false := by
      change (!empty && _) = false
      simp [dead]
    exact ⟨7, v, pre, by decide, by simpa only [pending, dead, Bool.false_eq_true, if_false, if_true] using pcV,
      nextV, frameV⟩
  have nonempty := Bool.eq_false_iff.mpr dead
  have atControls : v.rip = address base 117 := by simpa only [nonempty, Bool.false_eq_true, if_false] using pcV
  obtain ⟨w, controls, liveW, memW, regsW, pcW⟩ :=
    fetched_slot_controls base v (frameV.2.1.symm ▸ loaded) liveV atControls (code 266 (by decide))
  have wregs : w.regs = {(streamView s pointer).regs with r8 := wordAt s pointer 24} := by
    simp [regsW, readWord, regsV, regsU, memV, memS, streamView, Regs.get]
  have frameW : ScanFrame s w := ⟨liveW.trans live.symm, memW.trans frameV.2.1,
    by simp [scanRegs, bodyRegs, wregs, streamView]⟩
  let ctl := (streamView s pointer).regs.r10 &&& 1536 != 0
  simp only [readWord, memV, memS, regsV, regsU, Regs.get] at pcW
  change w.rip = address base (if ctl then 266 else 134) at pcW
  have pending : slotPending s pointer =
      (ctl || if s.regs.rdx = 0 then heuristic (streamView s pointer) else strict (streamView s pointer)) := by
    change (!empty && _) = _
    simp [nonempty, ctl]
  by_cases yes : ctl = true
  · exact ⟨10, w, pre.append controls, by decide,
      by simpa only [pending, yes, Bool.true_or, if_true] using pcW,
      by simp [wregs], frameW⟩
  have no := Bool.eq_false_iff.mpr yes
  have atMode : w.rip = address base 134 := by simpa only [no, Bool.false_eq_true, if_false] using pcW
  obtain ⟨x, select, liveX, memX, regsX, pcX⟩ :=
    fetched_slot_mode base w (frameW.2.1.symm ▸ loaded) liveW atMode (code 223 (by decide))
  have frameX := frameW.trans (frameSame (liveX.trans liveW.symm) memX regsX).scan
  have before := (pre.append controls).append select
  have xregs := regsX.trans wregs
  have xmode : w.regs.rdx = s.regs.rdx := by simp [wregs, streamView]
  rw [xmode] at pcX
  have translate (f : Cpu → Bool) (h : f = heuristic ∨ f = strict) :
      f x = f (streamView s pointer) := by
    rcases h with rfl | rfl <;>
      simp [heuristic, strict, strictAfterLost, lost, sent, written, streamLimit,
        connectionSent, connectionLimit, wordAt, xregs, frameX.2.1, streamView] <;> rfl
  by_cases mode : s.regs.rdx = 0
  · have atBody : x.rip = address base 223 := by simpa only [mode, if_true] using pcX
    have result : BodyRun base x (heuristic x) 10 :=
      fetched_heuristic_body base x code (frameX.2.1.symm ▸ loaded) liveX atBody
    rw [translate heuristic (.inl rfl)] at result
    obtain ⟨n, t, body, bound, pc, frame⟩ := result
    have nextT : t.regs.r8 = wordAt s pointer 24 := by
      exact (congrArg Regs.r8 frame.2.2).trans (by simp [xregs, bodyRegs])
    exact ⟨_, t, before.append body, by omega,
      by simpa only [pending, no, Bool.false_or, mode, if_true] using pc, nextT, frameX.trans frame.scan⟩
  have atBody : x.rip = address base 139 := by simpa only [mode, if_false] using pcX
  have result : BodyRun base x (strict x) 18 :=
    fetched_strict_body base x code (frameX.2.1.symm ▸ loaded) liveX atBody
  rw [translate strict (.inr rfl)] at result
  obtain ⟨n, t, body, bound, pc, frame⟩ := result
  have nextT : t.regs.r8 = wordAt s pointer 24 := by
    exact (congrArg Regs.r8 frame.2.2).trans (by simp [xregs, bodyRegs])
  exact ⟨_, t, before.append body, by omega,
    by simpa only [pending, no, Bool.false_or, mode, if_false] using pc, nextT, frameX.trans frame.scan⟩

inductive SlotChain (mem : Mem) (table : Val) : Val → List Val → Prop where
  | end : SlotChain mem table (-1) []
  | next {slot rest} : slot ≠ -1 →
      SlotChain mem table (mem.readSize .q (slotPointer table slot + 24)) rest →
      SlotChain mem table slot (slot :: rest)

private theorem slotPending_congr {s t : Cpu} (pointer : Val) (memory : t.mem = s.mem)
    (conn : t.regs.rsi = s.regs.rsi) (mode : t.regs.rdx = s.regs.rdx) :
    slotPending t pointer = slotPending s pointer := by
  simp [slotPending, streamView, strict, heuristic, strictAfterLost, sent, written, lost, streamLimit,
    connectionSent, connectionLimit, wordAt, memory, conn, mode] <;> rfl

theorem fetched_walk (base : Val) (s : Cpu) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 86)
    (mem : Mem) (table : Val) {slot : Val} {slots : List Val}
    (chain : SlotChain mem table slot slots) (memory : s.mem = mem)
    (baseReg : s.regs.rdi = table) (index : s.regs.r8 = slot) :
    let pending := slots.any (fun i => slotPending s (slotPointer table i))
    ∃ n t, ExactSteps base n s t ∧ n ≤ 30 * slots.length + 2 ∧
      t.rip = address base (exitOffset pending) ∧ ScanFrame s t := by
  intro pending
  induction chain generalizing s with
  | «end» =>
    obtain ⟨q, path, liveQ, memQ, regsQ, pcQ⟩ :=
      fetched_slot_sentinel base s loaded live entry (code 276 (by decide))
    refine ⟨2, q, path, by decide, ?_, (frameSame (liveQ.trans live.symm) memQ regsQ).scan⟩
    rw [index, if_pos rfl] at pcQ
    exact pcQ
  | @next slot rest valid _ ih =>
    obtain ⟨n, q, step, bound, pcQ, indexQ, frameQ⟩ :=
      fetched_iteration base s code loaded live entry (index.symm ▸ valid)
    rw [baseReg, index] at pcQ indexQ
    let hit := slotPending s (slotPointer table slot)
    change q.rip = address base (if hit then 266 else 86) at pcQ
    by_cases found : hit = true
    · have longer : 1 ≤ (slot :: rest).length := by simp
      refine ⟨n, q, step, by omega, ?_, frameQ⟩
      change q.rip = address base (exitOffset (hit || _))
      simp only [found, Bool.true_or]
      simpa only [found, if_true] using pcQ
    have missed := Bool.eq_false_iff.mpr found
    have nextPC : q.rip = address base 86 := by simpa only [missed, Bool.false_eq_true, if_false] using pcQ
    have baseQ : q.regs.rdi = table := (congrArg Regs.rdi frameQ.2.2).trans baseReg
    have memQ := frameQ.2.1.trans memory
    have nextIndex : q.regs.r8 = mem.readSize .q (slotPointer table slot + 24) := by
      simpa only [wordAt, memory] using indexQ
    obtain ⟨k, t, tail, limit, pc, frame⟩ := ih q (frameQ.2.1.symm ▸ loaded)
      (frameQ.1.trans live) nextPC memQ baseQ nextIndex
    have same : (rest.any fun i => slotPending q (slotPointer table i)) =
        (rest.any fun i => slotPending s (slotPointer table i)) := by
      apply congrArg (List.any rest)
      funext i
      have conn := congrArg Regs.rsi frameQ.2.2
      have selector := congrArg Regs.rdx frameQ.2.2
      exact slotPending_congr _ frameQ.2.1 conn selector
    rw [same] at pc
    refine ⟨_, t, step.append tail, ?_, ?_, frameQ.trans frame⟩
    · rw [List.length_cons]
      omega
    · change t.rip = address base (exitOffset (hit || _))
      simpa only [missed, Bool.false_or] using pc

private def connPointer (s : Cpu) : Val := s.regs.rdi + readWord s .rsi 0
private def selectedMode (s : Cpu) : Val := readWord s .rdx 0
private def selected (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := connPointer s, rdx := selectedMode s}}

def tablePointer (s : Cpu) : Val := s.regs.rdi + readWord s .rdi 928
def headSlot (s : Cpu) : Val := readWord (selected s) .rsi 2184

private def queued (s : Cpu) : Bool := readWord s .rsi 72 &&& 0x61c0 != 0 || readWord s .rsi 224 != -1

private def controlOrScan (s : Cpu) (slots : List Val) : Bool :=
  queued s || slots.any (fun i => slotPending s (slotPointer (tablePointer s) i))

private def gateOpen (s : Cpu) : Bool :=
  s.regs.rdx == 0 || (readWord s .rsi 8 == 2 && readWord s .rsi 1336 &&& 6 == 2)

def entryPending (s : Cpu) (slots : List Val) : Bool :=
  gateOpen (selected s) && controlOrScan (selected s) slots

private def preserved (r : Regs) : Regs := {scanRegs r with rdi := 0, rsi := 0, rdx := 0}

private def PrefixFrame (s t : Cpu) : Prop :=
  t.ms = s.ms ∧ t.mem = s.mem ∧ preserved t.regs = preserved s.regs

private theorem PrefixFrame.trans {s q t : Cpu} (a : PrefixFrame s q) (b : PrefixFrame q t) :
    PrefixFrame s t :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem ScanFrame.prefixFrame {s t : Cpu} (a : ScanFrame s t) : PrefixFrame s t :=
  ⟨a.1, a.2.1, congrArg (fun r : Regs => {r with rdi := 0, rsi := 0, rdx := 0}) a.2.2⟩

private theorem BodyFrame.prefixFrame {s t : Cpu} (a : BodyFrame s t) : PrefixFrame s t :=
  a.scan.prefixFrame

private def PrefixRun (base : Val) (s : Cpu) (pending : Bool) (bound : Nat) : Prop :=
  ∃ count t, ExactSteps base count s t ∧ count ≤ bound ∧
    t.rip = address base (exitOffset pending) ∧ PrefixFrame s t

private theorem PrefixRun.prepend {base : Val} {s q : Cpu} {n bound : Nat} {pending : Bool}
    (path : ExactSteps base n s q) (frame : PrefixFrame s q)
    (rest : PrefixRun base q pending bound) : PrefixRun base s pending (n + bound) := by
  obtain ⟨count, t, steps, limit, pc, restFrame⟩ := rest
  exact ⟨_, t, path.append steps, by omega, pc, frame.trans restFrame⟩

private theorem PrefixRun.weaken {base : Val} {s : Cpu} {pending : Bool} {left right : Nat}
    (run : PrefixRun base s pending left) (larger : left ≤ right) : PrefixRun base s pending right := by
  obtain ⟨count, t, path, limit, pc, frame⟩ := run
  exact ⟨count, t, path, Nat.le_trans limit larger, pc, frame⟩

private theorem controlsRun (base : Val) (s : Cpu) (slots : List Val) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 44)
    (chain : SlotChain s.mem (tablePointer s) (readWord s .rsi 2184) slots) :
    PrefixRun base s (controlOrScan s slots) (30 * slots.length + 8) := by
  obtain ⟨q, first, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_control_flags base s loaded live entry (code 266 (by decide))
  have frameQ := (frameSame (liveQ.trans live.symm) memQ regsQ).prefixFrame
  let ctl := readWord s .rsi 72 &&& 0x61c0 != 0
  let retire := readWord s .rsi 224 != -1
  change q.rip = address base (if ctl then 266 else 58) at pcQ
  change PrefixRun base s ((ctl || retire) || _) _
  by_cases yes : ctl = true
  · simp only [yes, Bool.true_or]
    exact ⟨2, q, first, by omega, by simpa only [yes, if_true] using pcQ, frameQ⟩
  have no := Bool.eq_false_iff.mpr yes
  have atRetire : q.rip = address base 58 := by simpa only [no, Bool.false_eq_true, if_false] using pcQ
  obtain ⟨t, second, liveT, memT, regsT, pcT⟩ :=
    fetched_retire_control base q (memQ.symm ▸ loaded) liveQ atRetire (code 266 (by decide))
  have frameT := frameQ.trans (frameSame (liveT.trans liveQ.symm) memT regsT).prefixFrame
  simp only [readWord, memQ, regsQ] at pcT
  change t.rip = address base (if retire then 266 else 72) at pcT
  simp only [no, Bool.false_or]
  by_cases work : retire = true
  · simp only [work, Bool.true_or]
    exact ⟨4, t, first.append second, by omega, by simpa only [work, if_true] using pcT, frameT⟩
  have empty := Bool.eq_false_iff.mpr work
  have atSetup : t.rip = address base 72 := by simpa only [empty, Bool.false_eq_true, if_false] using pcT
  obtain ⟨u, setup, liveU, memU, pcU, regsU⟩ :=
    fetched_stream_setup base t (frameT.2.1.symm ▸ loaded) liveT atSetup
  have allRegs := regsT.trans regsQ
  have allMem := frameT.2.1
  simp only [allRegs, allMem, readWord] at regsU
  change u.regs = {s.regs with rdi := tablePointer s, r8 := readWord s .rsi 2184} at regsU
  have frameU : PrefixFrame s u := ⟨liveU.trans live.symm, memU.trans allMem,
    by simp [preserved, scanRegs, bodyRegs, regsU]⟩
  have tblU : u.regs.rdi = tablePointer s := by simp [regsU]
  have idxU : u.regs.r8 = readWord s .rsi 2184 := by simp [regsU]
  obtain ⟨k, v, path, bound, pc, frame⟩ :=
    fetched_walk base u code (frameU.2.1.symm ▸ loaded) liveU pcU s.mem (tablePointer s)
      chain frameU.2.1 tblU idxU
  have pending :
      (slots.any (fun i => slotPending u (slotPointer (tablePointer s) i))) =
      (slots.any (fun i => slotPending s (slotPointer (tablePointer s) i))) := by
    apply congrArg (List.any slots)
    funext i
    exact slotPending_congr _ frameU.2.1 (by simp [regsU]) (by simp [regsU])
  rw [pending] at pc
  simp only [empty, Bool.false_or]
  exact ⟨_, v, ((first.append second).append setup).append path, by omega,
    pc, frameU.trans frame.prefixFrame⟩

private theorem controlOrScan_congr {s t : Cpu} (slots : List Val) (memory : t.mem = s.mem)
    (ptr : t.regs.rdi = s.regs.rdi) (conn : t.regs.rsi = s.regs.rsi)
    (mode : t.regs.rdx = s.regs.rdx) :
    controlOrScan t slots = controlOrScan s slots := by
  have tableEq : tablePointer t = tablePointer s := by simp [tablePointer, readWord, Regs.get, ptr, memory]
  simp only [controlOrScan, queued, readWord, Regs.get, memory, conn, tableEq]
  have same : (slots.any (fun i => slotPending t (slotPointer (tablePointer s) i))) =
      (slots.any (fun i => slotPending s (slotPointer (tablePointer s) i))) := by
    apply congrArg (List.any slots)
    funext i
    exact slotPending_congr _ memory conn mode
  rw [same]

private theorem strictEntry (base : Val) (s : Cpu) (slots : List Val) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 14)
    (chain : SlotChain s.mem (tablePointer s) (readWord s .rsi 2184) slots) :
    PrefixRun base s (((readWord s .rsi 8 == 2) && (readWord s .rsi 1336 &&& 6 == 2)) &&
      controlOrScan s slots) (30 * slots.length + 14) := by
  obtain ⟨q, gate, liveQ, memQ, regsQ, pcQ⟩ :=
    fetched_connection_state base s loaded live entry (code 276 (by decide))
  have frameQ := (frameSame (liveQ.trans live.symm) memQ regsQ).prefixFrame
  let active := readWord s .rsi 8 == 2
  change q.rip = address base (if active then 25 else 276) at pcQ
  change PrefixRun base s ((active && _) && _) _
  by_cases yes : active = true
  · have atFlags : q.rip = address base 25 := by simpa only [yes, if_true] using pcQ
    obtain ⟨t, check, liveT, memT, regsT, pcT⟩ :=
      fetched_application_flags base q (memQ.symm ▸ loaded) liveQ atFlags (code 276 (by decide))
    simp only [memQ, regsQ, readWord] at regsT pcT
    let ready := readWord s .rsi 1336 &&& 6 == 2
    change t.rip = address base (if ready then 44 else 276) at pcT
    change t.regs = {s.regs with rax := readWord s .rsi 1336 &&& 6} at regsT
    have fullMem := memT.trans memQ
    have frameT : PrefixFrame s t := ⟨liveT.trans live.symm, fullMem,
      by simp [preserved, scanRegs, bodyRegs, regsT]⟩
    simp only [yes, Bool.true_and]
    change PrefixRun base s (ready && _) _
    by_cases allowed : ready = true
    · have atControls : t.rip = address base 44 := by simpa only [allowed, if_true] using pcT
      have tbl : tablePointer t = tablePointer s := by simp [tablePointer, readWord, Regs.get, fullMem, regsT]
      have head : readWord t .rsi 2184 = readWord s .rsi 2184 := by simp [readWord, Regs.get, fullMem, regsT]
      have linked : SlotChain t.mem (tablePointer t) (readWord t .rsi 2184) slots := by
        rwa [fullMem, tbl, head]
      have result := controlsRun base t slots code (fullMem.symm ▸ loaded) liveT atControls linked
      rw [controlOrScan_congr slots fullMem (by simp [regsT]) (by simp [regsT]) (by simp [regsT])] at result
      simpa only [allowed, Bool.true_and, Nat.add_comm 6, Nat.add_assoc] using
        result.prepend (gate.append check) frameT
    have rejected := Bool.eq_false_iff.mpr allowed
    simp only [rejected, Bool.false_and]
    exact ⟨6, t, gate.append check, by omega,
      by simpa only [rejected, Bool.false_eq_true, if_false] using pcT, frameT⟩
  have no := Bool.eq_false_iff.mpr yes
  simp only [no, Bool.false_and]
  exact ⟨2, q, gate, by omega, by simpa only [no, Bool.false_eq_true, if_false] using pcQ, frameQ⟩

theorem fetched_prefix (base : Val) (s : Cpu) (slots : List Val) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 0)
    (chain : SlotChain s.mem (tablePointer s) (headSlot s) slots) :
    PrefixRun base s (entryPending s slots) (30 * slots.length + 19) := by
  obtain ⟨q, start, liveQ, memQ, pcQ, regsQ⟩ := fetched_arguments base s loaded live entry
  have frameQ : PrefixFrame s q := ⟨liveQ.trans live.symm, memQ,
    by simp [preserved, scanRegs, bodyRegs, regsQ]⟩
  obtain ⟨t, mode, liveT, memT, regsT, pcT⟩ :=
    fetched_mode base q (memQ.symm ▸ loaded) liveQ pcQ (code 44 (by decide))
  have frameT := frameQ.trans (frameSame (liveT.trans liveQ.symm) memT regsT).prefixFrame
  have fullReg := regsT.trans regsQ
  have shape : t.regs = (selected s).regs := fullReg
  have sel : t.regs.rdx = selectedMode s := by simp [shape, selected]
  rw [regsQ] at pcT
  change t.rip = address base (if selectedMode s = 0 then 44 else 14) at pcT
  have tbl : tablePointer t = tablePointer s := by
    simp [tablePointer, readWord, Regs.get, frameT.2.1, shape, selected]
  have first : readWord t .rsi 2184 = headSlot s := by
    simp [readWord, Regs.get, frameT.2.1, shape, selected, headSlot]
  have linked : SlotChain t.mem (tablePointer t) (readWord t .rsi 2184) slots := by
    rwa [frameT.2.1, tbl, first]
  have ctl : controlOrScan t slots = controlOrScan (selected s) slots :=
    controlOrScan_congr slots frameT.2.1 (congrArg Regs.rdi shape)
      (congrArg Regs.rsi shape) (congrArg Regs.rdx shape)
  by_cases heuristicMode : selectedMode s = 0
  · have atCtl : t.rip = address base 44 := by simpa only [heuristicMode, if_true] using pcT
    have result := controlsRun base t slots code (frameT.2.1.symm ▸ loaded) liveT atCtl linked
    rw [ctl] at result
    have gate : gateOpen (selected s) = true := by simp [gateOpen, selected, heuristicMode]
    simp only [entryPending, gate, Bool.true_and]
    exact (result.prepend (start.append mode) frameT).weaken (by omega)
  have atGate : t.rip = address base 14 := by simpa only [heuristicMode, if_false] using pcT
  have result := strictEntry base t slots code (frameT.2.1.symm ▸ loaded) liveT atGate linked
  have g : (gateOpen (selected s)) =
      ((readWord t .rsi 8 == 2) && (readWord t .rsi 1336 &&& 6 == 2)) := by
    have modeZero : ((selected s).regs.rdx == 0) = false := by simpa [selected] using heuristicMode
    simp only [gateOpen, modeZero, Bool.false_or, readWord, shape, frameT.2.1]
    rfl
  rw [ctl, ← g] at result
  exact (result.prepend (start.append mode) frameT).weaken (by omega)

theorem fetched_invocation (base : Val) (s : Cpu) (slots : List Val) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 0)
    (chain : SlotChain s.mem (tablePointer s) (headSlot s) slots)
    (codeApart : ∀ i < image.length, ∀ j < 8, address base i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ n t, ExactSteps base n s t ∧ n ≤ 30 * slots.length + 22 ∧ t.ms = none ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rax = 0 ∧
      preserved t.regs = {preserved s.regs with rsp := s.regs.rsp + 8} ∧
      t.mem = s.mem.writeSize .q s.regs.rcx (if entryPending s slots then 1 else 0) := by
  obtain ⟨count, q, prior, bound, pcQ, frame⟩ :=
    fetched_prefix base s slots code loaded live entry chain
  have output : q.regs.rcx = s.regs.rcx := by
    have out := congrArg Regs.rcx frame.2.2
    exact out
  have stack : q.regs.rsp = s.regs.rsp := by
    have sp := congrArg Regs.rsp frame.2.2
    exact sp
  have codeQ : ∀ i < image.length, ∀ j < 8, address base i ≠ q.regs.rcx + BitVec.ofNat 64 j := by
    simpa only [output] using codeApart
  have stackQ : ∀ i < 8, ∀ j < 8,
      q.regs.rsp + BitVec.ofNat 64 i ≠ q.regs.rcx + BitVec.ofNat 64 j := by
    simpa only [output, stack] using stackApart
  have canReturnQ : canonical (q.mem.readSize .q q.regs.rsp) = true := by
    simpa only [frame.2.1, stack] using canReturn
  obtain ⟨t, epilogue, memory, pc, liveT, regs⟩ :=
    fetched_exit base (entryPending s slots) q (frame.2.1.symm ▸ loaded)
      (frame.1.trans live) pcQ codeQ stackQ canReturnQ
  rw [frame.2.1, stack] at pc
  rw [frame.2.1, output] at memory
  refine ⟨_, t, prior.append epilogue, by omega, liveT, pc, by simp [regs], ?_, memory⟩
  rw [regs, stack]
  exact congrArg (fun r : Regs => {r with rsp := s.regs.rsp + 8}) frame.2.2

theorem read64_bytes (m : Mem) (address : Val) :
    m.readSize .q address = Quic.Expected.AppPending.read64 m.read address := by
  unfold Quic.Expected.AppPending.read64
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [List.foldl_cons, List.foldl_nil, Nat.reduceMul, Mem.readSize, Size.bytes, Mem.readN]
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
    i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
    i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero,
      BitVec.getLsbD_of_ge, BitVec.zeroExtend, Nat.testBit_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, decide_true, decide_false] <;>
    simp (config := {decide := true}) [BitVec.add_assoc] <;> rfl

private theorem written_byte_bounded (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a by simp,
        write_outside _ (a + 1) a (v >>> 8) n (fun j hj e => by bv_omega), Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        written_byte_bounded _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

theorem write64_bytes (m : Mem) (output value : Val) :
    (m.writeSize .q output value).read = Quic.Expected.AppPending.write64 m.read output value := by
  funext address
  unfold Quic.Expected.AppPending.write64
  by_cases inSpan : (address - output).toNat < 8
  · rw [if_pos inSpan]
    have atByte : output + BitVec.ofNat 64 (address - output).toNat = address := by
      rw [BitVec.ofNat_toNat]
      bv_omega
    have data := written_byte_bounded m 8 output value _ inSpan (by decide)
    rw [Nat.mul_comm] at data
    exact (congrArg (m.writeSize .q output value).read atByte).symm.trans data
  · rw [if_neg inSpan]
    apply write_outside
    intro i hi eq
    change i < 8 at hi
    apply inSpan
    rw [eq]
    have sub : output + BitVec.ofNat 64 i - output = BitVec.ofNat 64 i := by bv_omega
    rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · exact hi
    · omega

private theorem read64_low_byte (m : Mem) (address : Val) :
    (m.readSize .q address).truncate 8 = m.read address := by
  change (m.readN address 8).truncate 8 = m.read address
  rw [Mem.readN]
  apply BitVec.eq_of_getLsbD_eq
  intro k bound
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    decide_eq_true bound, Bool.true_and, show ¬ 8 ≤ k from by omega, decide_false, Bool.false_and,
    Bool.false_or, show k < 64 from by omega]
  simp

private theorem slotFormula (mode : Val) (c : Quic.Reference.AppPending.Connection)
    (s : Quic.Reference.AppPending.Stream) :
    (s.id != -1 && (s.flags &&& 1536 != 0 ||
      if mode = 0 then s.flags &&& 4224 != 0 || s.lost.truncate 8 != 0 ||
        decide (s.sent < s.written) || fin s.flags
      else (s.flags &&& 4096 != 0 && s.flags &&& 256 == 0) ||
        (s.flags &&& 2048 == 0 && (s.lost.truncate 8 != 0 ||
          if s.sent == s.written then s.flags &&& 128 != 0 || fin s.flags
          else decide (s.sent < s.written) && decide (s.sent < s.limit) &&
            decide (c.sent < c.limit))))) = Quic.AppPending.Model.streamDecision mode c s := by
  unfold Quic.AppPending.Model.streamDecision
  by_cases id : s.id = -1
  · simp [Quic.Reference.AppPending.noSlot, id]
  simp only [Quic.Reference.AppPending.noSlot, Bool.beq_eq_decide_eq, id, if_false, bne, Bool.not_false, Bool.true_and, decide_false, Bool.false_eq_true]
  by_cases modeEq : mode = 0
  · simp only [modeEq, if_true]
    repeat split <;> simp_all [fin, Quic.AppPending.Model.finMask, Bool.or_assoc, BitVec.not_le, BitVec.not_lt]
  have selector : (mode == 0) = false := by simpa using modeEq
  simp only [modeEq, selector, Bool.false_eq_true, if_false]
  by_cases before : s.sent < s.written
  · have unequal : s.sent ≠ s.written := by bv_omega
    have after : ¬s.written < s.sent := by bv_omega
    by_cases credit : s.sent < s.limit
    · have other : ¬s.limit ≤ s.sent := by bv_omega
      repeat split <;> simp_all [fin, Quic.AppPending.Model.finMask, bne, Bool.beq_eq_decide_eq, Bool.or_assoc, BitVec.not_le, BitVec.not_lt]
    · have other : s.limit ≤ s.sent := by bv_omega
      rw [show decide (s.sent < s.limit) = false from decide_eq_false credit]
      repeat split <;> simp_all [fin, Quic.AppPending.Model.finMask, bne, Bool.beq_eq_decide_eq, Bool.or_assoc, BitVec.not_le, BitVec.not_lt]
  · by_cases equal : s.sent = s.written
    · repeat split <;> simp_all [fin, Quic.AppPending.Model.finMask, bne, Bool.beq_eq_decide_eq, Bool.or_assoc, BitVec.not_le, BitVec.not_lt]
    · have after : s.written < s.sent := by bv_omega
      rw [show decide (s.sent < s.written) = false from decide_eq_false before]
      repeat split <;> simp_all [fin, Quic.AppPending.Model.finMask, bne, Bool.beq_eq_decide_eq, Bool.or_assoc, BitVec.not_le, BitVec.not_lt]

set_option maxHeartbeats 600000 in
private theorem slotPending_agrees (s : Cpu) (pointer : Val) :
    slotPending s pointer =
      if s.regs.rdx == 0 then Quic.Reference.AppPending.piggyback
        (Quic.Expected.AppPending.stream s.mem.read pointer)
      else Quic.Reference.AppPending.ready (Quic.Expected.AppPending.connection s.mem.read s.regs.rsi)
        (Quic.Expected.AppPending.stream s.mem.read pointer) := by
  rw [← Quic.AppPending.stream_agrees, ← slotFormula]
  simp only [slotPending, streamView, heuristic, strict, strictAfterLost, lost, sent, written,
    streamLimit, connectionSent, connectionLimit, wordAt, Quic.Expected.AppPending.stream,
    Quic.Expected.AppPending.connection, ← read64_bytes, read64_low_byte]
  rfl

set_option maxHeartbeats 600000 in
theorem entryPending_agrees (s : Cpu) (slots : List Val) :
    (if entryPending s slots then 1 else 0 : Val) =
      Quic.Expected.AppPending.expected s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx slots := by
  let q := selected s
  let c := Quic.Expected.AppPending.connection s.mem.read (connPointer s)
  let streams := slots.map (Quic.Expected.AppPending.stream s.mem.read ∘
    Quic.Expected.AppPending.slotAddress (tablePointer s))
  have active : (readWord q .rsi 8 == 2 && readWord q .rsi 1336 &&& 6 == 2) =
      Quic.Reference.AppPending.established c := by
    have gate := Quic.AppPending.key_gate_agrees c
    rw [bne, bne, ← Bool.not_and] at gate
    have stateGate := congrArg Bool.not gate
    simpa only [Bool.not_not, c, Quic.Expected.AppPending.connection, ← read64_bytes,
      readWord, Regs.get, q, selected] using stateGate
  have control : queued q = Quic.Reference.AppPending.control c := by
    have matchCtl := Quic.AppPending.control_agrees c
    simpa only [queued, Quic.AppPending.Model.controlMask, c, Quic.Expected.AppPending.connection,
      ← read64_bytes, readWord, Regs.get, q, selected, Quic.Reference.AppPending.noSlot] using matchCtl
  have any : (slots.any fun i => slotPending q (slotPointer (tablePointer q) i)) =
      streams.any (if q.regs.rdx == 0 then Quic.Reference.AppPending.piggyback else
        Quic.Reference.AppPending.ready c) := by
    unfold streams
    rw [List.any_map]
    apply congrArg (List.any slots)
    funext i
    rw [slotPending_agrees]
    split <;> rfl
  have resultEq : Quic.Expected.AppPending.expected s.mem.read s.regs.rdi s.regs.rsi s.regs.rdx slots =
      (if Quic.Reference.AppPending.pending c streams q.regs.rdx then 1 else 0) := by
    simp only [Quic.Expected.AppPending.expected, Quic.Expected.AppPending.connectionAddress,
      Quic.Expected.AppPending.tableAddress, ← read64_bytes, c, streams, tablePointer, connPointer,
      q, selected, selectedMode, readWord, Regs.get]
    have zero (v : Val) : v + 0 = v := BitVec.add_zero v
    simp only [zero]
  rw [resultEq]
  change (if (q.regs.rdx == 0 || (readWord q .rsi 8 == 2 && readWord q .rsi 1336 &&& 6 == 2)) &&
    (queued q || slots.any (fun i => slotPending q (slotPointer (tablePointer q) i))) then 1 else 0) = _
  simp only [active, control, any]
  unfold Quic.Reference.AppPending.pending
  cases mode : (q.regs.rdx == 0) <;> simp [mode]

theorem slotChain_expected (m : Mem) (table : Val) {index : Val} {slots : List Val}
    (chain : SlotChain m table index slots) :
    Quic.Expected.AppPending.Slots m.read table index slots := by
  induction chain with
  | «end» => exact .end
  | @next slot rest valid linked ih =>
    apply Quic.Expected.AppPending.Slots.next valid
    rwa [← read64_bytes]

theorem fetched_expected (base : Val) (s : Cpu) (slots : List Val) (code : CanonicalCode base)
    (loaded : Loaded base s.mem) (live : s.ms = none) (entry : s.rip = address base 0)
    (chain : SlotChain s.mem (tablePointer s) (headSlot s) slots)
    (codeApart : ∀ i < image.length, ∀ j < 8, address base i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (stackApart : ∀ i < 8, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rcx + BitVec.ofNat 64 j)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ n t, ExactSteps base n s t ∧ n ≤ 30 * slots.length + 22 ∧ t.ms = none ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧
      preserved t.regs = {preserved s.regs with rsp := s.regs.rsp + 8} ∧
      Quic.Expected.AppPending.Outcome s.mem.read t.mem.read
        s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx t.regs.rax slots := by
  obtain ⟨n, t, steps, bound, alive, ret, status, regs, memory⟩ :=
    fetched_invocation base s slots code loaded live entry chain codeApart stackApart canReturn
  exact ⟨n, t, steps, bound, alive, ret, regs, status, by rw [memory, write64_bytes, entryPending_agrees]⟩

#print axioms fetched_expected

#print axioms fetched_invocation
#print axioms fetched_prefix
#print axioms fetched_walk
#print axioms fetched_iteration
#print axioms fetched_strict_body
#print axioms fetched_heuristic_body

end Quic.AppPending.X86_64
