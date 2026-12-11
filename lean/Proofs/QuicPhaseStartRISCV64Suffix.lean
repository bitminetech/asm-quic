import Proofs.QuicPhaseStartRISCV64SuffixSteps

noncomputable section
namespace Quic.PhaseStart.RISCV64
open Quic.CloseTimer (checkedDeadline checkedAdd)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event countOffset)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → regidx := .Regidx

def savedValue (c : Call) (i : Nat) : Word :=
  match i with | 0 => c.returnPC | 1 => c.conn | _ => c.clock

private theorem savedSlot (p : Placement) (c : Call) (e : Entry p c) (i : Nat) (hi : i < 3) :
    mappedBytes (view p (prefixMemory p c)) (slot c i) 8 = savedValue c i := by
  let a := patchWord c.initial (p.physical (slot c 0)) c.returnPC
  let b := patchWord a (p.physical (slot c 1)) c.conn
  let d := patchWord b (p.physical (slot c 2)) c.clock
  let f := patchWord d (p.physical (slot c 3)) 2
  have loc := stackLoc c i (by omega)
  have countOther : c.conn + phaseFirstOffset ≠ slot c i := connStackDiff p c e 0x7e8 i (by decide) (by omega)
  have other (j : Nat) (hj : j < 5) (different : j ≠ i) (st : RAMMachine) (v : Word) :=
    mappedWriteOther p c e st (slot c j) (slot c i) v (stackLoc c j hj) loc (slotDiff c j i hj (by omega) different)
  refine (mappedWriteOther p c e f (c.conn + phaseFirstOffset) (slot c i) (nextPN p c) (firstLoc c) loc countOther).trans
    ((other 3 (by decide) (by omega) d 2).trans ?_)
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact (other 2 (by decide) (by decide) b c.clock).trans
      ((other 1 (by decide) (by decide) a c.conn).trans
        (mappedWrite p c e c.initial (slot c 0) c.returnPC (stackLoc c 0 (by decide))))
  · exact (other 2 (by decide) (by decide) b c.clock).trans
      (mappedWrite p c e a (slot c 1) c.conn (stackLoc c 1 (by decide)))
  · exact mappedWrite p c e b (slot c 2) c.clock (stackLoc c 2 (by decide))

theorem resumedSlot (p : Placement) (c : Call) (e : Entry p c) (i : Nat) (hi : i < 3) :
    mappedBytes (view p (throughCallMemory p c)) (slot c i) 8 = savedValue c i := by
  have orig := savedSlot p c e i hi
  unfold throughCallMemory
  cases postPeriod p c with
  | none => exact orig
  | some pto =>
    exact (mappedWriteOther p c e (prefixMemory p c) (slot c 4) (slot c i) pto
      (stackLoc c 4 (by decide)) (stackLoc c i (by omega)) (slotDiff c 4 i (by decide) (by omega) (by omega))).trans orig

theorem resumedPeriod (p : Placement) (c : Call) (e : Entry p c) (value : Word)
    (h : postPeriod p c = some value) :
    mappedBytes (view p (throughCallMemory p c)) (slot c 4) 8 = value := by
  unfold throughCallMemory
  rw [h]
  exact mappedWrite p c e (prefixMemory p c) (slot c 4) value (stackLoc c 4 (by decide))

theorem loadRegAt {p : Placement} {c : Call} {s : RAMMachine} {i width : Nat}
    {inst : instruction} (e : Entry p c) (frame : Frame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) (site : StaticSite i width inst)
    (obs : observe c.base s = some (relativeAddress c.base i, some (loc, 8), none))
    (src dst : regidx) (imm : BitVec 12) (reg : Register) (v : RegisterType reg)
    (notNext : Register.nextPC ≠ reg)
    (srcValue : Word)
    (srcRead : (rX_bits src).run (stage c s i width) = .ok srcValue (stage c s i width))
    (addr : srcValue + sign_extend (m := 64) imm = loc)
    (readable : loc ∈ writeLocations c ++ keptInputs c) (aligned : loc.toNat % 8 = 0)
    (word : Word) (value : mappedBytes (view p s) loc 8 = word)
    (scalar : execute inst = execute_LOAD imm src dst false 8)
    (write : (wX_bits dst word).run (stage c s i width) = .ok () (put (stage c s i width) reg v)) :
    Fetched c.base s [(relativeAddress c.base i, some (loc, 8), none)] (stepReg c s i width reg v) := by
  apply retireRegAt e frame pc site obs reg v notNext
  rw [scalar]
  let st := stage c s i width
  have lease := loadMapped p c st e (frameReg frame .nextPC _ (by simp [maintained]))
    src srcValue loc imm addr readable aligned srcRead
  rw [(mappedMemEq p st s loc rfl).trans value] at lease
  exact executeLoad st _ src dst imm word lease write

theorem spillReadObs (c : Call) (s : RAMMachine) (off slotIndex : Nat)
    (which : (off = 30 ∧ slotIndex = 4) ∨ (off = 32 ∧ slotIndex = 2) ∨
      (off = 64 ∧ slotIndex = 1) ∨ (off = 72 ∧ slotIndex = 0))
    (pc : s.regs.get? .PC = some (relativeAddress c.base off)) (sp : s.regs.get? .x2 = some (frameBase c)) :
    observe c.base s = some (relativeAddress c.base off, some (slot c slotIndex, 8), none) := by
  unfold observe
  rw [pc]
  have bound : off < 2^64 := by omega
  simp only [bind, Option.bind_some, delta c.base off bound]
  rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [sp]
  · rfl
  · rfl
  · rfl
  · change some (relativeAddress c.base 72, some (frameBase c, 8), none) =
      some (relativeAddress c.base 72, some (frameBase c + 0#64, 8), none)
    rw [BitVec.add_zero]


private theorem readStackPointer (c : Call) (s : RAMMachine) (i width : Nat)
    (sp : s.regs.get? .x2 = some (frameBase c)) :
    (rX_bits (r 2)).run (stage c s i width) = .ok (frameBase c) (stage c s i width) := by
  have atSP : (stage c s i width).regs.get? .x2 = some (frameBase c) :=
    (read_put_other _ _ _ _ (by decide)).trans sp
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x2 _ atSP

private theorem readClock (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 30))
    (sp : s.regs.get? .x2 = some (frameBase c)) (mem : s.mem = (throughCallMemory p c).mem)
    (period : Word) (h : postPeriod p c = some period) :
    ∃ t, Fetched c.base s (loadsTrace c) t ∧ Frame p c t ∧
      t.regs.get? .PC = some (relativeAddress c.base 38) ∧ t.regs.get? .x5 = some (snapshot p c) ∧
      t.regs.get? .x6 = some period ∧ t.mem = s.mem ∧ t.regs.get? .x2 = some (frameBase c) := by
  let a := stepReg c s 30 2 .x6 period
  let b := stepReg c a 32 2 .x11 c.clock
  let t := stepReg c b 34 4 .x5 (snapshot p c)
  have aFrame : Frame p c a := stepRegFrame frame (by simp [maintained])
  have bFrame : Frame p c b := stepRegFrame aFrame (by simp [maintained])
  have aPc : a.regs.get? .PC = some (relativeAddress c.base 32) := read_put _ _ _
  have bPc : b.regs.get? .PC = some (relativeAddress c.base 34) := read_put _ _ _
  have aSp : a.regs.get? .x2 = some (frameBase c) :=
    (stepRegOther c s 30 2 .x6 .x2 period (by decide) (by decide) (by decide)).trans sp
  have bSp : b.regs.get? .x2 = some (frameBase c) :=
    (stepRegOther c a 32 2 .x11 .x2 c.clock (by decide) (by decide) (by decide)).trans aSp
  have pto := (mappedMemEq p s _ (slot c 4) mem).trans (resumedPeriod p c e period h)
  have clockPtr := (mappedMemEq p a (throughCallMemory p c) (slot c 2) mem).trans
    (resumedSlot p c e 2 (by decide))
  have clock := mappedInput p c e b bFrame c.clock (by simp [keptInputs])
  have first : Fetched c.base s [(relativeAddress c.base 30, some (slot c 4, 8), none)] a :=
    loadRegAt e frame pc site30 (spillReadObs c s 30 4 (by decide) pc sp)
      (r 2) (r 6) 32 .x6 period (by decide) (frameBase c) (readStackPointer c s 30 2 sp) rfl
      (List.mem_append_left _ (stackLoc c 4 (by decide))) (slotAlign p c e 4) period pto rfl rfl
  have second : Fetched c.base a [(relativeAddress c.base 32, some (slot c 2, 8), none)] b :=
    loadRegAt e aFrame aPc site32 (spillReadObs c a 32 2 (by decide) aPc aSp)
      (r 2) (r 11) 16 .x11 c.clock (by decide) (frameBase c) (readStackPointer c a 32 2 aSp) rfl
      (List.mem_append_left _ (stackLoc c 2 (by decide))) (slotAlign p c e 2) c.clock clockPtr rfl rfl
  have clkReg : b.regs.get? .x11 = some c.clock := stepRegValue _ _ _ _ _ _ (by decide)
  have clkStage : (stage c b 34 4).regs.get? .x11 = some c.clock :=
    (read_put_other _ _ _ _ (by decide)).trans clkReg
  have clkSource : (rX_bits (r 11)).run (stage c b 34 4) = .ok c.clock (stage c b 34 4) := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read _ .x11 _ clkStage
  have obs : observe c.base b = some (relativeAddress c.base 34, some (c.clock, 8), none) := by
    unfold observe
    rw [bPc]
    simp only [bind, Option.bind_some, delta c.base 34 (by decide), clkReg]
    rfl
  have third : Fetched c.base b [(relativeAddress c.base 34, some (c.clock, 8), none)] t :=
    loadRegAt e bFrame bPc site34 obs (r 11) (r 5) 0 .x5 (snapshot p c) (by decide) c.clock
      clkSource (BitVec.add_zero _) (List.mem_append_right _ (by simp [keptInputs])) e.clockExtent.1
      (snapshot p c) clock rfl rfl
  have bPto : b.regs.get? .x6 = some period :=
    (stepRegOther c a 32 2 .x11 .x6 c.clock (by decide) (by decide) (by decide)).trans
      (stepRegValue c s 30 2 .x6 period (by decide))
  exact ⟨t, join first (join second third), stepRegFrame bFrame (by simp [maintained]), read_put _ _ _,
    stepRegValue _ _ _ _ _ _ (by decide),
    (stepRegOther c b 34 4 .x5 .x6 (snapshot p c) (by decide) (by decide) (by decide)).trans bPto,
    rfl, (stepRegOther c b 34 4 .x5 .x2 (snapshot p c) (by decide) (by decide) (by decide)).trans bSp⟩

private theorem arithmeticPath (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (fr : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 38))
    (now period : Word) (current : s.regs.get? .x5 = some now) (pto : s.regs.get? .x6 = some period) :
    ∃ t, Fetched c.base s (deadlineTrace c now (some period)) t ∧ Frame p c t ∧
      t.regs.get? .PC = some (relativeAddress c.base 64) ∧
      t.regs.get? .x5 = some (checkedDeadline now (some period)) ∧
      t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨a, aRun, aFrame, aPc, aSum, aPto, aMem, aSp⟩ :=
    addAndBranch p c s e fr 38 (by simp) pc now period current pto
  by_cases first : (now + period).toNat < period.toNat
  · obtain ⟨t, run, frame, ip, out, mem, sp⟩ := capDeadline p c a e aFrame
      (by simpa only [if_pos first] using aPc)
    exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_pos first] using join aRun run,
      frame, ip, by simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_pos first,
        Option.bind_none] using out, mem.trans aMem, sp.trans aSp⟩
  have aNext : a.regs.get? .PC = some (relativeAddress c.base 44) := by simpa only [if_neg first] using aPc
  obtain ⟨b, bRun, bFrame, bPc, bSum, bPto, bMem, bSp⟩ :=
    addAndBranch p c a e aFrame 44 (by simp) aNext _ period aSum aPto
  by_cases second : (now + period + period).toNat < period.toNat
  · obtain ⟨t, run, frame, ip, out, mem, sp⟩ := capDeadline p c b e bFrame
      (by simpa only [if_pos second] using bPc)
    exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_neg first, if_pos second, List.append_assoc]
        using join aRun (join bRun run),
      frame, ip, (by
        simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_neg first, if_pos second,
          Option.bind_none] using out), mem.trans (bMem.trans aMem), sp.trans (bSp.trans aSp)⟩
  have bNext : b.regs.get? .PC = some (relativeAddress c.base 50) := by simpa only [if_neg second] using bPc
  obtain ⟨d, dRun, dFrame, dPc, dSum, _, dMem, dSp⟩ :=
    addAndBranch p c b e bFrame 50 (by simp) bNext _ period bSum bPto
  by_cases third : (now + period + period + period).toNat < period.toNat
  · obtain ⟨t, run, frame, ip, out, mem, sp⟩ := capDeadline p c d e dFrame
      (by simpa only [if_pos third] using dPc)
    exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_neg first, if_neg second, if_pos third,
        List.append_assoc] using join aRun (join bRun (join dRun run)),
      frame, ip, (by
        simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_neg first, if_neg second,
          if_pos third, Option.bind_none] using out), mem.trans (dMem.trans (bMem.trans aMem)),
      sp.trans (dSp.trans (bSp.trans aSp))⟩
  have dNext : d.regs.get? .PC = some (relativeAddress c.base 56) := by simpa only [if_neg third] using dPc
  obtain ⟨t, run, frame, ip, out, mem, sp⟩ := finiteDeadline p c d e dFrame dNext _ dSum
  exact ⟨t, by simpa only [deadlineTrace, checkedAdd, if_neg first, if_neg second, if_neg third,
      List.append_assoc] using join aRun (join bRun (join dRun run)),
    frame, ip, (by
      simpa only [checkedDeadline, bind, Option.bind_some, checkedAdd, if_neg first, if_neg second,
        if_neg third] using out), mem.trans (dMem.trans (bMem.trans aMem)), sp.trans (dSp.trans (bSp.trans aSp))⟩

private theorem ptoStatus (p : Placement) (c : Call) :
    (Quic.PTOPeriodUncapped.result (ptoInputs p c)).1 = if (postPeriod p c).isSome then 0 else 2 := by
  have general (ok : Prop) [Decidable ok] (period : Word) :
      (if ok then (0#64, some period) else (2#64, none)).1 =
        if (if ok then (0#64, some period) else (2#64, none)).2.isSome then 0 else 2 := by
    by_cases h : ok <;> simp [h]
  exact general _ _

private theorem runDeadline (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (continuation c))
    (sp : s.regs.get? .x2 = some (frameBase c)) (mem : s.mem = (throughCallMemory p c).mem)
    (status : s.regs.get? .x10 = some (Quic.PTOPeriodUncapped.result (ptoInputs p c)).1) :
    ∃ t, Fetched c.base s ([plain c 28] ++
      (match postPeriod p c with | none => [] | some _ => loadsTrace c) ++
      deadlineTrace c (snapshot p c) (postPeriod p c)) t ∧ Frame p c t ∧
      t.regs.get? .PC = some (relativeAddress c.base 64) ∧
      t.regs.get? .x5 = some (checkedDeadline (snapshot p c) (postPeriod p c)) ∧
      t.mem = (throughCallMemory p c).mem ∧ t.regs.get? .x2 = some (frameBase c) := by
  let st := (Quic.PTOPeriodUncapped.result (ptoInputs p c)).1
  let t := branchState c s 28 2 62 (st != 0)
  have route : Fetched c.base s [plain c 28] t := branchStatus p c s e frame pc st status
  have fr : Frame p c t := branchFrame frame
  have ip := branchPC c s 28 2 62 (st != 0)
  have tm := (branchMem c s 28 2 62 (st != 0)).trans mem
  have ts := (branchOther c s 28 2 62 (st != 0) .x2 (by decide) (by decide)).trans sp
  cases period : postPeriod p c with
  | none =>
    have hs : st = 2 := by unfold st; rw [ptoStatus, period]; rfl
    have target : t.regs.get? .PC = some (relativeAddress c.base 62) := by
      change t.regs.get? .PC = some (relativeAddress c.base (if st != 0 then 62 else 28 + 2)) at ip
      rw [hs] at ip
      exact ip
    obtain ⟨out, tail, keep, next, value, outMem, outSp⟩ := capDeadline p c t e fr target
    exact ⟨out, join route tail, keep, next, value, outMem.trans tm, outSp.trans ts⟩
  | some v =>
    have hs : st = 0 := by unfold st; rw [ptoStatus, period]; rfl
    have target : t.regs.get? .PC = some (relativeAddress c.base 30) := by
      change t.regs.get? .PC = some (relativeAddress c.base (if st != 0 then 62 else 28 + 2)) at ip
      rw [hs] at ip
      exact ip
    obtain ⟨q, loads, qFrame, qPc, now, periodReg, qMem, qSp⟩ := readClock p c t e fr target ts tm v period
    obtain ⟨out, tail, outFrame, outPc, deadline, outMem, outSp⟩ :=
      arithmeticPath p c q e qFrame qPc (snapshot p c) v now periodReg
    exact ⟨out, by simpa only [List.append_assoc] using join route (join loads tail),
      outFrame, outPc, deadline, outMem.trans (qMem.trans tm), outSp.trans qSp⟩


private theorem deadlineLoc (c : Call) : c.conn + previousUntilOffset ∈ writeLocations c := by
  simp [writeLocations]

private theorem storeDeadlineAt (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 66))
    (adr : s.regs.get? .x11 = some c.conn) (value : Word) (stored : s.regs.get? .x5 = some value) :
    Fetched c.base s [(relativeAddress c.base 66, none, some (c.conn + previousUntilOffset, 8))]
      (stepStore p c s 66 4 (c.conn + previousUntilOffset) value) := by
  let st := stage c s 66 4
  let a := c.conn + previousUntilOffset
  have addr : st.regs.get? .x11 = some c.conn :=
    (read_put_other _ _ _ _ (by decide)).trans adr
  have data : st.regs.get? .x5 = some value :=
    (read_put_other _ _ _ _ (by decide)).trans stored
  have baseValue : (rX_bits (r 11)).run st = .ok c.conn st := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read st .x11 _ addr
  have dataValue : (rX_bits (r 5)).run st = .ok value st := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read st .x5 _ data
  have evt : observe c.base s = some (relativeAddress c.base 66, none, some (a, 8)) := by
    unfold observe
    rw [pc]
    simp only [bind, Option.bind_some, delta c.base 66 (by decide), adr]
    rfl
  have ram := e.platform.store st (frameReg frame .nextPC _ (by simp [maintained])) a (deadlineLoc c)
  exact retireStoreAt e frame pc site66 evt a value
    (run_store_word (r 5) 0x7d8 ram (connAlign p c e 0x7d8 (by decide)) (r 11) baseValue rfl dataValue)

private theorem closeStore (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 64))
    (sp : s.regs.get? .x2 = some (frameBase c)) (mem : s.mem = (throughCallMemory p c).mem)
    (date : Word) (dateReg : s.regs.get? .x5 = some date) :
    ∃ out, Fetched c.base s ((finishTrace c).take 2) out ∧ Frame p c out ∧
      out.regs.get? .PC = some (relativeAddress c.base 70) ∧ out.regs.get? .x2 = some (frameBase c) ∧
      out.mem = (finishMemory p c (throughCallMemory p c) date).mem := by
  let a := stepReg c s 64 2 .x11 c.conn
  let out := stepStore p c a 66 4 (c.conn + previousUntilOffset) date
  have pin := (mappedMemEq p s (throughCallMemory p c) (slot c 1) mem).trans (resumedSlot p c e 1 (by decide))
  have first : Fetched c.base s [(relativeAddress c.base 64, some (slot c 1, 8), none)] a :=
    loadRegAt e frame pc site64 (spillReadObs c s 64 1 (by decide) pc sp)
      (r 2) (r 11) 8 .x11 c.conn (by decide) (frameBase c) (readStackPointer c s 64 2 sp) rfl
      (List.mem_append_left _ (stackLoc c 1 (by decide))) (slotAlign p c e 1) c.conn pin rfl rfl
  have fr : Frame p c a := stepRegFrame frame (by simp [maintained])
  have seen : a.regs.get? .x5 = some date :=
    (stepRegOther c s 64 2 .x11 .x5 c.conn (by decide) (by decide) (by decide)).trans dateReg
  have second := storeDeadlineAt p c a e fr (read_put _ _ _)
    (stepRegValue c s 64 2 .x11 c.conn (by decide)) date seen
  have aSP : a.regs.get? .x2 = some (frameBase c) :=
    (stepRegOther c s 64 2 .x11 .x2 c.conn (by decide) (by decide) (by decide)).trans sp
  have outSP : out.regs.get? .x2 = some (frameBase c) :=
    (stepStoreOther p c a 66 4 (c.conn + previousUntilOffset) date .x2 (by decide) (by decide)).trans aSP
  exact ⟨out, join first second, stepStoreFrame e fr (deadlineLoc c),
    read_put _ _ _, outSP, wordMem a (throughCallMemory p c) (p.physical (c.conn + previousUntilOffset)) date mem⟩

private theorem returnSlot (p : Placement) (c : Call) (e : Entry p c) :
    mappedBytes (view p (finalMemory p c)) (slot c 0) 8 = c.returnPC := by
  let date := checkedDeadline (snapshot p c) (postPeriod p c)
  let m := throughCallMemory p c
  have loc : slot c 0 ∈ writeLocations c := stackLoc c 0 (by decide)
  have sep : c.conn + previousUntilOffset ≠ slot c 0 := connStackDiff p c e 0x7d8 0 (by decide) (by decide)
  exact (mappedWriteOther p c e m (c.conn + previousUntilOffset) (slot c 0) date (deadlineLoc c) loc sep).trans
    (resumedSlot p c e 0 (by decide))

set_option maxHeartbeats 1000000 in

private theorem returnFromTimer (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 70))
    (sp : s.regs.get? .x2 = some (frameBase c)) (mem : s.mem = (finalMemory p c).mem) :
    ∃ t, Fetched c.base s ((finishTrace c).drop 2) t ∧ Frame p c t ∧
      t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x10 = some 0 ∧ t.mem = (finalMemory p c).mem := by
  let a := stepReg c s 70 2 .x10 0
  let b := stepReg c a 72 2 .x1 c.returnPC
  let d := stepReg c b 74 2 .x2 c.stack
  let z := stage c d 76 2
  let j := put z .nextPC c.returnPC
  let t := put j .PC c.returnPC
  have first : Fetched c.base s [plain c 70] a :=
    retireRegAt e frame pc site70 (plainAt c.base s 70 pc (by decide) (by decide)) .x10 0
      (by decide) (add_immediate 0 (r 0) (r 10) 0 rfl rfl)
  have fa : Frame p c a := stepRegFrame frame (by simp [maintained])
  have pa : a.regs.get? .PC = some (relativeAddress c.base 72) := read_put _ _ _
  have sa := (stepRegOther c s 70 2 .x10 .x2 0 (by decide) (by decide) (by decide)).trans sp
  have pin := (mappedMemEq p a (finalMemory p c) (slot c 0) mem).trans (returnSlot p c e)
  have second : Fetched c.base a [(relativeAddress c.base 72, some (slot c 0, 8), none)] b :=
    loadRegAt e fa pa site72 (spillReadObs c a 72 0 (by decide) pa sa)
      (r 2) (r 1) 0 .x1 c.returnPC (by decide) (frameBase c) (readStackPointer c a 72 2 sa) rfl
      (List.mem_append_left _ (stackLoc c 0 (by decide))) (slotAlign p c e 0) c.returnPC pin rfl rfl
  have fb : Frame p c b := stepRegFrame fa (by simp [maintained])
  have pb : b.regs.get? .PC = some (relativeAddress c.base 74) := read_put _ _ _
  have sb := (stepRegOther c a 72 2 .x1 .x2 c.returnPC (by decide) (by decide) (by decide)).trans sa
  have restored : frameBase c + 48#64 = c.stack := by unfold frameBase; bv_omega
  have adjust : (execute (.C_ADDI16SP 3)).run (stage c b 74 2) =
      .ok (.Retire_Success ()) (put (stage c b 74 2) .x2 c.stack) := by
    change (execute_ITYPE 48 (r 2) (r 2) .ADDI).run (stage c b 74 2) = _
    apply add_immediate 48 (r 2) (r 2) (frameBase c) (readStackPointer c b 74 2 sb)
    change EStateM.Result.ok () (put (stage c b 74 2) .x2 (frameBase c + 48#64)) = _
    rw [restored]
  have third : Fetched c.base b [plain c 74] d :=
    retireRegAt e fb pb site74 (plainAt c.base b 74 pb (by decide) (by decide)) .x2 c.stack
      (by decide) adjust
  have fd : Frame p c d := stepRegFrame fb (by simp [maintained])
  have pd : d.regs.get? .PC = some (relativeAddress c.base 76) := read_put _ _ _
  have rd : d.regs.get? .x1 = some c.returnPC :=
    (stepRegOther c b 74 2 .x2 .x1 c.stack (by decide) (by decide) (by decide)).trans
      (stepRegValue c a 72 2 .x1 c.returnPC (by decide))
  have fz : Frame p c z := frameReg fd .nextPC _ (by simp [maintained])
  have rz : z.regs.get? .x1 = some c.returnPC := (read_put_other _ _ _ _ (by decide)).trans rd
  have fetched := fetchAt p c d e fd 76 (by decide) pd
  simp only [show isRVC (halfword 76) = true from by decide, if_true] at fetched
  have semantics := retire_compressed (after := j) execute (halfword 76) (.C_JR (r 1)) _
    c.returnPC pd fetched (decode76 d (e.platform.cpu d fd).1)
  rw [advance c.base 76 2] at semantics
  have fourth : Fetched c.base d [plain c 76] t := by
    refine .next (plainAt c.base d 76 pd (by decide) (by decide)) (semantics ?_ (read_put _ _ _)) (.done _)
    exact run_link_return z c.returnPC (relativeAddress c.base 78) rz (nextAlong c d 76 2)
      e.returnAlign (e.platform.cpu z fz).1 (e.platform.cpu z fz).2
  have tf : Frame p c t :=
    frameReg (frameReg fz .nextPC _ (by simp [maintained])) .PC _ (by simp [maintained])
  have preserved (reg : Register) (a : reg ≠ .PC) (b : reg ≠ .nextPC) :
      t.regs.get? reg = d.regs.get? reg :=
    (read_put_other _ _ _ _ a).trans ((read_put_other _ _ _ _ b).trans (read_put_other _ _ _ _ b))
  have av := stepRegValue c s 70 2 .x10 0 (by decide)
  have bv := (stepRegOther c a 72 2 .x1 .x10 c.returnPC (by decide) (by decide) (by decide)).trans av
  have dv := (stepRegOther c b 74 2 .x2 .x10 c.stack (by decide) (by decide) (by decide)).trans bv
  exact ⟨t, join first (join second (join third fourth)), tf, read_put _ _ _,
    (preserved .x1 (by decide) (by decide)).trans rd,
    (preserved .x2 (by decide) (by decide)).trans (stepRegValue c b 74 2 .x2 _ (by decide)),
    (preserved .x10 (by decide) (by decide)).trans dv, mem⟩

private theorem suffixLength (p : Placement) (c : Call) : (suffixTrace p c).length ≤ 19 := by
  unfold suffixTrace deadlineTrace
  cases postPeriod p c with
  | none => exact (by decide : 8 ≤ 19)
  | some v =>
    cases one : checkedAdd (snapshot p c) v with
    | none => simp only [one]; exact (by decide : 13 ≤ 19)
    | some a =>
      cases two : checkedAdd a v with
      | none => simp only [one, two]; exact (by decide : 15 ≤ 19)
      | some b =>
        cases three : checkedAdd b v with
        | none => simp only [one, two, three]; exact (by decide : 17 ≤ 19)
        | some d =>
          by_cases hd : d = -1
          · simp only [one, two, three, if_pos hd]; exact (by decide : 19 ≤ 19)
          · simp only [one, two, three, if_neg hd]; exact (by decide : 18 ≤ 19)

theorem suffix_equal : SuffixExpected := by
  intro p c s e frame pc sp status mem
  obtain ⟨a, start, af, ap, date, am, asp⟩ := runDeadline p c s e frame pc sp mem status
  let deadline := checkedDeadline (snapshot p c) (postPeriod p c)
  obtain ⟨b, close, bf, bp, bsp, bm⟩ := closeStore p c a e af ap asp am deadline date
  obtain ⟨t, ret, tf, tp, ra, stack, ok, tm⟩ := returnFromTimer p c b e bf bp bsp bm
  have trace : (finishTrace c).take 2 ++ (finishTrace c).drop 2 = finishTrace c := rfl
  refine ⟨t, ?_, tf, tp, ra, stack, ok, tm, suffixLength p c⟩
  have run := join start (join close ret)
  simpa only [trace, List.append_assoc, suffixTrace] using run

end Quic.PhaseStart.RISCV64
