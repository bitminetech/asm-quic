import Proofs.QuicCloseTimerRISCV64SuffixSteps

noncomputable section
namespace Quic.CloseTimer.RISCV64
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
  have countOther : c.conn + countOffset ≠ slot c i := connStackDiff p c e 2296 i (by decide) (by omega)
  have other (j : Nat) (hj : j < 5) (different : j ≠ i) (st : RAMMachine) (v : Word) :=
    mappedWriteOther p c e st (slot c j) (slot c i) v (stackLoc c j hj) loc (slotDiff c j i hj (by omega) different)
  refine (mappedWriteOther p c e f (c.conn + countOffset) (slot c i) 0 (countLoc c) loc countOther).trans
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
      (off = 64 ∧ slotIndex = 1) ∨ (off = 94 ∧ slotIndex = 0))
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
  · change some (relativeAddress c.base 94, some (frameBase c, 8), none) =
      some (relativeAddress c.base 94, some (frameBase c + 0#64, 8), none)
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


private theorem timerLocation (c : Call) (off : Word)
    (h : off ∈ [closeOffset, lossOffset, pingOffset]) : c.conn + off ∈ writeLocations c := by
  unfold writeLocations
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨off, h, rfl⟩))

private theorem connectionBaseAt (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (i : Nat) (which : i = 66 ∨ i = 76 ∨ i = 84)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) (addr : s.regs.get? .x11 = some c.conn) :
    Fetched c.base s [plain c i] (stepReg c s i 4 .x31 (c.conn + 2047)) := by
  let st := stage c s i 4
  have a : st.regs.get? .x11 = some c.conn := (read_put_other _ _ _ _ (by decide)).trans addr
  have source : (rX_bits (r 11)).run st = .ok c.conn st := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read st .x11 _ a
  have site : StaticSite i 4 (.ITYPE (2047, r 11, r 31, .ADDI)) := by
    rcases which with rfl | rfl | rfl
    · exact site66
    · exact site76
    · exact site84
  have ev := plainAt c.base s i pc (by rcases which with rfl | rfl | rfl <;> decide)
    (by rcases which with rfl | rfl | rfl <;> decide)
  exact retireRegAt e frame pc site ev .x31 (c.conn + 2047) (by decide)
    (add_immediate 2047 (r 11) (r 31) c.conn source rfl)

private theorem timerStoreAt (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (i : Nat) (offset : Nat)
    (which : (i = 70 ∧ offset = 2336) ∨ (i = 80 ∧ offset = 2304) ∨ (i = 88 ∧ offset = 2344))
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (adr : s.regs.get? .x31 = some (c.conn + 2047))
    (value : Word) (stored : s.regs.get? .x5 = some value) :
    Fetched c.base s [(relativeAddress c.base i, none, some (c.conn + BitVec.ofNat 64 offset, 8))]
      (stepStore p c s i 4 (c.conn + BitVec.ofNat 64 offset) value) := by
  let st := stage c s i 4
  let offsetFromBase := BitVec.ofNat 12 (offset - 2047)
  let a := c.conn + BitVec.ofNat 64 offset
  have baseReg : st.regs.get? .x31 = some (c.conn + 2047) :=
    (read_put_other _ _ _ _ (by decide)).trans adr
  have dataReg : st.regs.get? .x5 = some value :=
    (read_put_other _ _ _ _ (by decide)).trans stored
  have baseValue : (rX_bits (r 31)).run st = .ok (c.conn + 2047) st := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read st .x31 _ baseReg
  have dataValue : (rX_bits (r 5)).run st = .ok value st := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read st .x5 _ dataReg
  have addr : c.conn + 2047#64 + sign_extend (m := 64) offsetFromBase = a := by
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [BitVec.add_assoc] <;> rfl
  have loc : a ∈ writeLocations c := by
    apply timerLocation
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have align : a.toNat % 8 = 0 := connAlign p c e offset (by omega)
  have site : StaticSite i 4 (.STORE (offsetFromBase, r 5, r 31, 8)) := by
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact site70
    · exact site80
    · exact site88
  have evt : observe c.base s = some (relativeAddress c.base i, none, some (a, 8)) := by
    unfold observe
    rw [pc]
    have bound : i < 2^64 := by omega
    simp only [bind, Option.bind_some, delta c.base i bound]
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [adr] <;>
      change some (_, none, some (c.conn + 2047#64 + _, 8)) = _ <;> rw [BitVec.add_assoc] <;> rfl
  have ram := e.platform.store st (frameReg frame .nextPC _ (by simp [maintained])) a loc
  exact retireStoreAt e frame pc site evt a value
    (run_store_word (r 5) offsetFromBase ram align (r 31) baseValue addr dataValue)

private theorem closeStore (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 64))
    (sp : s.regs.get? .x2 = some (frameBase c)) (mem : s.mem = (throughCallMemory p c).mem)
    (date : Word) (dateReg : s.regs.get? .x5 = some date) :
    ∃ out, Fetched c.base s ((finishTrace c).take 3) out ∧ Frame p c out ∧
      out.regs.get? .PC = some (relativeAddress c.base 74) ∧ out.regs.get? .x2 = some (frameBase c) ∧
      out.regs.get? .x11 = some c.conn ∧
      out.mem = (patchWord (throughCallMemory p c) (p.physical (c.conn + closeOffset)) date).mem := by
  let a := stepReg c s 64 2 .x11 c.conn
  let b := stepReg c a 66 4 .x31 (c.conn + 2047)
  let out := stepStore p c b 70 4 (c.conn + closeOffset) date
  have pin := (mappedMemEq p s (throughCallMemory p c) (slot c 1) mem).trans (resumedSlot p c e 1 (by decide))
  have first : Fetched c.base s [(relativeAddress c.base 64, some (slot c 1, 8), none)] a :=
    loadRegAt e frame pc site64 (spillReadObs c s 64 1 (by decide) pc sp)
      (r 2) (r 11) 8 .x11 c.conn (by decide) (frameBase c) (readStackPointer c s 64 2 sp) rfl
      (List.mem_append_left _ (stackLoc c 1 (by decide))) (slotAlign p c e 1) c.conn pin rfl rfl
  have aFrame : Frame p c a := stepRegFrame frame (by simp [maintained])
  have aPC : a.regs.get? .PC = some (relativeAddress c.base 66) := read_put _ _ _
  have aConn : a.regs.get? .x11 = some c.conn := stepRegValue _ _ _ _ _ _ (by decide)
  have second : Fetched c.base a [plain c 66] b := connectionBaseAt p c a e aFrame 66 (by simp) aPC aConn
  have bFrame : Frame p c b := stepRegFrame aFrame (by simp [maintained])
  have bPC : b.regs.get? .PC = some (relativeAddress c.base 70) := read_put _ _ _
  have bPtr : b.regs.get? .x31 = some (c.conn + 2047) := stepRegValue _ _ _ _ _ _ (by decide)
  have bDate : b.regs.get? .x5 = some date :=
    (stepRegOther c a 66 4 .x31 .x5 (c.conn + 2047) (by decide) (by decide) (by decide)).trans
      ((stepRegOther c s 64 2 .x11 .x5 c.conn (by decide) (by decide) (by decide)).trans dateReg)
  have third : Fetched c.base b [(relativeAddress c.base 70, none, some (c.conn + closeOffset, 8))] out :=
    timerStoreAt p c b e bFrame 70 2336 (by simp) bPC bPtr date bDate
  have aSP : a.regs.get? .x2 = some (frameBase c) :=
    (stepRegOther c s 64 2 .x11 .x2 c.conn (by decide) (by decide) (by decide)).trans sp
  have bSP : b.regs.get? .x2 = some (frameBase c) :=
    (stepRegOther c a 66 4 .x31 .x2 (c.conn + 2047) (by decide) (by decide) (by decide)).trans aSP
  have outSP : out.regs.get? .x2 = some (frameBase c) :=
    (stepStoreOther p c b 70 4 (c.conn + closeOffset) date .x2 (by decide) (by decide)).trans bSP
  have outConn : out.regs.get? .x11 = some c.conn :=
    (stepStoreOther p c b 70 4 (c.conn + closeOffset) date .x11 (by decide) (by decide)).trans
      ((stepRegOther c a 66 4 .x31 .x11 (c.conn + 2047) (by decide) (by decide) (by decide)).trans aConn)
  exact ⟨out, join first (join second third), stepStoreFrame e bFrame (timerLocation c _ (by simp)),
    read_put _ _ _, outSP, outConn, wordMem b (throughCallMemory p c) (p.physical (c.conn + closeOffset)) date mem⟩

private theorem cancelTimers (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 74))
    (sp : s.regs.get? .x2 = some (frameBase c)) (conn : s.regs.get? .x11 = some c.conn)
    (date : Word)
    (mem : s.mem = (patchWord (throughCallMemory p c) (p.physical (c.conn + closeOffset)) date).mem) :
    ∃ t, Fetched c.base s (((finishTrace c).drop 3).take 5) t ∧ Frame p c t ∧
      t.regs.get? .PC = some (relativeAddress c.base 92) ∧ t.regs.get? .x2 = some (frameBase c) ∧
      t.mem = (finishMemory p c (throughCallMemory p c) date).mem := by
  let a := stepReg c s 74 2 .x5 (-1)
  let b := stepReg c a 76 4 .x31 (c.conn + 2047)
  let d := stepStore p c b 80 4 (c.conn + lossOffset) (-1)
  let g := stepReg c d 84 4 .x31 (c.conn + 2047)
  let t := stepStore p c g 88 4 (c.conn + pingOffset) (-1)
  have first : Fetched c.base s [plain c 74] a :=
    retireRegAt e frame pc site74 (plainAt c.base s 74 pc (by decide) (by decide)) .x5 (-1)
      (by decide) (add_immediate (-1) (r 0) (r 5) 0 rfl rfl)
  have fa : Frame p c a := stepRegFrame frame (by simp [maintained])
  have ac := (stepRegOther c s 74 2 .x5 .x11 (-1) (by decide) (by decide) (by decide)).trans conn
  have second : Fetched c.base a [plain c 76] b :=
    connectionBaseAt p c a e fa 76 (by simp) (read_put _ _ _) ac
  have fb : Frame p c b := stepRegFrame fa (by simp [maintained])
  have bv : b.regs.get? .x5 = some (-1 : Word) :=
    (stepRegOther c a 76 4 .x31 .x5 (c.conn + 2047) (by decide) (by decide) (by decide)).trans
      (stepRegValue c s 74 2 .x5 (-1) (by decide))
  have third : Fetched c.base b [(relativeAddress c.base 80, none, some (c.conn + lossOffset, 8))] d :=
    timerStoreAt p c b e fb 80 2304 (by simp) (read_put _ _ _)
      (stepRegValue c a 76 4 .x31 _ (by decide)) (-1) bv
  have fd : Frame p c d := stepStoreFrame e fb (timerLocation c _ (by simp))
  have dc := (stepStoreOther p c b 80 4 (c.conn + lossOffset) (-1) .x11 (by decide) (by decide)).trans
    ((stepRegOther c a 76 4 .x31 .x11 (c.conn + 2047) (by decide) (by decide) (by decide)).trans ac)
  have fourth : Fetched c.base d [plain c 84] g :=
    connectionBaseAt p c d e fd 84 (by simp) (read_put _ _ _) dc
  have fg : Frame p c g := stepRegFrame fd (by simp [maintained])
  have gv : g.regs.get? .x5 = some (-1 : Word) :=
    (stepRegOther c d 84 4 .x31 .x5 (c.conn + 2047) (by decide) (by decide) (by decide)).trans
      ((stepStoreOther p c b 80 4 (c.conn + lossOffset) (-1) .x5 (by decide) (by decide)).trans bv)
  have fifth : Fetched c.base g [(relativeAddress c.base 88, none, some (c.conn + pingOffset, 8))] t :=
    timerStoreAt p c g e fg 88 2344 (by simp) (read_put _ _ _)
      (stepRegValue c d 84 4 .x31 _ (by decide)) (-1) gv
  have asp := (stepRegOther c s 74 2 .x5 .x2 (-1) (by decide) (by decide) (by decide)).trans sp
  have bsp := (stepRegOther c a 76 4 .x31 .x2 (c.conn + 2047) (by decide) (by decide) (by decide)).trans asp
  have dsp := (stepStoreOther p c b 80 4 (c.conn + lossOffset) (-1) .x2 (by decide) (by decide)).trans bsp
  have gsp := (stepRegOther c d 84 4 .x31 .x2 (c.conn + 2047) (by decide) (by decide) (by decide)).trans dsp
  have dm : d.mem = (patchWord (patchWord (throughCallMemory p c)
      (p.physical (c.conn + closeOffset)) date) (p.physical (c.conn + lossOffset)) (-1)).mem :=
    wordMem b _ _ _ mem
  exact ⟨t, join first (join second (join third (join fourth fifth))),
    stepStoreFrame e fg (timerLocation c _ (by simp)), read_put _ _ _,
    (stepStoreOther p c g 88 4 (c.conn + pingOffset) (-1) .x2 (by decide) (by decide)).trans gsp,
    wordMem g _ _ _ dm⟩

private theorem returnSlot (p : Placement) (c : Call) (e : Entry p c) :
    mappedBytes (view p (finalMemory p c)) (slot c 0) 8 = c.returnPC := by
  let date := checkedDeadline (snapshot p c) (postPeriod p c)
  let m := throughCallMemory p c
  let a := patchWord m (p.physical (c.conn + closeOffset)) date
  let b := patchWord a (p.physical (c.conn + lossOffset)) (-1)
  let q := patchWord b (p.physical (c.conn + pingOffset)) (-1)
  have loc : slot c 0 ∈ writeLocations c := stackLoc c 0 (by decide)
  have cp : c.conn + closeOffset ≠ slot c 0 := connStackDiff p c e 2336 0 (by decide) (by decide)
  have lp : c.conn + lossOffset ≠ slot c 0 := connStackDiff p c e 2304 0 (by decide) (by decide)
  have pp : c.conn + pingOffset ≠ slot c 0 := connStackDiff p c e 2344 0 (by decide) (by decide)
  change mappedBytes (view p q) (slot c 0) 8 = _
  calc
    _ = mappedBytes (view p b) (slot c 0) 8 :=
      mappedWriteOther p c e b (c.conn + pingOffset) (slot c 0) (-1) (timerLocation c _ (by simp)) loc pp
    _ = mappedBytes (view p a) (slot c 0) 8 :=
      mappedWriteOther p c e a (c.conn + lossOffset) (slot c 0) (-1) (timerLocation c _ (by simp)) loc lp
    _ = mappedBytes (view p m) (slot c 0) 8 :=
      mappedWriteOther p c e m (c.conn + closeOffset) (slot c 0) date (timerLocation c _ (by simp)) loc cp
    _ = c.returnPC := resumedSlot p c e 0 (by decide)

set_option maxHeartbeats 1000000 in

private theorem returnFromTimer (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 92))
    (sp : s.regs.get? .x2 = some (frameBase c)) (mem : s.mem = (finalMemory p c).mem) :
    ∃ t, Fetched c.base s ((finishTrace c).drop 8) t ∧ Frame p c t ∧
      t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x10 = some 0 ∧ t.mem = (finalMemory p c).mem := by
  let a := stepReg c s 92 2 .x10 0
  let b := stepReg c a 94 2 .x1 c.returnPC
  let d := stepReg c b 96 2 .x2 c.stack
  let z := stage c d 98 2
  let j := put z .nextPC c.returnPC
  let t := put j .PC c.returnPC
  have first : Fetched c.base s [plain c 92] a :=
    retireRegAt e frame pc site92 (plainAt c.base s 92 pc (by decide) (by decide)) .x10 0
      (by decide) (add_immediate 0 (r 0) (r 10) 0 rfl rfl)
  have fa : Frame p c a := stepRegFrame frame (by simp [maintained])
  have pa : a.regs.get? .PC = some (relativeAddress c.base 94) := read_put _ _ _
  have sa := (stepRegOther c s 92 2 .x10 .x2 0 (by decide) (by decide) (by decide)).trans sp
  have pin := (mappedMemEq p a (finalMemory p c) (slot c 0) mem).trans (returnSlot p c e)
  have second : Fetched c.base a [(relativeAddress c.base 94, some (slot c 0, 8), none)] b :=
    loadRegAt e fa pa site94 (spillReadObs c a 94 0 (by decide) pa sa)
      (r 2) (r 1) 0 .x1 c.returnPC (by decide) (frameBase c) (readStackPointer c a 94 2 sa) rfl
      (List.mem_append_left _ (stackLoc c 0 (by decide))) (slotAlign p c e 0) c.returnPC pin rfl rfl
  have fb : Frame p c b := stepRegFrame fa (by simp [maintained])
  have pb : b.regs.get? .PC = some (relativeAddress c.base 96) := read_put _ _ _
  have sb := (stepRegOther c a 94 2 .x1 .x2 c.returnPC (by decide) (by decide) (by decide)).trans sa
  have restored : frameBase c + 48#64 = c.stack := by unfold frameBase; bv_omega
  have adjust : (execute (.C_ADDI16SP 3)).run (stage c b 96 2) =
      .ok (.Retire_Success ()) (put (stage c b 96 2) .x2 c.stack) := by
    change (execute_ITYPE 48 (r 2) (r 2) .ADDI).run (stage c b 96 2) = _
    apply add_immediate 48 (r 2) (r 2) (frameBase c) (readStackPointer c b 96 2 sb)
    change EStateM.Result.ok () (put (stage c b 96 2) .x2 (frameBase c + 48#64)) = _
    rw [restored]
  have third : Fetched c.base b [plain c 96] d :=
    retireRegAt e fb pb site96 (plainAt c.base b 96 pb (by decide) (by decide)) .x2 c.stack
      (by decide) adjust
  have fd : Frame p c d := stepRegFrame fb (by simp [maintained])
  have pd : d.regs.get? .PC = some (relativeAddress c.base 98) := read_put _ _ _
  have rd : d.regs.get? .x1 = some c.returnPC :=
    (stepRegOther c b 96 2 .x2 .x1 c.stack (by decide) (by decide) (by decide)).trans
      (stepRegValue c a 94 2 .x1 c.returnPC (by decide))
  have fz : Frame p c z := frameReg fd .nextPC _ (by simp [maintained])
  have rz : z.regs.get? .x1 = some c.returnPC := (read_put_other _ _ _ _ (by decide)).trans rd
  have fetched := fetchAt p c d e fd 98 (by decide) pd
  simp only [show isRVC (halfword 98) = true from by decide, if_true] at fetched
  have semantics := retire_compressed (after := j) execute (halfword 98) (.C_JR (r 1)) _
    c.returnPC pd fetched (decode98 d (e.platform.cpu d fd).1)
  rw [advance c.base 98 2] at semantics
  have fourth : Fetched c.base d [plain c 98] t := by
    refine .next (plainAt c.base d 98 pd (by decide) (by decide)) (semantics ?_ (read_put _ _ _)) (.done _)
    exact run_link_return z c.returnPC (relativeAddress c.base 100) rz (nextAlong c d 98 2)
      e.returnAlign (e.platform.cpu z fz).1 (e.platform.cpu z fz).2
  have tf : Frame p c t :=
    frameReg (frameReg fz .nextPC _ (by simp [maintained])) .PC _ (by simp [maintained])
  have preserved (reg : Register) (a : reg ≠ .PC) (b : reg ≠ .nextPC) :
      t.regs.get? reg = d.regs.get? reg :=
    (read_put_other _ _ _ _ a).trans ((read_put_other _ _ _ _ b).trans (read_put_other _ _ _ _ b))
  have av := stepRegValue c s 92 2 .x10 0 (by decide)
  have bv := (stepRegOther c a 94 2 .x1 .x10 c.returnPC (by decide) (by decide) (by decide)).trans av
  have dv := (stepRegOther c b 96 2 .x2 .x10 c.stack (by decide) (by decide) (by decide)).trans bv
  exact ⟨t, join first (join second (join third fourth)), tf, read_put _ _ _,
    (preserved .x1 (by decide) (by decide)).trans rd,
    (preserved .x2 (by decide) (by decide)).trans (stepRegValue c b 96 2 .x2 _ (by decide)),
    (preserved .x10 (by decide) (by decide)).trans dv, mem⟩

private theorem suffixLength (p : Placement) (c : Call) : (suffixTrace p c).length ≤ 25 := by
  unfold suffixTrace deadlineTrace
  cases postPeriod p c with
  | none => exact (by decide : 14 ≤ 25)
  | some v =>
    cases one : checkedAdd (snapshot p c) v with
    | none => simp only [one]; exact (by decide : 19 ≤ 25)
    | some a =>
      cases two : checkedAdd a v with
      | none => simp only [one, two]; exact (by decide : 21 ≤ 25)
      | some b =>
        cases three : checkedAdd b v with
        | none => simp only [one, two, three]; exact (by decide : 23 ≤ 25)
        | some d =>
          by_cases hd : d = -1
          · simp only [one, two, three, if_pos hd]; exact (by decide : 25 ≤ 25)
          · simp only [one, two, three, if_neg hd]; exact (by decide : 24 ≤ 25)

theorem suffix_equal : SuffixExpected := by
  intro p c s e frame pc sp status mem
  obtain ⟨a, start, af, ap, date, am, asp⟩ := runDeadline p c s e frame pc sp mem status
  let deadline := checkedDeadline (snapshot p c) (postPeriod p c)
  obtain ⟨b, close, bf, bp, bsp, bc, bm⟩ := closeStore p c a e af ap asp am deadline date
  obtain ⟨d, cancel, df, dp, dsp, dm⟩ := cancelTimers p c b e bf bp bsp bc deadline bm
  obtain ⟨t, ret, tf, tp, ra, stack, ok, tm⟩ := returnFromTimer p c d e df dp dsp dm
  have trace : (finishTrace c).take 3 ++ (((finishTrace c).drop 3).take 5 ++ (finishTrace c).drop 8)
      = finishTrace c := rfl
  refine ⟨t, ?_, tf, tp, ra, stack, ok, tm, suffixLength p c⟩
  have run := join start (join close (join cancel ret))
  simpa only [trace, List.append_assoc, suffixTrace] using run

end Quic.CloseTimer.RISCV64
