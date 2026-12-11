import Expected.QuicOnAckARM64Provenance
import Proofs.QuicOnAckARM64Search

namespace Quic.OnAck.ARM64.Provenance

open Arm64

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem one {base : Word} {s t : Arm64.State} {site : Nat} {i : Instr}
    (ready : s.status = .Running) (pc : s.pc = addr base site)
    (image : code base s.mem site) (decoded : decode (word site) = some i)
    (effect : (program base).evalInst i s = t) :
    Fetched (program base) s [observe s i] t := by
  obtain ⟨aligned, enabled, word⟩ := image
  refine .next ready ?_ effect (.done _)
  rw [pc]
  simp only [Program.fetchMem, aligned, enabled, word, decoded, Bool.not_true]
  rfl

private theorem appendFetched {p : Program} {s t u : Arm64.State}
    {left right : List Event} (l : Fetched p s left t) (r : Fetched p t right u) :
    Fetched p s (left ++ right) u := by
  induction l with
  | done => exact r
  | next ready fetch step _ ih => exact .next ready fetch step (ih r)

private theorem nextPC {base : Word} {s : Arm64.State} {site : Nat}
    (pc : s.pc = addr base site) :
    s.advancePC = s.setPC (addr base (site + 4)) := by
  simp [State.advancePC, State.setPC, addr, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem eqFlag (a b : Word) : (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    bv_omega
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

private theorem getPC (s : State) (pc : Word) (r : BitVec 5) :
    reg (s.setPC pc) r = reg s r := rfl

private theorem getMem (s : State) (m : Memory) (r : BitVec 5) :
    reg (s.setMem m) r = reg s r := rfl

private theorem getFlags (s : State) (flags : PState) (r : BitVec 5) :
    reg (s.setPState flags) r = reg s r := rfl

private theorem getWrite (s : State) (d r : BitVec 5) (x : Word) (nonzero : d ≠ 31#5) :
    reg (s.writeReg64 (.gpr d) x) r = if r = d then x else reg s r := by
  unfold reg State.readReg64 State.writeReg64
  by_cases zero : r = 31#5
  · simp [RegFile.read, RegFile.write, zero, nonzero, Ne.symm nonzero]
  · simp [RegFile.read, RegFile.write, zero, nonzero]

private theorem notEqualEdge (base : Word) (s : State) (site dest : Nat) (displacement : Word)
    (pc : s.pc = addr base site) (landing : addr base site + displacement = addr base dest)
    (x y : Word) (z : s.pstate.z = (x == y)) :
    (program base).evalInst (.bCond .NE displacement) s =
      s.setPC (addr base (if x = y then site + 4 else dest)) := by
  change (if !s.pstate.z then s.setPC (s.pc + displacement) else s.advancePC) = _
  simp only [z, Bool.not_eq_true', beq_eq_false_iff_ne, pc, landing, nextPC pc]
  split <;> simp_all

theorem fetched_provenance_gate : ProvenanceGateExpected := by
  intro base s ready pc image
  let masked := reg s 11#5 &&& 12#64
  let a := (s.writeReg64 (.gpr 13#5) masked).setPC (addr base 0x108)
  let b := (a.setPState (AddWithCarry64 masked (~~~8#64) true).2).setPC (addr base 0x10c)
  let t := b.setPC (addr base (if eligibleInfo s then 0x110 else 0x12c))
  have aa := one (site := 0x104) ready pc (image ⟨0, by decide⟩)
    (i := .logicalImm .W64 .AND (.gpr 13#5) (.gpr 11#5) 12#64)
    (by decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 13#5) masked).advancePC = _
      exact nextPC (site := 0x104) (pc := show (s.writeReg64 (.gpr 13#5) masked).pc = _ from pc))
  have ab := one (site := 0x108) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .addSubImm .W64 .SUBS .xzr (.gpr 13#5) 8 false)
    (by decide +kernel) (t := b) (by
      change (a.setPState (AddWithCarry64 masked (~~~8#64) true).2).advancePC = _
      exact nextPC (site := 0x108) rfl)
  have leave := one (site := 0x10c) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .bCond .NE 32#64) (by decide +kernel) (t := t) (by
      exact notEqualEdge base b 0x10c 0x12c 32#64 rfl (by simp [addr, BitVec.add_assoc])
        masked 8#64 (eqFlag masked 8#64))
  refine ⟨t, _, appendFetched aa (appendFetched ab leave), ready, rfl, rfl, rfl, rfl, ?_⟩
  intro r other
  simp [t, b, a, getPC, getFlags, getWrite, other]

private theorem wordLoad (base : Word) (s : State) (site : Nat) (r : BitVec 5)
    (pc : s.pc = addr base site) (readable : s.mem.canRead (reg s r + 8#64) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr 13#5) (.Offset (.gpr r) 8#64)) s =
      (s.writeReg64 (.gpr 13#5) (s.mem.read64 (reg s r + 8#64))).setPC (addr base (site + 4)) := by
  have loaded : (program base).evalInst
      (.ldr .W64 .X64 false (.gpr 13#5) (.Offset (.gpr r) 8#64)) s =
      (s.writeReg64 (.gpr 13#5) (s.mem.read64 (reg s r + 8#64))).advancePC := by
    unfold reg at readable
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readable, State.writeReg, reg]
  rw [loaded]
  exact nextPC (site := site) (pc := show (s.writeReg64 (.gpr 13#5) _).pc = _ from pc)

theorem fetched_capture : CaptureExpected := by
  intro base s ready pc image largestRead captureGrants
  let flags := reg s 25#5
  let largest := s.mem.read64 (reg s 21#5 + 8#64)
  let pn := reg s 12#5
  let a := (s.writeReg64 (.gpr 25#5) (flags ||| 1#64)).setPC (addr base 0x114)
  let b := (a.writeReg64 (.gpr 13#5) largest).setPC (addr base 0x118)
  let c := (b.setPState (AddWithCarry64 pn (~~~largest) true).2).setPC (addr base 0x11c)
  let d := c.setPC (addr base (if coveredLargest s then 0x120 else 0x12c))
  have aa := one (site := 0x110) ready pc (image ⟨0, by decide⟩)
    (i := .logicalImm .W64 .ORR (.gpr 25#5) (.gpr 25#5) 1#64)
    (by decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 25#5) (flags ||| 1#64)).advancePC = _
      exact nextPC (site := 0x110) (pc := show (s.writeReg64 (.gpr 25#5) _).pc = _ from pc))
  have ab := one (site := 0x114) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .ldr .W64 .X64 false (.gpr 13#5) (.Offset (.gpr 21#5) 8#64))
    (by decide +kernel) (t := b) (wordLoad base a 0x114 21#5 rfl largestRead)
  have ac := one (site := 0x118) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .addSubShift .W64 .SUBS .xzr (.gpr 12#5) (.gpr 13#5) .LSL 0)
    (by decide +kernel) (t := c) (by
      have evaluated : (program base).evalInst
          (.addSubShift .W64 .SUBS .xzr (.gpr 12#5) (.gpr 13#5) .LSL 0) b =
          (b.setPState (AddWithCarry64 pn (~~~largest) true).2).advancePC := by
        simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
          State.readReg, State.writeReg, State.writeReg64, State.setPState, reg]
        rfl
      rw [evaluated]
      exact nextPC (site := 0x118) rfl)
  have ad := one (site := 0x11c) (show c.status = .Running from ready) rfl (image ⟨3, by decide⟩)
    (i := .bCond .NE 16#64) (by decide +kernel) (t := d)
    (notEqualEdge base c 0x11c 0x12c 16#64 rfl (by simp [addr, BitVec.add_assoc])
      pn largest (eqFlag pn largest))
  have pre := appendFetched aa (appendFetched ab (appendFetched ac ad))
  have unchanged (r : BitVec 5) (n13 : r ≠ 13#5) (n25 : r ≠ 25#5) :
      reg d r = reg s r := by
    simp [d, c, b, a, getPC, getFlags, getWrite, n13, n25]
  by_cases same : coveredLargest s
  · obtain ⟨timeRead, aligned, writable⟩ := captureGrants same
    have dp : d.pc = addr base 0x120 := by
      change addr base (if coveredLargest s then _ else _) = _
      rw [if_pos same]
    let e := (d.writeReg64 (.gpr 25#5) (flags ||| 1#64 ||| 4#64)).setPC (addr base 0x124)
    let time := s.mem.read64 (reg s 9#5 + 8#64)
    let f := (e.writeReg64 (.gpr 13#5) time).setPC (addr base 0x128)
    let t := (f.setMem (sampleMemory s)).setPC (addr base 0x12c)
    have de := one (site := 0x120) (show d.status = .Running from ready) dp (image ⟨4, by decide⟩)
      (i := .logicalImm .W64 .ORR (.gpr 25#5) (.gpr 25#5) 4#64)
      (by decide +kernel) (t := e) (by
        change (d.writeReg64 (.gpr 25#5) (flags ||| 1#64 ||| 4#64)).advancePC = _
        exact nextPC (site := 0x120) (pc := show (d.writeReg64 (.gpr 25#5) _).pc = _ from dp))
    have ef := one (site := 0x124) (show e.status = .Running from ready) rfl (image ⟨5, by decide⟩)
      (i := .ldr .W64 .X64 false (.gpr 13#5) (.Offset (.gpr 9#5) 8#64))
      (by decide +kernel) (t := f) (wordLoad base e 0x124 9#5 rfl timeRead)
    have ft := one (site := 0x128) (show f.status = .Running from ready) rfl (image ⟨6, by decide⟩)
      (i := .str .X64 (.gpr 13#5) (.Offset .sp 0#64)) (by decide +kernel) (t := t) (by
        have stored : (program base).evalInst (.str .X64 (.gpr 13#5) (.Offset .sp 0#64)) f =
            (f.setMem (sampleMemory s)).advancePC := by
          change (if !f.spAligned then _ else _) = _
          rw [show f.spAligned = true from aligned]
          have write : f.mem.canWrite (f.sp + 0#64) 8 = true :=
            by simpa only [BitVec.add_zero] using writable
          change (if !f.mem.canWrite (f.sp + 0#64) 8 then _ else _) = _
          rw [write]
          change (f.setMem (f.mem.write64 (f.sp + 0#64) time)).advancePC = _
          rw [BitVec.add_zero]
          rfl
        rw [stored]
        exact nextPC (site := 0x128) rfl)
    refine ⟨t, _, appendFetched pre (appendFetched de (appendFetched ef ft)),
      ready, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [if_pos same]; rfl
    · rw [if_pos same]
      change flags ||| 1#64 ||| 4#64 = flags ||| 5#64
      rw [BitVec.or_assoc]
      rfl
    · rw [if_pos same]; rfl
    · intro r n13 n25
      simpa [t, f, e, getPC, getMem, getWrite, n13, n25] using unchanged r n13 n25
  · refine ⟨d, _, pre, ready, ?_, rfl, ?_, ?_, ?_, unchanged⟩
    · change addr base (if coveredLargest s then _ else _) = _
      rw [if_neg same]
    · rw [if_neg same]; rfl
    · rw [if_neg same]; rfl
    · rw [if_neg same]; rfl

theorem fetched_mark : MarkExpected := by
  intro base s ready pc image writable
  let marked := reg s 11#5 ||| 4#64
  let a := (s.writeReg64 (.gpr 11#5) marked).setPC (addr base 0x130)
  let t := (a.setMem (markedMemory s)).setPC (addr base 0x134)
  have aa := one (site := 0x12c) ready pc (image ⟨0, by decide⟩)
    (i := .logicalImm .W64 .ORR (.gpr 11#5) (.gpr 11#5) 4#64)
    (by decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 11#5) marked).advancePC = _
      exact nextPC (site := 0x12c) (pc := show (s.writeReg64 (.gpr 11#5) marked).pc = _ from pc))
  have atFinal := one (site := 0x130) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .str .X64 (.gpr 11#5) (.Offset (.gpr 9#5) 16#64))
    (by decide +kernel) (t := t) (by
      have stored : (program base).evalInst (.str .X64 (.gpr 11#5) (.Offset (.gpr 9#5) 16#64)) a =
          (a.setMem (markedMemory s)).advancePC := by
        have yes : a.mem.canWrite (a.readReg64 (.gpr 9#5) + 16#64) 8 = true := writable
        simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
          AddrMode.baseReg, Memory.writeSized, yes]
        rfl
      rw [stored]
      exact nextPC (site := 0x130) rfl)
  refine ⟨t, _, appendFetched aa atFinal, ready, rfl, rfl, rfl, rfl, ?_⟩
  intro r neq
  simp [t, a, getPC, getMem, getWrite, neq]

private theorem beforeMark (base : Word) (s : State) (ready : s.status = .Running)
    (pc : s.pc = addr base 0x104)
    (image : ∀ i : Fin 10, code base s.mem (0x104 + 4 * i.val))
    (largest : eligibleInfo s → s.mem.canRead (reg s 21#5 + 8#64) 8 = true)
    (grants : eligibleInfo s ∧ coveredLargest s →
      s.mem.canRead (reg s 9#5 + 8#64) 8 = true ∧ s.spAligned = true ∧ s.mem.canWrite s.sp 8 = true) :
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x12c ∧ t.sp = s.sp ∧ t.mem = memoryBeforeMark s ∧
      reg t 25#5 = flagsAfterCapture s ∧ (∀ r, r ≠ 13#5 → r ≠ 25#5 → reg t r = reg s r) := by
  obtain ⟨a, preEvents, ran, aReady, aPC, aSP, aMem, _, aKeep⟩ :=
    fetched_provenance_gate base s ready pc (fun i => image ⟨i.val, by omega⟩)
  by_cases eligible : eligibleInfo s
  · have matchSame : coveredLargest a = coveredLargest s := by
      unfold coveredLargest
      rw [aKeep 12#5 (by decide), aKeep 21#5 (by decide), aMem]
    obtain ⟨t, suffix, capture, alive, exit, stack, mem, flag, _, rest⟩ :=
      fetched_capture base a aReady (by rwa [if_pos eligible] at aPC)
        (fun i => by
          rw [aMem]
          have site : 0x104 + 4 * (i.val + 3) = 0x110 + 4 * i.val := by omega
          simpa only [site] using image ⟨i.val + 3, by omega⟩)
        (by rw [aMem, aKeep 21#5 (by decide)]; exact largest eligible)
        (fun same => by
          rw [matchSame] at same
          rw [aMem, aKeep 9#5 (by decide), aSP]
          have equal : a.spAligned = s.spAligned := by rw [State.spAligned, State.spAligned, aSP]
          rw [equal]
          exact grants ⟨eligible, same⟩)
    refine ⟨t, preEvents ++ suffix, appendFetched ran capture, alive, exit, stack.trans aSP, ?_, ?_, ?_⟩
    · have grantMem : sampleMemory a = sampleMemory s := by
        unfold sampleMemory
        rw [aMem, aSP, aKeep 9#5 (by decide)]
      rw [mem, memoryBeforeMark]
      by_cases same : coveredLargest s
      · have sameA : coveredLargest a := matchSame.mpr same
        rw [if_pos sameA, if_pos ⟨eligible, same⟩, grantMem]
      · have notA : ¬coveredLargest a := fun yes => same (matchSame.mp yes)
        rw [if_neg notA, if_neg (fun yes => same yes.2), aMem]
    · rw [flag, aKeep 25#5 (by decide), flagsAfterCapture, if_pos eligible]
      by_cases same : coveredLargest s
      · rw [if_pos (matchSame.mpr same), if_pos same]
      · rw [if_neg (fun yes => same (matchSame.mp yes)), if_neg same]
    · intro r n13 n25
      exact (rest r n13 n25).trans (aKeep r n13)
  · refine ⟨a, preEvents, ran, aReady, ?_, aSP, ?_, ?_, fun r n13 _ => aKeep r n13⟩
    · rwa [if_neg eligible] at aPC
    · rw [memoryBeforeMark, if_neg (fun yes => eligible yes.1)]
      exact aMem
    · rw [flagsAfterCapture, if_neg eligible]
      exact aKeep 25#5 (by decide)

theorem fetched_covered_row : CoveredRowExpected := by
  intro base s ready pc image ackImage largest grants writable
  obtain ⟨a, preEvents, ran, alive, atMark, aSP, aMem, aFlag, keep⟩ :=
    beforeMark base s ready pc image largest grants
  obtain ⟨t, suffix, mark, tReady, exit, stack, mem, _, rest⟩ :=
    fetched_mark base a alive atMark (by rwa [aMem])
      (by rwa [aMem, keep 9#5 (by decide) (by decide)])
  refine ⟨t, preEvents ++ suffix, appendFetched ran mark, tReady, exit, stack.trans aSP,
    ?_, (rest 25#5 (by decide)).trans aFlag, ?_⟩
  · rw [mem, markedMemory, aMem, keep 9#5 (by decide) (by decide),
      keep 11#5 (by decide) (by decide)]
  · intro r n11 n13 n25
    exact (rest r n11).trans (keep r n13 n25)

theorem info_mask_provenance (info : Word) :
    info &&& 12#64 = 8#64 ↔ info.getLsbD 2 = false ∧ info.getLsbD 3 = true := by
  constructor
  · intro equal
    constructor
    · have bit := congrArg (fun x : Word => x.getLsbD 2) equal
      simpa only [BitVec.getLsbD_and, show (12#64).getLsbD 2 = true from rfl,
        show (8#64).getLsbD 2 = false from rfl, Bool.and_true] using bit
    · have bit := congrArg (fun x : Word => x.getLsbD 3) equal
      simpa only [BitVec.getLsbD_and, show (12#64).getLsbD 3 = true from rfl,
        show (8#64).getLsbD 3 = true from rfl, Bool.and_true] using bit
  · rintro ⟨fresh, known⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have mask : 12 = ((2^2 : Nat) ||| 2^3) := rfl
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow,
      show Nat.testBit 8 i = decide (3 = i) from @Nat.testBit_two_pow 3 i,
      decide_eq_true inside, Bool.true_and]
    by_cases i2 : 2 = i
    · subst i
      simpa using fresh
    · by_cases i3 : 3 = i
      · subst i
        simpa using known
      · simp [i2, i3]

theorem history_preserves_eliciting_evidence (s : State) :
    (flagsAfterCapture s).getLsbD 1 = (reg s 25#5).getLsbD 1 := by
  have oneBit (x : Word) : (x ||| 1#64).getLsbD 1 = x.getLsbD 1 := by
    simp only [BitVec.getLsbD_or, show (1#64).getLsbD 1 = false from rfl, Bool.or_false]
  have twoBits (x : Word) : (x ||| 5#64).getLsbD 1 = x.getLsbD 1 := by
    simp only [BitVec.getLsbD_or, show (5#64).getLsbD 1 = false from rfl, Bool.or_false]
  unfold flagsAfterCapture
  split
  · split
    · exact twoBits _
    · exact oneBit _
  · rfl

private theorem guardAddress (base : Word) (site : Nat) :
    addr (base + 68#64) site = addr base (site + 68) := by
  simp only [addr, BitVec.ofNat_add]
  bv_omega

private theorem useFetched {base oldBase : Word} {s t : State} {events : List Event}
    (ran : Fetched (ARM64.program oldBase) s events t) : Fetched (program base) s events t := by
  induction ran with
  | done => exact .done _
  | next live fetch step rest ih => exact .next live fetch step ih

theorem fetched_rtt_guard : RTTGuardExpected := by
  intro base s ready pc image reads
  have enter : s.pc = addr (base + 68#64) 0x1d8 := pc.trans (guardAddress base 0x1d8).symm
  have same : ∀ i : Fin 9, word (0x21c + 4 * i.val) = armWord (0x1d8 + 4 * i.val) := by
    decide +kernel
  obtain ⟨t, events, ran, alive, mem, stack, exit, keep, sample, length⟩ :=
    ARM64.fetched_rtt_guard (base + 68#64) s ready enter (fun i => by
      unfold ARM64.code
      rw [guardAddress]
      have offset : 0x1d8 + 4 * i.val + 68 = 0x21c + 4 * i.val := by omega
      rw [offset]
      obtain ⟨align, exec, read⟩ := image i
      exact ⟨align, exec, read.trans (same i)⟩) reads
  refine ⟨t, events, useFetched ran, alive, mem, stack, ?_, keep, sample, length⟩
  rw [exit, guardAddress]
  split <;> rfl

theorem rtt_guard_requires_eliciting (s : State) (eligible : rttEligible s) :
    (reg s 25#5).getLsbD 1 = true := by
  have bit := congrArg (fun word : Word => word.getLsbD 1) eligible.1
  simpa only [BitVec.getLsbD_and, show (6#64).getLsbD 1 = true from rfl, Bool.and_true] using bit

end Quic.OnAck.ARM64.Provenance
