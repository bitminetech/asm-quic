import Expected.QuicOnAckARM64ReboundReturn
import Proofs.QuicOnAckARM64Epilogue
import Proofs.QuicOnAckARM64ReboundBody

namespace Quic.OnAck.ARM64.Rebound

open Arm64
open Portable (saveArea prologueMem returnArea readSaved savedReg_restored)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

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

private theorem portableRun {base oldBase : Word} {s t : Arm64.State} {events : List Event}
    (run : Fetched (Portable.program oldBase) s events t) :
    Fetched (program base) s events t := by
  induction run with
  | done => exact .done _
  | next running fetch step rest ih => exact .next running fetch step ih

private theorem rebasedReturn (base : Word) (off : Nat) :
    addr (base + 24#64) (0x304 + off) = addr base (0x31c + off) := by
  simp only [addr, BitVec.ofNat_add]
  bv_omega

private theorem fetched_zero_gate (base : Word) (s : Arm64.State)
    (ready : s.status = .Running) (pc : s.pc = addr base 0x34) (count : reg s 22#5 = 0#64)
    (moveCode : code base s.mem 0x34) (branchCode : code base s.mem 0x38) :
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = addr base 0x31c ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ events.length = 2 := by
  let m := (s.writeReg64 (.gpr 25#5) 0#64).setPC (addr base 0x38)
  let t := m.setPC (addr base 0x31c)
  have first := one ready pc moveCode (i := .moveWide .W64 .MOVZ (.gpr 25#5) 0 0)
    (by decide +kernel) (t := m) (by
      change (s.writeReg64 (.gpr 25#5) 0#64).advancePC = _
      rw [nextPC (site := 0x34) (pc := show (s.writeReg64 (.gpr 25#5) 0#64).pc = _ from pc)])
  have same : reg m 22#5 = reg s 22#5 := rfl
  have second := one (show m.status = .Running from ready) (show m.pc = addr base 0x38 from rfl)
    branchCode (i := .cbz .W64 false (.gpr 22#5) 740#64)
    (by decide +kernel) (t := t) (by
      change (if reg m 22#5 == 0#64 then m.setPC (m.pc + 740#64) else m.advancePC) = _
      have jump : m.pc + 740#64 = addr base 0x31c := by
        change addr base 0x38 + 740#64 = addr base 0x31c
        simp [addr, BitVec.add_assoc]
      simp [same, count, jump, t])
  exact ⟨t, _, appendFetched first second, ready, rfl, rfl, rfl, rfl⟩

theorem fetched_zero_count : ZeroCountExpected := by
  intro base s ready pc grants image readRequest zero readFrame
  have originalEntry (j : Fin 5) : Portable.code base (prologueMem s 8) (0x20 + 4 * j.val) := by
    have ident : 4 * (8 + j.val) = 0x20 + 4 * j.val := by omega
    obtain ⟨align, perm, read⟩ := image ⟨8 + j.val, by omega⟩
    rw [ident] at read align perm
    have eq : ∀ k : Fin 5, word (0x20 + 4 * k.val) = Portable.word (0x20 + 4 * k.val) := by
      decide +kernel
    exact ⟨align, perm, read.trans (eq j)⟩
  obtain ⟨a, setup, ran, aReady, aPC, aStack, aMem, _, _, _, _, aCount, _, aSteps⟩ :=
    Portable.fetched_loaded_entry base s ready pc grants originalEntry readRequest
  have aZero : reg a 22#5 = 0#64 := aCount.trans zero
  obtain ⟨b, dispatch, branch, bReady, returnPC, bMem, bStack, bSteps⟩ :=
    fetched_zero_gate base a aReady aPC aZero
      (by rw [aMem]; exact image ⟨13, by decide⟩)
      (by rw [aMem]; exact image ⟨14, by decide⟩)
  have savedMem := bMem.trans aMem
  have sp := bStack.trans aStack
  have area : returnArea b = saveArea s := by
    unfold returnArea saveArea
    rw [sp]
    bv_omega
  have bAligned : b.spAligned = true := by
    have low : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using grants.aligned
    have aligned : b.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [sp, BitVec.toNat_and]
      change (s.sp - 176#64).toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
      have source := congrArg BitVec.toNat low
      rw [BitVec.toNat_and] at source
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0 at source
      rw [Nat.and_two_pow_sub_one_eq_mod] at source
      change (2 ^ 64 - 176 + s.sp.toNat) % 2 ^ 64 % 16 = 0
      omega
    simp [State.spAligned, aligned]
  obtain ⟨t, finish, ret, retReady, donePC, doneSP, doneMem, status, saved, _, cSteps⟩ :=
    Portable.fetched_epilogue (base + 24#64) b bReady
      (returnPC.trans (rebasedReturn base 0).symm) bAligned
      (fun i => by
        rw [savedMem]
        have index : 4 * (199 + i.val) = 0x31c + 4 * i.val := by omega
        obtain ⟨align, perm, read⟩ := image ⟨199 + i.val, by omega⟩
        rw [index] at align perm read
        rw [Portable.code, rebasedReturn]
        have eq : ∀ j : Fin 9, word (0x31c + 4 * j.val) = Portable.word (0x304 + 4 * j.val) := by
          decide +kernel
        exact ⟨align, perm, read.trans (eq i)⟩)
      (by rwa [savedMem, area])
  refine ⟨t, _, appendFetched (portableRun ran) (appendFetched branch (portableRun ret)), retReady, ?_, ?_, doneMem.trans savedMem,
    status, ?_, by simp [aSteps, bSteps, cSteps]⟩
  · rw [donePC, savedMem, area]
    exact readSaved s 1 (by decide)
  · rw [doneSP, sp]
    bv_omega
  · intro r lo hi
    obtain ⟨valid, original⟩ := savedReg_restored r lo hi
    rw [saved r lo hi, savedMem, area, readSaved s _ valid, original]

theorem fetched_timer_call : TimerCallExpected := by
  intro base target s ready pc linked image
  let a := (s.writeReg64 (.gpr 0#5) (reg s 19#5)).setPC (addr base 0x314)
  let b := (a.writeReg64 (.gpr 1#5) (reg s 27#5 + 208#64)).setPC (addr base 0x318)
  let entry := (b.writeReg64 .lr (addr base 0x31c)).setPC target
  have first := one (site := 0x310) ready pc (image ⟨0, by decide⟩)
    (i := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    (by decide +kernel) (t := a) (by
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.readReg64,
        evalLogical, shiftVal, shift64]
      exact nextPC (site := 0x310) (pc := show
        (s.writeReg64 (.gpr 0#5) (s.regs.read 19#5)).pc = _ from pc))
  have second := one (site := 0x314) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 27#5) 208 false)
    (by decide +kernel) (t := b) (by
      change (a.writeReg64 (.gpr 1#5) (AddWithCarry64 (reg s 27#5) 208#64 false).1).advancePC = _
      have added : (AddWithCarry64 (reg s 27#5) 208#64 false).1 = reg s 27#5 + 208#64 := by
        change (0#65 + (208#65 + (reg s 27#5).setWidth 65)).setWidth 64 = _
        simp [BitVec.setWidth_add, BitVec.add_comm]
      rw [added, nextPC (site := 0x314) rfl])
  have third := one (site := 0x318) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .bl 1080#64) (by decide +kernel) (t := entry) (by
      change (b.writeReg64 .lr (b.pc + 4#64)).setPC (b.pc + 1080#64) = _
      have ret : b.pc + 4#64 = addr base 0x31c := by simp [b, State.setPC, addr, BitVec.add_assoc]
      rw [ret, show b.pc = addr base 0x318 from rfl, linked])
  exact ⟨entry, _, appendFetched first (appendFetched second third), ready,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fetched_empty_handshake_timer : EmptyHandshakeTimerExpected := by
  intro base target s ready pc image first linked
  obtain ⟨a, pre, before, aReady, aPC, aMem, aSp, preserve, preLen⟩ :=
    fetched_empty base s true ready pc image first
  have timerCode (i : Fin 3) : code base a.mem (0x310 + 4 * i.val) := by
    rw [aMem]
    have offset : 4 * (196 + i.val) = 0x310 + 4 * i.val := by omega
    simpa only [offset] using image ⟨196 + i.val, by omega⟩
  obtain ⟨t, suffix, after, alive, targetPC, stack, mem, conn, clock, link, tailLen⟩ :=
    fetched_timer_call base target a aReady aPC linked timerCode
  refine ⟨t, pre ++ suffix, appendFetched before after, alive, targetPC,
    stack.trans aSp, mem.trans aMem, conn.trans (preserve 19#5 (by decide)), ?_, link, ?_⟩
  · rw [clock, preserve 27#5 (by decide)]
  · simp [preLen, tailLen]

theorem fetched_underuse_snapshot : UnderuseSnapshotExpected := by
  intro base s ready pc image aligned readable writable
  let flags := s.mem.read64 (reg s 19#5 + 72#64)
  let selected := flags &&& 0x40000#64
  let a := (s.writeReg64 (.gpr 9#5) flags).setPC (addr base 0x40)
  let b := (a.writeReg64 (.gpr 9#5) selected).setPC (addr base 0x44)
  let t := (b.setMem (s.mem.write64 (s.sp + 32#64) selected)).setPC (addr base 0x48)
  have first := one (site := 0x3c) ready pc (image ⟨0, by decide⟩)
    (i := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 72#64))
    (by decide +kernel) (t := a) (by
      have loaded : (program base).evalInst
          (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 72#64)) s =
          (s.writeReg64 (.gpr 9#5) flags).advancePC := by
        unfold reg at readable
        simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readable, State.writeReg, flags, reg]
      rw [loaded]
      exact nextPC (site := 0x3c) (pc := show
        (s.writeReg64 (.gpr 9#5) flags).pc = _ from pc))
  have second := one (site := 0x40) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .logicalImm .W64 .AND (.gpr 9#5) (.gpr 9#5) 0x40000#64)
    (by decide +kernel) (t := b) (by
      change (a.writeReg64 (.gpr 9#5) selected).advancePC = _
      exact nextPC (site := 0x40) rfl)
  have third := one (site := 0x44) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .str .X64 (.gpr 9#5) (.Offset .sp 32#64)) (by decide +kernel) (t := t) (by
      have store : (program base).evalInst (.str .X64 (.gpr 9#5) (.Offset .sp 32#64)) b =
          (b.setMem (s.mem.write64 (s.sp + 32#64) selected)).advancePC := by
        change (if !b.spAligned then _ else _) = _
        rw [show b.spAligned = true from aligned]
        change (if !b.mem.canWrite (b.sp + 32#64) 8 then _ else _) = _
        rw [show b.mem.canWrite (b.sp + 32#64) 8 = true from writable]
        rfl
      rw [store]
      exact nextPC (site := 0x44) rfl)
  refine ⟨t, _, appendFetched first (appendFetched second third), ready,
    rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro r untouched
  unfold t b a reg State.readReg64 State.writeReg64 State.setMem State.setPC
  by_cases zero : r = 31#5
  · simp [zero]
  · simp [RegFile.read, RegFile.write, untouched, zero]

private theorem addArgument (base : Word) (s : Arm64.State) (dst : BitVec 5)
    (src : Reg) (imm : BitVec 12) (site : Nat)
    (cut : s.pc = addr base site) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr dst) src imm false) s =
      (s.writeReg64 (.gpr dst) (s.readReg64 src + imm.zeroExtend 64)).setPC (addr base (site + 4)) := by
  let x := s.readReg64 src
  let y : Word := imm.zeroExtend 64
  have added : (AddWithCarry64 x y false).1 = x + y := by
    change (0#65 + (y.setWidth 65 + x.setWidth 65)).setWidth 64 = _
    simp [BitVec.setWidth_add, BitVec.add_comm]
  change (s.writeReg64 (.gpr dst) (AddWithCarry64 x y false).1).advancePC = _
  rw [added]
  exact nextPC (site := site) (pc := show
    (s.writeReg64 (.gpr dst) (x + y)).pc = _ from cut)

theorem fetched_congestion_call : CongestionCallExpected := by
  intro base target s ready pc linked image
  let a := (s.writeReg64 (.gpr 0#5) (reg s 19#5 + 0x8b8#64)).setPC (addr base 0x2b0)
  let b := (a.writeReg64 (.gpr 1#5) (s.sp + 8#64)).setPC (addr base 0x2b4)
  let c := (b.writeReg64 (.gpr 2#5) (s.sp + 16#64)).setPC (addr base 0x2b8)
  let d := (c.writeReg64 (.gpr 3#5) (s.sp + 32#64)).setPC (addr base 0x2bc)
  let entry := (d.writeReg64 .lr (addr base 0x2c0)).setPC target
  have aa := one (site := 0x2ac) ready pc (image ⟨0, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0x8b8 false)
    (by decide +kernel) (t := a) (addArgument base s 0#5 (.gpr 19#5) 0x8b8 0x2ac pc)
  have ab := one (site := 0x2b0) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 1#5) .sp 8 false)
    (by decide +kernel) (t := b) (addArgument base a 1#5 .sp 8 0x2b0 rfl)
  have ac := one (site := 0x2b4) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 2#5) .sp 16 false)
    (by decide +kernel) (t := c) (addArgument base b 2#5 .sp 16 0x2b4 rfl)
  have ad := one (site := 0x2b8) (show c.status = .Running from ready) rfl (image ⟨3, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 3#5) .sp 32 false)
    (by decide +kernel) (t := d) (addArgument base c 3#5 .sp 32 0x2b8 rfl)
  have ae := one (site := 0x2bc) (show d.status = .Running from ready) rfl (image ⟨4, by decide⟩)
    (i := .bl 948#64) (by decide +kernel) (t := entry) (by
      change (d.writeReg64 .lr (d.pc + 4#64)).setPC (d.pc + 948#64) = _
      have ret : d.pc + 4#64 = addr base 0x2c0 := by simp [d, State.setPC, addr, BitVec.add_assoc]
      rw [ret, show d.pc = addr base 0x2bc from rfl, linked])
  exact ⟨entry, _, appendFetched aa (appendFetched ab (appendFetched ac (appendFetched ad ae))),
    ready, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fetched_detection_call : DetectionCallExpected := by
  intro base target s ready pc linked image aligned lo hi
  let a := (s.writeReg64 (.gpr 9#5) (reg s 19#5 - reg s 27#5)).setPC (addr base 0x248)
  let b := (a.setMem (detectionMemory s)).setPC (addr base 0x24c)
  let c := (b.writeReg64 (.gpr 0#5) (reg s 27#5)).setPC (addr base 0x250)
  let d := (c.writeReg64 (.gpr 1#5) (s.sp + 8#64)).setPC (addr base 0x254)
  let entry := (d.writeReg64 .lr (addr base 0x258)).setPC target
  have aa := one (site := 0x244) ready pc (image ⟨0, by decide⟩)
    (i := .addSubShift .W64 .SUB (.gpr 9#5) (.gpr 19#5) (.gpr 27#5) .LSL 0)
    (by decide +kernel) (t := a) (by
      have subWord (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
        simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
        bv_omega
      have evaluated : (program base).evalInst
          (.addSubShift .W64 .SUB (.gpr 9#5) (.gpr 19#5) (.gpr 27#5) .LSL 0) s =
          (s.writeReg64 (.gpr 9#5) (reg s 19#5 - reg s 27#5)).advancePC := by
        simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
          State.readReg, State.writeReg, BitVec.shiftLeft_zero, subWord, reg]
      rw [evaluated]
      exact nextPC (site := 0x244) (pc := show
        (s.writeReg64 (.gpr 9#5) (reg s 19#5 - reg s 27#5)).pc = _ from pc))
  have ab := one (site := 0x248) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .stp .W64 (.gpr 9#5) (.gpr 20#5) (.Offset .sp 8#64))
    (by decide +kernel) (t := b) (by
      have store : (program base).evalInst (.stp .W64 (.gpr 9#5) (.gpr 20#5) (.Offset .sp 8#64)) a =
          (a.setMem (detectionMemory s)).advancePC := by
        change (if !a.spAligned then _ else _) = _
        rw [show a.spAligned = true from aligned]
        change (if !(a.mem.canWrite (a.sp + 8#64) 8 && a.mem.canWrite (a.sp + 8#64 + 8#64) 8)
          then _ else _) = _
        have double : a.sp + 8#64 + 8#64 = a.sp + 16#64 := by
          simp [BitVec.add_assoc]
        rw [double, show a.mem.canWrite (a.sp + 8#64) 8 = true from lo,
          show a.mem.canWrite (a.sp + 16#64) 8 = true from hi]
        rfl
      rw [store]
      exact nextPC (site := 0x248) rfl)
  have ac := one (site := 0x24c) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0)
    (by decide +kernel) (t := c) (by
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.readReg64,
        evalLogical, shiftVal, shift64]
      exact nextPC (site := 0x24c) rfl)
  have ad := one (site := 0x250) (show c.status = .Running from ready) rfl (image ⟨3, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 1#5) .sp 8 false)
    (by decide +kernel) (t := d) (addArgument base c 1#5 .sp 8 0x250 rfl)
  have ae := one (site := 0x254) (show d.status = .Running from ready) rfl (image ⟨4, by decide⟩)
    (i := .bl 428#64) (by decide +kernel) (t := entry) (by
      change (d.writeReg64 .lr (d.pc + 4#64)).setPC (d.pc + 428#64) = _
      have ret : d.pc + 4#64 = addr base 0x258 := by simp [d, State.setPC, addr, BitVec.add_assoc]
      rw [ret, show d.pc = addr base 0x254 from rfl, linked])
  exact ⟨entry, _, appendFetched aa (appendFetched ab (appendFetched ac (appendFetched ad ae))),
    ready, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fetched_pto_validation : PTOValidationExpected := by
  intro base s ready pc image writable
  let number := reg s 9#5
  let a := (s.setPState (AddWithCarry64 number 1#64 false).2).setPC (addr base 0x308)
  let b := a.setPC (addr base (if number = -1#64 then 0x310 else 0x30c))
  have aa := one (site := 0x304) ready pc (image ⟨0, by decide⟩)
    (i := .addSubImm .W64 .ADDS .xzr (.gpr 9#5) 1 false)
    (by decide +kernel) (t := a) (by
      change (s.setPState (AddWithCarry64 number 1#64 false).2).advancePC = _
      exact nextPC (site := 0x304) (pc := show (s.setPState _).pc = _ from pc))
  have zero : a.pstate.z = (number == -1#64) := by
    change ((AddWithCarry64 number 1#64 false).1 == 0#64) = _
    have add : (AddWithCarry64 number 1#64 false).1 = number + 1#64 := by
      change (0#65 + (1#65 + number.setWidth 65)).setWidth 64 = _
      simp [BitVec.setWidth_add, BitVec.add_comm]
    rw [add]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    bv_omega
  have ab := one (site := 0x308) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .bCond .EQ 8#64) (by decide +kernel) (t := b) (by
      change (if a.pstate.z then a.setPC (a.pc + 8#64) else a.advancePC) = b
      simp only [zero, beq_iff_eq]
      have jump : a.pc + 8#64 = addr base 0x310 := by simp [a, State.setPC, addr, BitVec.add_assoc]
      by_cases empty : number = -1#64
      · rw [if_pos empty, jump]
        unfold b
        rw [if_pos empty]
      · rw [if_neg empty, nextPC (site := 0x308) rfl]
        unfold b
        rw [if_neg empty])
  by_cases empty : number = -1#64
  · have donePC : b.pc = addr base 0x310 := by simp [b, State.setPC, empty]
    refine ⟨b, _, appendFetched aa ab, ready, donePC, rfl, (fun _ => rfl), ?_, ?_⟩
    · simp [b, a, State.setPC, State.setPState, show reg s 9#5 = -1#64 from empty]
    · simp [show reg s 9#5 = -1#64 from empty]
  · have storePC : b.pc = addr base 0x30c := by
      change addr base (if number = -1#64 then 0x310 else 0x30c) = _
      rw [if_neg empty]
    let t := (b.setMem (s.mem.write64 (reg s 19#5 + 0x8f8#64) 0#64)).setPC (addr base 0x310)
    have ac := one (site := 0x30c) (show b.status = .Running from ready) storePC (image ⟨2, by decide⟩)
      (i := .str .X64 .xzr (.Offset (.gpr 19#5) 0x8f8#64)) (by decide +kernel) (t := t) (by
        have write : (program base).evalInst (.str .X64 .xzr (.Offset (.gpr 19#5) 0x8f8#64)) b =
            (b.setMem (s.mem.write64 (reg s 19#5 + 0x8f8#64) 0#64)).advancePC := by
          have yes : b.mem.canWrite (b.readReg64 (.gpr 19#5) + 0x8f8#64) 8 = true := writable empty
          simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
            checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, yes, reg]
          rfl
        rw [write]
        exact nextPC (site := 0x30c) (pc := show (b.setMem _).pc = _ from storePC))
    refine ⟨t, _, appendFetched aa (appendFetched ab ac), ready, rfl, rfl, (fun _ => rfl), ?_, ?_⟩
    · rw [if_neg (show reg s 9#5 ≠ -1#64 from empty)]
      rfl
    · rw [if_neg (show reg s 9#5 ≠ -1#64 from empty)]
      rfl

private theorem loadConnectionWord (base : Word) (s : Arm64.State) (site : Nat) (off : Word)
    (pc : s.pc = addr base site)
    (readable : s.mem.canRead (reg s 19#5 + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) off)) s =
      (s.writeReg64 (.gpr 9#5) (s.mem.read64 (reg s 19#5 + off))).setPC (addr base (site + 4)) := by
  have loaded : (program base).evalInst
      (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) off)) s =
      (s.writeReg64 (.gpr 9#5) (s.mem.read64 (reg s 19#5 + off))).advancePC := by
    unfold reg at readable
    simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readable, State.writeReg, reg]
  rw [loaded]
  exact nextPC (site := site) (pc := show
    (s.writeReg64 (.gpr 9#5) (s.mem.read64 (reg s 19#5 + off))).pc = _ from pc)

private theorem writeNine (s : Arm64.State) (x : Word) (r : BitVec 5) (neq : r ≠ 9#5) :
    reg (s.writeReg64 (.gpr 9#5) x) r = reg s r := by
  unfold reg State.readReg64 State.writeReg64
  by_cases zero : r = 31#5
  · simp [zero]
  · simp [RegFile.read, RegFile.write, neq, zero]

theorem fetched_pto_role : PTORoleExpected := by
  intro base s ready pc image roleReadable flagsReadable
  let role := s.mem.read64 (reg s 19#5 + 16#64)
  let flags := s.mem.read64 (reg s 19#5 + 72#64)
  let a := (s.writeReg64 (.gpr 9#5) role).setPC (addr base 0x2d8)
  intro server confirmed
  have sa := one (site := 0x2d4) ready pc (image ⟨0, by decide⟩)
    (i := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 16#64))
    (by decide +kernel) (t := a) (loadConnectionWord base s 0x2d4 16#64 pc roleReadable)
  by_cases client : role = 0#64
  · let b := a.setPC (addr base 0x2dc)
    let c := (b.writeReg64 (.gpr 9#5) flags).setPC (addr base 0x2e0)
    let t := c.setPC (addr base (if confirmed then 0x30c else 0x2e4))
    have sb := one (site := 0x2d8) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
      (i := .cbz .W64 true (.gpr 9#5) 52#64) (by decide +kernel) (t := b) (by
        have value : a.readReg64 (.gpr 9#5) = 0#64 := client
        simp [Program.evalInst, execInstWithSvc, State.readReg, value]
        exact nextPC (site := 0x2d8) rfl)
    have sc := one (site := 0x2dc) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
      (i := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 19#5) 72#64))
      (by decide +kernel) (t := c) (loadConnectionWord base b 0x2dc 72#64 rfl (flagsReadable client))
    have st := one (site := 0x2e0) (show c.status = .Running from ready) rfl (image ⟨3, by decide⟩)
      (i := .tbz .W32 true (.gpr 9#5) 3 44#64) (by decide +kernel) (t := t) (by
        change (if (reg c 9#5).getLsbD 3 == true then c.setPC (c.pc + 44#64) else c.advancePC) = _
        rw [show (reg c 9#5).getLsbD 3 = confirmed from rfl, nextPC (site := 0x2e0) rfl]
        have reset : c.pc + 44#64 = addr base 0x30c := by simp [c, State.setPC, addr, BitVec.add_assoc]
        cases h : confirmed <;> simp [t, h, reset])
    have noServer : server = false := by change (role != 0#64) = false; rw [client]; rfl
    refine ⟨t, _, appendFetched sa (appendFetched sb (appendFetched sc st)), ready,
      ?_, rfl, rfl, ?_, ?_⟩
    · rw [noServer]; rfl
    · intro r neq
      change reg (b.writeReg64 (.gpr 9#5) flags) r = reg s r
      rw [writeNine b flags r neq]
      exact writeNine s role r neq
    · rw [noServer]; rfl
  · let t := a.setPC (addr base 0x30c)
    have st := one (site := 0x2d8) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
      (i := .cbz .W64 true (.gpr 9#5) 52#64) (by decide +kernel) (t := t) (by
        have value : a.readReg64 (.gpr 9#5) = role := rfl
        have jump : a.pc + 52#64 = addr base 0x30c := by simp [a, State.setPC, addr, BitVec.add_assoc]
        simp [Program.evalInst, execInstWithSvc, State.readReg, value, client, jump, t])
    have isServer : server = true := by
      change (role != 0#64) = true
      simpa using client
    refine ⟨t, _, appendFetched sa st, ready, ?_, rfl, rfl, ?_, ?_⟩
    · rw [isServer]; rfl
    · exact writeNine s role
    · rw [isServer]; rfl

theorem fetched_handshake_word : HandshakeWordExpected := by
  intro base s ready pc image align offsetRead wordRead
  let offset := s.mem.read64 (s.sp + 168#64)
  let a := (s.writeReg64 (.gpr 0#5) offset).setPC (addr base 0x2fc)
  let b := (a.writeReg64 (.gpr 0#5) (reg s 19#5 + offset)).setPC (addr base 0x300)
  let t := (b.writeReg64 (.gpr 9#5) (s.mem.read64 (handshakeWordAddress s))).setPC (addr base 0x304)
  have aa := one (site := 0x2f8) ready pc (image ⟨0, by decide⟩)
    (i := .ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 168#64))
    (by decide +kernel) (t := a) (by
      have loaded : (program base).evalInst (.ldr .W64 .X64 false (.gpr 0#5) (.Offset .sp 168#64)) s =
          (s.writeReg64 (.gpr 0#5) offset).advancePC := by
        have readable : s.mem.canRead (s.readReg64 .sp + 168#64) 8 = true := offsetRead
        simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, Memory.readSized, align, readable, State.writeReg,
          offset]
        rfl
      rw [loaded]
      exact nextPC (site := 0x2f8) (pc := show (s.writeReg64 (.gpr 0#5) offset).pc = _ from pc))
  have ab := one (site := 0x2fc) (show a.status = .Running from ready) rfl (image ⟨1, by decide⟩)
    (i := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 0#5) .LSL 0)
    (by decide +kernel) (t := b) (by
      have addWord (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
        change (0#65 + (y.setWidth 65 + x.setWidth 65)).setWidth 64 = _
        simp [BitVec.setWidth_add, BitVec.add_comm]
      have evaluated : (program base).evalInst
          (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) a =
          (a.writeReg64 (.gpr 0#5) (reg s 19#5 + offset)).advancePC := by
        simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
          State.readReg, State.writeReg, BitVec.shiftLeft_zero, addWord, reg,
          show a.readReg64 (.gpr 0#5) = offset from rfl,
          show a.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) from rfl]
      rw [evaluated]
      exact nextPC (site := 0x2fc) rfl)
  have ac := one (site := 0x300) (show b.status = .Running from ready) rfl (image ⟨2, by decide⟩)
    (i := .ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 16#64))
    (by decide +kernel) (t := t) (by
      have address : b.readReg64 (.gpr 0#5) + 16#64 = handshakeWordAddress s := rfl
      have loaded : (program base).evalInst (.ldr .W64 .X64 false (.gpr 9#5) (.Offset (.gpr 0#5) 16#64)) b =
          (b.writeReg64 (.gpr 9#5) (s.mem.read64 (handshakeWordAddress s))).advancePC := by
        have can : b.mem.canRead (handshakeWordAddress s) 8 = true := wordRead
        simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, Memory.readSized, can, State.writeReg, address]
        rfl
      rw [loaded]
      exact nextPC (site := 0x300) rfl)
  refine ⟨t, _, appendFetched aa (appendFetched ab ac), ready, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro r notZero notNine
  change reg (b.writeReg64 (.gpr 9#5) _) r = _
  rw [writeNine _ _ _ notNine]
  unfold b a reg State.readReg64 State.writeReg64 State.setPC
  by_cases zr : r = 31#5
  · simp [zr]
  · simp [RegFile.read, RegFile.write, notZero, zr]

end Quic.OnAck.ARM64.Rebound
