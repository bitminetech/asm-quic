import Expected.QuicOnAckARM64RetirementRequest
import Proofs.QuicOnAckARM64Caller
import Std.Tactic.BVDecide

namespace Quic.OnAck.ARM64.Rebound

open Arm64
set_option maxRecDepth 4096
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
  simp [Arm64.State.advancePC, Arm64.State.setPC, addr, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readPC (s : Arm64.State) (pc : Word) (r : BitVec 5) :
    reg (s.setPC pc) r = reg s r := rfl


private theorem regsPC (s : Arm64.State) (p : Word) (r : BitVec 5) :
    reg (s.setPC p) r = reg s r := rfl

private theorem regsMem (s : Arm64.State) (m : Memory) (r : BitVec 5) :
    reg (s.setMem m) r = reg s r := rfl

private theorem regsWrite (s : Arm64.State) (r q : BitVec 5) (value : Word) (normal : r ≠ 31#5) :
    reg (s.writeReg64 (.gpr r) value) q = if q = r then value else reg s q := by
  by_cases zero : q = 31#5
  · simp [reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, normal, Ne.symm normal, zero]
  · simp [reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, normal, zero]

private theorem addWord (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

private theorem subWord (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  bv_omega

private theorem wordRoundtrip (m : Memory) (a x : Word) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]


private theorem storeHead (p : Program) (s : Arm64.State)
    (aligned : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + 144#64) 8 = true)
    (hi : s.mem.canWrite (s.sp + 144#64 + 8#64) 8 = true) :
    p.evalInst (.stp .W64 (.gpr 9#5) (.gpr 0#5) (.Offset .sp 144#64)) s =
      (s.setMem ((s.mem.write64 (s.sp + 144#64) (reg s 9#5)).write64
        (s.sp + 144#64 + 8#64) (reg s 0#5))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + 144#64) 8 && s.mem.canWrite (s.sp + 144#64 + 8#64) 8)
    then _ else _) = _
  rw [lo, hi]
  rfl

private theorem storeMode (p : Program) (s : Arm64.State)
    (aligned : s.spAligned = true) (write : s.mem.canWrite (s.sp + 160#64) 8 = true) :
    p.evalInst (.str .X64 (.gpr 10#5) (.Offset .sp 160#64)) s =
      (s.setMem (s.mem.write64 (s.sp + 160#64) (reg s 10#5))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + 160#64) 8) then _ else _) = _
  rw [write]
  rfl

private theorem subtractOffsets (p : Program) (s : Arm64.State) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUB (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr d) (reg s a - reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, BitVec.shiftLeft_zero, subWord, reg]

theorem fetched_retirement_setup : RetirementSetupExpected := by
  intro base target s ready pc memory linked
  let p := program base
  let a := (s.writeReg64 (.gpr 9#5) (reg s 19#5 - reg s 27#5)).setPC (addr base 0x1d0)
  let b := (a.writeReg64 (.gpr 0#5) (reg s 0#5 - reg s 27#5)).setPC (addr base 0x1d4)
  let c := (b.setMem (recordGoneHead s)).setPC (addr base 0x1d8)
  let d := (c.writeReg64 (.gpr 10#5) 1#64).setPC (addr base 0x1dc)
  let e := (d.setMem (recordGoneMemory s)).setPC (addr base 0x1e0)
  let f := (e.writeReg64 (.gpr 0#5) (reg s 27#5)).setPC (addr base 0x1e4)
  let g := (f.writeReg64 (.gpr 1#5) (recordGoneRequest s)).setPC (addr base 0x1e8)
  let t := (g.writeReg64 .lr (addr base 0x1ec)).setPC target
  have sa := one ready pc (memory.image ⟨0, by decide⟩)
    (i := .addSubShift .W64 .SUB (.gpr 9#5) (.gpr 19#5) (.gpr 27#5) .LSL 0)
    (by decide +kernel) (t := a) (by
      rw [subtractOffsets p, nextPC (site := 0x1cc)
        (pc := show (s.writeReg64 (.gpr 9#5) _).pc = _ from pc)])
  have sb := one (site := 0x1d0) (show a.status = .Running from ready) rfl (memory.image ⟨1, by decide⟩)
    (i := .addSubShift .W64 .SUB (.gpr 0#5) (.gpr 0#5) (.gpr 27#5) .LSL 0)
    (by decide +kernel) (t := b) (by
      rw [subtractOffsets p, nextPC (site := 0x1d0) rfl]
      rfl)
  have sc := one (site := 0x1d4) (show b.status = .Running from ready) rfl (memory.image ⟨2, by decide⟩)
    (i := .stp .W64 (.gpr 9#5) (.gpr 0#5) (.Offset .sp 144#64)) (by decide +kernel) (t := c) (by
      rw [storeHead p b memory.aligned memory.writeHead.1 memory.writeHead.2,
        nextPC (site := 0x1d4) rfl]
      rfl)
  have sd := one (site := 0x1d8) (show c.status = .Running from ready) rfl (memory.image ⟨3, by decide⟩)
    (i := .moveWide .W64 .MOVZ (.gpr 10#5) 1 0) (by decide +kernel) (t := d) (by
      change (c.writeReg64 (.gpr 10#5) 1#64).advancePC = _
      rw [nextPC (site := 0x1d8) rfl])
  have se := one (site := 0x1dc) (show d.status = .Running from ready) rfl (memory.image ⟨4, by decide⟩)
    (i := .str .X64 (.gpr 10#5) (.Offset .sp 160#64)) (by decide +kernel) (t := e) (by
      have offset : recordGoneRequest s + 16#64 = s.sp + 160#64 := by unfold recordGoneRequest; bv_omega
      have can : d.mem.canWrite (d.sp + 160#64) 8 = true := by
        rw [show d.sp = s.sp from rfl, ← offset]
        exact memory.writeTail
      rw [storeMode p d memory.aligned can, nextPC (site := 0x1dc) rfl, show d.sp = s.sp from rfl, ← offset]
      rfl)
  have sf := one (site := 0x1e0) (show e.status = .Running from ready) rfl (memory.image ⟨5, by decide⟩)
    (i := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0)
    (by decide +kernel) (t := f) (by
      simp [p, Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.readReg64,
        evalLogical, shiftVal, shift64]
      rw [nextPC (site := 0x1e0) rfl]
      rfl)
  have sg := one (site := 0x1e4) (show f.status = .Running from ready) rfl (memory.image ⟨6, by decide⟩)
    (i := .addSubImm .W64 .ADD (.gpr 1#5) .sp 144 false) (by decide +kernel) (t := g) (by
      change (f.writeReg64 (.gpr 1#5) (AddWithCarry64 s.sp 144#64 false).1).advancePC = _
      rw [addWord, nextPC (site := 0x1e4) rfl]
      rfl)
  have st := one (site := 0x1e8) (show g.status = .Running from ready) rfl (memory.image ⟨7, by decide⟩)
    (i := .bl (-1656#64)) (by decide +kernel) (t := t) (by
      change (g.writeReg64 .lr (g.pc + 4#64)).setPC (g.pc + -1656#64) = _
      have next : g.pc + 4#64 = addr base 0x1ec := by simp [g, State.setPC, addr, BitVec.add_assoc]
      rw [next, ← BitVec.sub_eq_add_neg, show g.pc = addr base 0x1e8 from rfl, linked])
  refine ⟨t, _, appendFetched sa (appendFetched sb (appendFetched sc (appendFetched sd (appendFetched se
    (appendFetched sf (appendFetched sg st)))))), ready, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro r n0 n1 n9 n10 n30
  simp [t, g, f, e, d, c, b, a, Reg.lr, regsPC, regsMem, regsWrite, n0, n1, n9, n10, n30]

private theorem requestWordsApart (base : Word) (a b : Nat) (ha : a < 3) (hb : b < 3) (neq : a ≠ b)
    (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
    base + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 k ≠
      base + BitVec.ofNat 64 (8 * b) + BitVec.ofNat 64 l := by
  intro collision
  have equal : BitVec.ofNat 64 (8 * a + k) = BitVec.ofNat 64 (8 * b + l) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  have n := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * a + k < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * b + l < 2^64)] at n
  omega

theorem retirement_request_values : RetirementRequestExpected := by
  intro s
  let a := recordGoneRequest s
  have apart01 : ∀ k < 8, ∀ l < 8, a + BitVec.ofNat 64 k ≠ a + 8#64 + BitVec.ofNat 64 l := by
    intro k hk l hl
    simpa using requestWordsApart a 0 1 (by decide) (by decide) (by decide) k hk l hl
  have apart02 : ∀ k < 8, ∀ l < 8, a + BitVec.ofNat 64 k ≠ a + 16#64 + BitVec.ofNat 64 l := by
    intro k hk l hl
    simpa using requestWordsApart a 0 2 (by decide) (by decide) (by decide) k hk l hl
  have apart12 : ∀ k < 8, ∀ l < 8, a + 8#64 + BitVec.ofNat 64 k ≠ a + 16#64 + BitVec.ofNat 64 l := by
    intro k hk l hl
    exact requestWordsApart a 1 2 (by decide) (by decide) (by decide) k hk l hl
  constructor
  · unfold recordGoneMemory recordGoneHead
    rw [Portable.read64Outside _ _ _ _ apart02, Portable.read64Outside _ _ _ _ apart01, wordRoundtrip]
    bv_omega
  · constructor
    · unfold recordGoneMemory recordGoneHead
      rw [Portable.read64Outside _ _ _ _ apart12, wordRoundtrip]
      bv_omega
    · exact wordRoundtrip _ _ _

end Quic.OnAck.ARM64.Rebound
