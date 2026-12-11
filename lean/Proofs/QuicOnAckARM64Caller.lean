import Expected.QuicOnAckARM64Caller
import Std.Tactic.BVDecide

namespace Quic.OnAck.ARM64.Portable

open Arm64
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem one {p : Program} {base : Word} {s t : Arm64.State} {i : Instr} {link : CallerLink} (site : Fin 8)
    (hook : p.externAt? (addr base (4 * site.val)) = none)
    (ready : s.status = .Running) (pc : s.pc = addr base (4 * site.val))
    (image : callerCode base s.mem site link) (decoded : decode (callerWords link)[site.val]! = some i)
    (effect : p.evalInst i s = t) : Fetched p s [observe s i] t := by
  obtain ⟨aligned, enabled, word⟩ := image
  refine .next ready ?_ effect (.done _)
  rw [pc]
  simp [Program.fetchMem, hook, aligned, enabled, word, decoded]

private theorem join {p : Program} {s t u : Arm64.State} {left right : List Event}
    (l : Fetched p s left t) (r : Fetched p t right u) : Fetched p s (left ++ right) u := by
  induction l with
  | done => exact r
  | next ready fetch step _ ih => exact .next ready fetch step (ih r)

private theorem onward {base : Word} {s : Arm64.State} {site : Nat}
    (pc : s.pc = addr base site) :
    s.advancePC = s.setPC (addr base (site + 4)) := by
  simp [State.advancePC, State.setPC, addr, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem savePair (p : Program) (s : Arm64.State) (lo hi : BitVec 5)
    (off : Word) (perm₀ : s.mem.canWrite (reg s 1#5 + off) 8 = true)
    (perm₁ : s.mem.canWrite (reg s 1#5 + off + 8#64) 8 = true) :
    p.evalInst (.stp .W64 (.gpr lo) (.gpr hi) (.Offset (.gpr 1) off)) s =
      (s.setMem ((s.mem.write64 (reg s 1#5 + off) (reg s lo)).write64
        (reg s 1#5 + off + 8#64) (reg s hi))).advancePC := by
  change (if !(s.mem.canWrite (reg s 1#5 + off) 8 && s.mem.canWrite (reg s 1#5 + off + 8#64) 8)
    then _ else _) = _
  rw [perm₀, perm₁]
  rfl

theorem read64Outside (m : Memory) (target address value : Word)
    (apart : ∀ k < 8, ∀ l < 8,
      target + BitVec.ofNat 64 k ≠ address + BitVec.ofNat 64 l) :
    (m.write64 address value).read64 target = m.read64 target := by
  have cells (k : Nat) (hk : k < 8) :
      (m.write64 address value).cells (target + BitVec.ofNat 64 k) =
        m.cells (target + BitVec.ofNat 64 k) := by
    have h0 : target + BitVec.ofNat 64 k ≠ address := by simpa using apart k hk 0 (by decide)
    have h1 := apart k hk 1 (by decide)
    have h2 := apart k hk 2 (by decide)
    have h3 := apart k hk 3 (by decide)
    have h4 := apart k hk 4 (by decide)
    have h5 := apart k hk 5 (by decide)
    have h6 := apart k hk 6 (by decide)
    have h7 := apart k hk 7 (by decide)
    simp only [Memory.write64, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, if_false]
  have h0 := cells 0 (by decide)
  have h1 := cells 1 (by decide)
  have h2 := cells 2 (by decide)
  have h3 := cells 3 (by decide)
  have h4 := cells 4 (by decide)
  have h5 := cells 5 (by decide)
  have h6 := cells 6 (by decide)
  have h7 := cells 7 (by decide)
  simp only [Memory.read64, Memory.read8, h0, h1, h2, h3, h4, h5, h6, h7]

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

theorem fetched_caller_for (variant : CallerLink) : CallerExpectedFor variant := by
  intro base target s ready pc memory linked
  let p := program target
  let req := callerRequest s
  let offset := reg s 19#5 - reg s 27#5
  let delay := s.mem.read64 (callerDelay s)
  let a := (s.writeReg64 (.gpr 1) req).setPC (addr base 4)
  let b := (a.writeReg64 (.gpr 9) offset).setPC (addr base 8)
  let c := (b.setMem (callerRequestHead s)).setPC (addr base 12)
  let d := (c.writeReg64 (.gpr 10) delay).setPC (addr base 16)
  let e := (d.setMem (callerRequestFull s)).setPC (addr base 20)
  let f := (e.writeReg64 (.gpr 0) (reg s 27#5)).setPC (addr base 24)
  let g := (f.writeReg64 (.gpr 2) (reg s 23#5)).setPC (addr base 28)
  let t := (g.writeReg64 .lr (addr base 32)).setPC target
  have codeAt (i : Fin 8) := memory.image i
  have hooks (i : Fin 8) : p.externAt? (addr base (4 * i.val)) = none := rfl
  have sa := one ⟨0, by decide⟩ (hooks _) ready (by simpa [addr] using pc)
    (codeAt _) (i := .addSubImm .W64 .ADD (.gpr 1) .sp 176 false)
    (by cases variant <;> decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 1) (AddWithCarry64 s.sp 176 false).1).advancePC = _
      rw [addWord, onward (site := 0)
        (pc := show (s.writeReg64 (.gpr 1) _).pc = _ from by simpa [addr] using pc)]
      rfl)
  have sb := one ⟨1, by decide⟩ (hooks _) (show a.status = .Running from ready) rfl
    (codeAt _) (i := .addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0)
    (by cases variant <;> decide +kernel) (t := b) (by
      have evaluated : p.evalInst (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 27) .LSL 0) a =
          (a.writeReg64 (.gpr 9) (AddWithCarry64 (reg s 19#5) (~~~(reg s 27#5)) true).1).advancePC := by
        simp [p, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
          State.writeReg, ← show reg a 19#5 = reg s 19#5 from rfl,
          ← show reg a 27#5 = reg s 27#5 from rfl, reg]
        rfl
      rw [evaluated, subWord, onward (site := 4) rfl])
  have reqB : reg b 1#5 = req := by simp [b, a, regsPC, regsWrite]
  have offB : reg b 9#5 = offset := by simp [b, regsPC, regsWrite]
  have sc := one ⟨2, by decide⟩ (hooks _) (show b.status = .Running from ready) rfl
    (codeAt _) (i := .stp .W64 (.gpr 9#5) (.gpr 22#5) (.Offset (.gpr 1) 0#64))
    (by cases variant <;> decide +kernel) (t := c) (by
      have lo : b.mem.canWrite (reg b 1#5 + 0#64) 8 = true := by
        rw [reqB, BitVec.add_zero]
        exact memory.writeHead.1
      have hi : b.mem.canWrite (reg b 1#5 + 0#64 + 8#64) 8 = true := by
        rw [reqB, BitVec.add_zero]
        exact memory.writeHead.2
      rw [savePair p b 9#5 22#5 _ lo hi, reqB, BitVec.add_zero, offB,
        onward (site := 8) rfl]
      rfl)
  have sd := one ⟨3, by decide⟩ (hooks _) (show c.status = .Running from ready) rfl
    (codeAt _) (i := .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 28) 88#64))
    (by cases variant <;> decide +kernel) (t := d) (by
      have read : c.mem.canRead (c.readReg64 (.gpr 28#5) + 88#64) 8 = true := memory.readDelay
      have evaluated : p.evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 28) 88#64)) c =
          (c.writeReg64 (.gpr 10) ((callerRequestHead s).read64 (callerDelay s))).advancePC := by
        simp [p, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
          AddrMode.baseReg, Memory.readSized, read, State.writeReg]
        rfl
      have kept : (callerRequestHead s).read64 (callerDelay s) = delay := by
        unfold callerRequestHead
        rw [read64Outside _ _ _ _ (fun k hk l hl => (memory.delayApart k hk l hl).2)]
        exact read64Outside _ _ _ _ (fun k hk l hl => (memory.delayApart k hk l hl).1)
      rw [evaluated, kept, onward (site := 12) rfl])
  have reqD : reg d 1#5 = req := by simpa [d, c, regsPC, regsMem, regsWrite] using reqB
  have delayD : reg d 10#5 = delay := by simp [d, regsPC, regsWrite]
  have tailOffset : req + 16#64 + 8#64 = req + 24#64 := by bv_omega
  have se := one ⟨4, by decide⟩ (hooks _) (show d.status = .Running from ready) rfl
    (codeAt _) (i := .stp .W64 (.gpr 26#5) (.gpr 10#5) (.Offset (.gpr 1) 16#64))
    (by cases variant <;> decide +kernel) (t := e) (by
      have lo : d.mem.canWrite (reg d 1#5 + 16#64) 8 = true := by
        rw [reqD]
        exact memory.writeTail.1
      have hi : d.mem.canWrite (reg d 1#5 + 16#64 + 8#64) 8 = true := by
        rw [reqD, tailOffset]
        exact memory.writeTail.2
      rw [savePair p d 26#5 10#5 _ lo hi, reqD, tailOffset, delayD, onward (site := 16) rfl]
      rfl)
  have sf := one ⟨5, by decide⟩ (hooks _) (show e.status = .Running from ready) rfl
    (codeAt _) (i := .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0)
    (by cases variant <;> decide +kernel) (t := f) (by
      simp [p, Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.readReg64,
        evalLogical, shiftVal, shift64]
      rw [onward (site := 20) rfl]
      rfl)
  have sg := one ⟨6, by decide⟩ (hooks _) (show f.status = .Running from ready) rfl
    (codeAt _) (i := .logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0)
    (by cases variant <;> decide +kernel) (t := g) (by
      simp [p, Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.readReg64,
        evalLogical, shiftVal, shift64]
      rw [onward (site := 24) rfl]
      rfl)
  have st := one ⟨7, by decide⟩ (hooks _) (show g.status = .Running from ready) rfl
    (codeAt _) (i := .bl variant.displacement) (by cases variant <;> decide +kernel) (t := t) (by
      change (g.writeReg64 .lr (g.pc + 4#64)).setPC (g.pc + variant.displacement) = _
      have next : g.pc + 4#64 = addr base 32 := by simp [g, State.setPC, addr, BitVec.add_assoc]
      rw [next, show g.pc = addr base 28 from rfl, linked])
  refine ⟨t, _, join sa (join sb (join sc (join sd (join se (join sf (join sg st)))))),
    ready, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [t, Reg.lr, regsPC, regsWrite]
  · simp [t, g, f, Reg.lr, regsPC, regsWrite]
  · simpa [t, g, f, e, Reg.lr, regsPC, regsMem, regsWrite] using reqD
  · simp [t, g, Reg.lr, regsPC, regsWrite]
  · intro r h₀ h₁ h₂ h₉ h₁₀ h₃₀
    simp [t, g, f, e, d, c, b, a, Reg.lr, regsPC, regsMem, regsWrite, h₀, h₁, h₂, h₉, h₁₀, h₃₀]

theorem fetched_caller : CallerExpected := by
  intro base target s ready pc memory linked
  refine fetched_caller_for .initial base target s ready pc memory ?_
  simpa [CallerLink.displacement, BitVec.sub_eq_add_neg] using linked

private theorem fetched_without_hooks (base : Word) (oldWords newWords : List (BitVec 32))
    {s t : Arm64.State} {events : List Event}
    (run : Fetched (Program.ofWords base oldWords) s events t) :
    Fetched (Program.ofWords base newWords) s events t := by
  induction run with
  | done => exact .done _
  | next running fetch step _ ih => exact .next running fetch step ih

theorem fetched_rebound_caller : ReboundCallerExpected := by
  intro base target s ready pc memory linked
  have newLink : addr base 28 + CallerLink.displacement .retirementRebound = target := by
    simpa [CallerLink.displacement, BitVec.sub_eq_add_neg] using linked
  obtain ⟨t, events, ran, post⟩ :=
    fetched_caller_for .retirementRebound base target s ready pc memory newLink
  exact ⟨t, events, fetched_without_hooks target _ _ ran, post⟩

end Quic.OnAck.ARM64.Portable
