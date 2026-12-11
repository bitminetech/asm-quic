import Expected.QuicOnAckARM64Prologue
import Proofs.QuicOnAckARM64Portable
import Std.Tactic.BVDecide

namespace Quic.OnAck.ARM64.Portable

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
  simp [State.advancePC, State.setPC, addr, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readPC (s : Arm64.State) (pc : Word) (r : BitVec 5) :
    reg (s.setPC pc) r = reg s r := rfl

private theorem readWrite (s : Arm64.State) (r dst : BitVec 5) (x : Word) (normal : r ≠ 31#5) :
    reg (s.writeReg64 (.gpr dst) x) r = if r = dst then x else reg s r := by
  unfold reg
  simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, normal]
  by_cases h : r = dst
  · subst dst
    simp [normal]
  · by_cases dstZero : dst = 31#5 <;> simp_all

private theorem addWord (x y : Word) : (AddWithCarry64 x y false).1 = x + y := by
  change (0#65 + (y.setWidth 65 + x.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

private theorem subWord (x y : Word) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  bv_omega


private theorem save (p : Program) (s : Arm64.State) (a b : BitVec 5) (off : Word)
    (aligned : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    p.evalInst (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (reg s a)).write64
        (s.sp + off + 8#64) (reg s b))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8#64) 8)
    then _ else _) = _
  rw [lo, hi]
  rfl

private theorem startSave (p : Program) (s : Arm64.State)
    (aligned : s.spAligned = true)
    (lo : s.mem.canWrite (saveArea s) 8 = true)
    (hi : s.mem.canWrite (saveArea s + 8#64) 8 = true) :
    p.evalInst (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-128#64))) s =
      ((s.setMem (prologueMem s 1)).writeReg64 .sp (saveArea s)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-128#64)) 8 && s.mem.canWrite (s.sp + (-128#64) + 8#64) 8)
    then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, show s.sp - 128#64 = saveArea s from rfl, lo, hi]
  have place : s.readReg64 .sp + 18446744073709551488#64 = saveArea s := by
    change s.sp + _ = s.sp - 128#64
    bv_omega
  simp [prologueMem, prologueStores, storesBefore, reg, Memory.writeSized, place]

private theorem framePreservesAlignment (stack : Word) (aligned : stack &&& 15#64 = 0#64) :
    (stack - 128#64) &&& 15#64 = 0#64 := by
  have low := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and] at low
  change stack.toNat &&& (2 ^ 4 - 1) = 0 at low
  rw [Nat.and_two_pow_sub_one_eq_mod] at low
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (stack - 128#64).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub]
  have bound := stack.isLt
  change (2 ^ 64 - 128 + stack.toNat) % 2 ^ 64 % 16 = 0
  omega

theorem fetched_prologue : PrologueExpected := by
  intro base s ready pc grants
  let p := program base
  let f := saveArea s
  let a := ((s.setMem (prologueMem s 1)).writeReg64 .sp f).setPC (addr base 4)
  let b := (a.writeReg64 (.gpr 29#5) f).setPC (addr base 8)
  let c := (b.setMem (prologueMem s 3)).setPC (addr base 12)
  let d := (c.setMem (prologueMem s 4)).setPC (addr base 16)
  let e := (d.setMem (prologueMem s 5)).setPC (addr base 20)
  let g := (e.setMem (prologueMem s 6)).setPC (addr base 24)
  let h := (g.setMem (prologueMem s 7)).setPC (addr base 28)
  let t := (h.writeReg64 .sp (s.sp - 176#64)).setPC (addr base 32)
  have aligned : f &&& 15#64 = 0#64 :=
    framePreservesAlignment s.sp (by simpa [Arm64.State.spAligned] using grants.aligned)
  have writable (i : Fin 8) (valid : i.val = 0 ∨ 2 ≤ i.val ∧ i.val ≤ 6) :=
    grants.writable i valid
  have sa := one (site := 0) ready (by simpa [addr] using pc)
    (grants.image ⟨0, by decide⟩)
    (i := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-128#64)))
    (by decide +kernel) (t := a) (by
      obtain ⟨lo, hi⟩ := writable ⟨0, by decide⟩ (by decide)
      rw [startSave p s grants.aligned (by simpa [storesBefore] using lo)
        (by simpa [storesBefore] using hi),
        nextPC (site := 0) (pc := by simpa [addr] using pc)])
  have sb := one (site := 4) (show a.status = .Running from ready) rfl
    (grants.image ⟨1, by decide⟩) (i := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0 false)
    (by decide +kernel) (t := b) (by
      change (a.writeReg64 (.gpr 29#5) (AddWithCarry64 f 0 false).1).advancePC = _
      rw [addWord, show f + 0 = f from BitVec.add_zero f, nextPC (site := 4) rfl])
  have sc := one (site := 8) (show b.status = .Running from ready) rfl
    (by simpa only [b, a, prologueMem, storesBefore] using grants.image ⟨2, by decide⟩) (i := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64))
    (by decide +kernel) (t := c) (by
      obtain ⟨lo, hi⟩ := writable ⟨2, by decide⟩ (by decide)
      rw [save p b 19#5 20#5 16#64 (by change (f &&& 15#64 == 0#64) = true; simp [aligned])
        (show b.mem.canWrite (f + 16#64) 8 = true from lo)
        (show b.mem.canWrite (f + 16#64 + 8#64) 8 = true from hi), nextPC (site := 8) rfl]
      have stack : b.sp = f := rfl
      have high : f + 16#64 + 8#64 = f + 24#64 := by bv_omega
      rw [stack, high]
      rfl)
  have sd := one (site := 12) (show c.status = .Running from ready) rfl
    (grants.image ⟨3, by decide⟩) (i := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64))
    (by decide +kernel) (t := d) (by
      obtain ⟨lo, hi⟩ := writable ⟨3, by decide⟩ (by decide)
      rw [save p c 21#5 22#5 32#64 (by change (f &&& 15#64 == 0#64) = true; simp [aligned])
        (show c.mem.canWrite (f + 32#64) 8 = true from lo)
        (show c.mem.canWrite (f + 32#64 + 8#64) 8 = true from hi), nextPC (site := 12) rfl]
      have stack : c.sp = f := rfl
      have high : f + 32#64 + 8#64 = f + 40#64 := by bv_omega
      rw [stack, high]
      rfl)
  have se := one (site := 16) (show d.status = .Running from ready) rfl
    (grants.image ⟨4, by decide⟩) (i := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64))
    (by decide +kernel) (t := e) (by
      obtain ⟨lo, hi⟩ := writable ⟨4, by decide⟩ (by decide)
      rw [save p d 23#5 24#5 48#64 (by change (f &&& 15#64 == 0#64) = true; simp [aligned])
        (show d.mem.canWrite (f + 48#64) 8 = true from lo)
        (show d.mem.canWrite (f + 48#64 + 8#64) 8 = true from hi), nextPC (site := 16) rfl]
      have stack : d.sp = f := rfl
      have high : f + 48#64 + 8#64 = f + 56#64 := by bv_omega
      rw [stack, high]
      rfl)
  have sg := one (site := 20) (show e.status = .Running from ready) rfl
    (grants.image ⟨5, by decide⟩) (i := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64))
    (by decide +kernel) (t := g) (by
      obtain ⟨lo, hi⟩ := writable ⟨5, by decide⟩ (by decide)
      rw [save p e 25#5 26#5 64#64 (by change (f &&& 15#64 == 0#64) = true; simp [aligned])
        (show e.mem.canWrite (f + 64#64) 8 = true from lo)
        (show e.mem.canWrite (f + 64#64 + 8#64) 8 = true from hi), nextPC (site := 20) rfl]
      have stack : e.sp = f := rfl
      have high : f + 64#64 + 8#64 = f + 72#64 := by bv_omega
      rw [stack, high]
      rfl)
  have sh := one (site := 24) (show g.status = .Running from ready) rfl
    (grants.image ⟨6, by decide⟩) (i := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64))
    (by decide +kernel) (t := h) (by
      obtain ⟨lo, hi⟩ := writable ⟨6, by decide⟩ (by decide)
      rw [save p g 27#5 28#5 80#64 (by change (f &&& 15#64 == 0#64) = true; simp [aligned])
        (show g.mem.canWrite (f + 80#64) 8 = true from lo)
        (show g.mem.canWrite (f + 80#64 + 8#64) 8 = true from hi), nextPC (site := 24) rfl]
      have stack : g.sp = f := rfl
      have high : f + 80#64 + 8#64 = f + 88#64 := by bv_omega
      rw [stack, high]
      rfl)
  have st := one (site := 28) (show h.status = .Running from ready) rfl
    (grants.image ⟨7, by decide⟩) (i := .addSubImm .W64 .SUB .sp .sp 48 false)
    (by decide +kernel) (t := t) (by
      change (h.writeReg64 .sp (AddWithCarry64 f (~~~48#64) true).1).advancePC = _
      rw [subWord, nextPC (site := 28) rfl]
      have stack : f - 48#64 = s.sp - 176#64 := by unfold f saveArea; bv_omega
      rw [stack])
  refine ⟨t, _, appendFetched sa (appendFetched sb (appendFetched sc
    (appendFetched sd (appendFetched se (appendFetched sg (appendFetched sh st)))))),
    ready, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · simp [t, h, g, e, d, c, b, a, reg, State.readReg64, State.setPC, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, f]
  · intro r other
    simp [t, h, g, e, d, c, b, a, reg, State.readReg64, State.setPC, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, other]

theorem fetched_loaded_entry : LoadedEntryExpected := by
  intro base s ready pc grants image request
  obtain ⟨middle, prologueEvents, pre, running, cut, stack, memory, _, preserve, length⟩ :=
    fetched_prologue base s ready pc grants
  have a0 := preserve 0#5 (by decide)
  have a1 := preserve 1#5 (by decide)
  have a2 := preserve 2#5 (by decide)
  obtain ⟨t, suffix, run, alive, mem, sp, donePC, state, conn, space, ranges, count, delay, len⟩ :=
    fetched_entry_arguments base middle running cut
      (by rwa [memory]) (by rwa [memory, a1])
  refine ⟨t, prologueEvents ++ suffix, appendFetched pre run, alive, donePC, sp.trans stack, mem.trans memory,
    state.trans a0, ?_, ?_, ranges.trans a2, ?_, ?_, by simp [length, len]⟩
  · simpa only [a0, a1, memory] using conn
  · simpa only [a1, memory] using space
  · simpa only [a1, memory] using count
  · simpa only [a1, memory] using delay

theorem fetched_range_gate : RangeGateExpected := by
  intro base s ready pc moveCode branchCode
  let m := (s.writeReg64 (.gpr 25#5) 0#64).setPC (addr base 0x38)
  let t := m.setPC (addr base (if reg s 22#5 = 0#64 then 0x304 else 0x3c))
  have first := one ready pc moveCode (i := .moveWide .W64 .MOVZ (.gpr 25#5) 0 0)
    (by decide +kernel) (t := m) (by
      change (s.writeReg64 (.gpr 25#5) 0#64).advancePC = _
      rw [nextPC (site := 0x34) (pc := show (s.writeReg64 (.gpr 25#5) 0#64).pc = _ from pc)])
  have count : reg m 22#5 = reg s 22#5 := rfl
  have second := one (show m.status = .Running from ready) (show m.pc = addr base 0x38 from rfl)
    branchCode (i := .cbz .W64 false (.gpr 22#5) 716#64)
    (by decide +kernel) (t := t) (by
      change (if reg m 22#5 == 0#64 then m.setPC (m.pc + 716#64) else m.advancePC) = _
      rw [count, nextPC (site := 0x38) rfl]
      by_cases empty : reg s 22#5 = 0#64
      · have jump : m.pc + 716#64 = addr base 0x304 := by
          change addr base 0x38 + 716#64 = addr base 0x304
          simp [addr, BitVec.add_assoc]
        simp [empty, t, jump]
      · simp [empty, t])
  refine ⟨t, _, appendFetched first second, ready, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro r other
  by_cases zr : r = 31#5
  · subst r; rfl
  · simpa [t, m, readPC, other] using readWrite s r 25#5 0#64 zr

end Quic.OnAck.ARM64.Portable
