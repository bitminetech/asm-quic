import Expected.QuicOnAckARM64Epilogue
import Proofs.QuicOnAckARM64Prologue
import Proofs.QuicOnAckARM64Caller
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


private theorem restore (p : Program) (s : Arm64.State) (a b : BitVec 5) (off : Word)
    (aligned : s.spAligned = true)
    (lo : s.mem.canRead (s.sp + off) 8 = true)
    (hi : s.mem.canRead (s.sp + off + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) s =
      ((s.writeReg64 (.gpr a) (s.mem.read64 (s.sp + off))).writeReg64 (.gpr b)
        (s.mem.read64 (s.sp + off + 8#64))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8#64) 8)
    then _ else _) = _
  rw [lo, hi]
  rfl

private theorem finalRestore (p : Program) (s : Arm64.State)
    (aligned : s.spAligned = true) (lo : s.mem.canRead s.sp 8 = true)
    (hi : s.mem.canRead (s.sp + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 128#64)) s =
      (((s.writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64 (.gpr 30#5)
        (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + 128#64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8)
    then _ else _) = _
  rw [lo, hi]
  rfl

private theorem returnAreaAligned (sp : Word) (aligned : sp &&& 15#64 = 0#64) :
    (sp + 48#64) &&& 15#64 = 0#64 := by
  have low := congrArg BitVec.toNat aligned
  rw [BitVec.toNat_and] at low
  change sp.toNat &&& (2 ^ 4 - 1) = 0 at low
  rw [Nat.and_two_pow_sub_one_eq_mod] at low
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (sp + 48#64).toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  change (sp.toNat + 48) % 2 ^ 64 % 16 = 0
  omega

theorem fetched_epilogue : EpilogueExpected := by
  intro base s ready pc stackAligned codeAt readAt
  let p := program base
  let f := returnArea s
  let a := (s.writeReg64 (.gpr 0#5) 0#64).setPC (addr base 0x308)
  let b := (a.writeReg64 .sp f).setPC (addr base 0x30c)
  let c := ((b.writeReg64 (.gpr 27#5) (s.mem.read64 (f + 80#64))).writeReg64
    (.gpr 28#5) (s.mem.read64 (f + 88#64))) |>.setPC (addr base 0x310)
  let d := ((c.writeReg64 (.gpr 25#5) (s.mem.read64 (f + 64#64))).writeReg64
    (.gpr 26#5) (s.mem.read64 (f + 72#64))) |>.setPC (addr base 0x314)
  let e := ((d.writeReg64 (.gpr 23#5) (s.mem.read64 (f + 48#64))).writeReg64
    (.gpr 24#5) (s.mem.read64 (f + 56#64))) |>.setPC (addr base 0x318)
  let g := ((e.writeReg64 (.gpr 21#5) (s.mem.read64 (f + 32#64))).writeReg64
    (.gpr 22#5) (s.mem.read64 (f + 40#64))) |>.setPC (addr base 0x31c)
  let h := ((g.writeReg64 (.gpr 19#5) (s.mem.read64 (f + 16#64))).writeReg64
    (.gpr 20#5) (s.mem.read64 (f + 24#64))) |>.setPC (addr base 0x320)
  let v := ((h.writeReg64 (.gpr 29#5) (s.mem.read64 (f))).writeReg64
    (.gpr 30#5) (s.mem.read64 (f + 8#64))).writeReg64 .sp (s.sp + 176#64) |>.setPC (addr base 0x324)
  let t := v.setPC (s.mem.read64 (f + 8#64))
  have fAligned : f &&& 15#64 = 0#64 := returnAreaAligned s.sp (by simpa [State.spAligned] using stackAligned)
  have sa := one (site := 0x304) ready pc (codeAt ⟨0, by decide⟩)
    (i := .moveWide .W64 .MOVZ (.gpr 0#5) 0 0) (by decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 0#5) 0#64).advancePC = _
      rw [nextPC (site := 0x304) (pc := show (s.writeReg64 (.gpr 0#5) 0#64).pc = _ from pc)])
  have sb := one (site := 0x308) (show a.status = .Running from ready) rfl (codeAt ⟨1, by decide⟩)
    (i := .addSubImm .W64 .ADD .sp .sp 48 false) (by decide +kernel) (t := b) (by
      change (a.writeReg64 .sp (AddWithCarry64 s.sp 48#64 false).1).advancePC = _
      rw [addWord, nextPC (site := 0x308) rfl]
      rfl)
  have sc := one (site := 0x30c) (show b.status = .Running from ready) rfl
    (codeAt ⟨2, by decide⟩) (i := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64))
    (by decide +kernel) (t := c) (by
      have stack : b.sp = f := rfl
      have high : f + 80#64 + 8#64 = f + 88#64 := by bv_omega
      have hi : b.mem.canRead (b.sp + 80#64 + 8#64) 8 = true := by
        rw [stack, high]
        exact readAt ⟨11, by decide⟩
      rw [restore p b 27#5 28#5 80#64 (by change (f &&& 15#64 == 0#64) = true; simp [fAligned])
        (readAt ⟨10, by decide⟩) hi, nextPC (site := 0x30c) rfl, stack, high]
      rfl)
  have sd := one (site := 0x310) (show c.status = .Running from ready) rfl
    (codeAt ⟨3, by decide⟩) (i := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64))
    (by decide +kernel) (t := d) (by
      have stack : c.sp = f := rfl
      have high : f + 64#64 + 8#64 = f + 72#64 := by bv_omega
      have hi : c.mem.canRead (c.sp + 64#64 + 8#64) 8 = true := by
        rw [stack, high]
        exact readAt ⟨9, by decide⟩
      rw [restore p c 25#5 26#5 64#64 (by change (f &&& 15#64 == 0#64) = true; simp [fAligned])
        (readAt ⟨8, by decide⟩) hi, nextPC (site := 0x310) rfl, stack, high]
      rfl)
  have se := one (site := 0x314) (show d.status = .Running from ready) rfl
    (codeAt ⟨4, by decide⟩) (i := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64))
    (by decide +kernel) (t := e) (by
      have stack : d.sp = f := rfl
      have high : f + 48#64 + 8#64 = f + 56#64 := by bv_omega
      have hi : d.mem.canRead (d.sp + 48#64 + 8#64) 8 = true := by
        rw [stack, high]
        exact readAt ⟨7, by decide⟩
      rw [restore p d 23#5 24#5 48#64 (by change (f &&& 15#64 == 0#64) = true; simp [fAligned])
        (readAt ⟨6, by decide⟩) hi, nextPC (site := 0x314) rfl, stack, high]
      rfl)
  have sg := one (site := 0x318) (show e.status = .Running from ready) rfl
    (codeAt ⟨5, by decide⟩) (i := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64))
    (by decide +kernel) (t := g) (by
      have stack : e.sp = f := rfl
      have high : f + 32#64 + 8#64 = f + 40#64 := by bv_omega
      have hi : e.mem.canRead (e.sp + 32#64 + 8#64) 8 = true := by
        rw [stack, high]
        exact readAt ⟨5, by decide⟩
      rw [restore p e 21#5 22#5 32#64 (by change (f &&& 15#64 == 0#64) = true; simp [fAligned])
        (readAt ⟨4, by decide⟩) hi, nextPC (site := 0x318) rfl, stack, high]
      rfl)
  have sh := one (site := 0x31c) (show g.status = .Running from ready) rfl
    (codeAt ⟨6, by decide⟩) (i := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64))
    (by decide +kernel) (t := h) (by
      have stack : g.sp = f := rfl
      have high : f + 16#64 + 8#64 = f + 24#64 := by bv_omega
      have hi : g.mem.canRead (g.sp + 16#64 + 8#64) 8 = true := by
        rw [stack, high]
        exact readAt ⟨3, by decide⟩
      rw [restore p g 19#5 20#5 16#64 (by change (f &&& 15#64 == 0#64) = true; simp [fAligned])
        (readAt ⟨2, by decide⟩) hi, nextPC (site := 0x31c) rfl, stack, high]
      rfl)
  have sv := one (site := 0x320) (show h.status = .Running from ready) rfl
    (codeAt ⟨7, by decide⟩) (i := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 128#64))
    (by decide +kernel) (t := v) (by
      have stack : h.sp = f := rfl
      rw [finalRestore p h (by change (f &&& 15#64 == 0#64) = true; simp [fAligned])
        (by simpa using readAt ⟨0, by decide⟩) (readAt ⟨1, by decide⟩), nextPC (site := 0x320) rfl, stack]
      have full : f + 128#64 = s.sp + 176#64 := by unfold f returnArea; bv_omega
      rw [full]
      rfl)
  have st := one (site := 0x324) (show v.status = .Running from ready) rfl (codeAt ⟨8, by decide⟩)
    (i := .ret (.gpr 30#5)) (by decide +kernel) (t := t) rfl
  refine ⟨t, _, appendFetched sa (appendFetched sb (appendFetched sc (appendFetched sd (appendFetched se
    (appendFetched sg (appendFetched sh (appendFetched sv st))))))),
    ready, rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
  · intro r lo hi
    have cases : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
        r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by
      have nats : r.toNat = 19 ∨ r.toNat = 20 ∨ r.toNat = 21 ∨ r.toNat = 22 ∨ r.toNat = 23 ∨ r.toNat = 24 ∨ r.toNat = 25 ∨ r.toNat = 26 ∨ r.toNat = 27 ∨ r.toNat = 28 ∨ r.toNat = 29 ∨ r.toNat = 30 := by omega
      rcases nats with n19 | n20 | n21 | n22 | n23 | n24 | n25 | n26 | n27 | n28 | n29 | n30
      · left; exact BitVec.eq_of_toNat_eq n19
      · right; left; exact BitVec.eq_of_toNat_eq n20
      · right; right; left; exact BitVec.eq_of_toNat_eq n21
      · right; right; right; left; exact BitVec.eq_of_toNat_eq n22
      · right; right; right; right; left; exact BitVec.eq_of_toNat_eq n23
      · right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq n24
      · right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq n25
      · right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq n26
      · right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq n27
      · right; right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq n28
      · right; right; right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq n29
      · right; right; right; right; right; right; right; right; right; right; right; exact BitVec.eq_of_toNat_eq n30
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | change reg t 29#5 = s.mem.read64 (f + 0#64)
        rw [BitVec.add_zero]
        rfl
  · intro r nonzero notSaved
    by_cases zr : r = 31#5
    · subst r; rfl
    · have different (x : BitVec 5) (lo : 19 ≤ x.toNat) (hi : x.toNat ≤ 30) : r ≠ x := by
        intro eq
        subst x
        omega
      simp only [t, v, h, g, e, d, c, b, a, readPC,
        show ∀ (u : Arm64.State) x, reg (u.writeReg64 .sp x) r = reg u r by
          intro u x; rfl,
        readWrite _ _ _ _ zr, nonzero, if_false,
        different 19#5 (by decide) (by decide), different 20#5 (by decide) (by decide),
        different 21#5 (by decide) (by decide), different 22#5 (by decide) (by decide),
        different 23#5 (by decide) (by decide), different 24#5 (by decide) (by decide),
        different 25#5 (by decide) (by decide), different 26#5 (by decide) (by decide),
        different 27#5 (by decide) (by decide), different 28#5 (by decide) (by decide),
        different 29#5 (by decide) (by decide), different 30#5 (by decide) (by decide)]

private theorem wordRoundtrip (m : Memory) (a x : Word) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem readOutsideStores (m : Memory) (stores : List (Word × Word)) (target : Word)
    (apart : ∀ w ∈ stores, ∀ k < 8, ∀ l < 8,
      target + BitVec.ofNat 64 k ≠ w.1 + BitVec.ofNat 64 l) :
    (stores.foldl (fun acc (a, v) => acc.write64 a v) m).read64 target = m.read64 target := by
  induction stores generalizing m with
  | nil => rfl
  | cons w tail ih =>
    rw [List.foldl_cons, ih _ (fun v inside => apart v (List.mem_cons_of_mem _ inside))]
    exact read64Outside m target w.1 w.2 (apart w (List.mem_cons_self ..))

private theorem wordSlotApart (base : Word) {a b : Nat} (smallA : a < 12) (smallB : b < 12) (ne : a ≠ b)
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

private def savedReg (slot : Nat) : BitVec 5 := BitVec.ofNat 5 (if slot < 2 then slot + 29 else slot + 17)

private theorem wordsWritten (s : Arm64.State) :
    prologueStores s =
      (List.range 12).map (fun i => (saveArea s + BitVec.ofNat 64 (8 * i), reg s (savedReg i))) := by
  simp [prologueStores, savedReg, List.range_succ, List.map_append, BitVec.add_zero]

theorem readSaved (s : Arm64.State) (slot : Nat) (valid : slot < 12) :
    (prologueMem s 8).read64 (saveArea s + BitVec.ofNat 64 (8 * slot)) = reg s (savedReg slot) := by
  let rows := (List.range 12).map (fun i => (saveArea s + BitVec.ofNat 64 (8 * i), reg s (savedReg i)))
  have prologue : prologueMem s 8 = rows.foldl (fun m (a, v) => m.write64 a v) s.mem := by
    unfold prologueMem
    rw [wordsWritten]
    rfl
  have cell : ∀ (i : Nat) (hi : i < rows.length), rows[i] =
      (saveArea s + BitVec.ofNat 64 (8 * i), reg s (savedReg i)) := by
    intro i hi
    simp [rows]
  have length : rows.length = 12 := by simp [rows]
  have bound : slot < rows.length := by omega
  have split : rows = rows.take slot ++ rows[slot] :: rows.drop (slot + 1) := by
    conv => lhs; rw [← List.take_append_drop slot rows]
    rw [List.drop_eq_getElem_cons bound]
  rw [prologue, split, List.foldl_append, List.foldl_cons, cell slot bound]
  rw [readOutsideStores]
  · exact wordRoundtrip _ _ _
  · intro pair inside k hk l hl
    obtain ⟨index, hindex, item⟩ := List.getElem_of_mem inside
    have check : slot + 1 + index < rows.length := by
      simp only [List.length_drop] at hindex
      omega
    simp only [List.getElem_drop, cell _ check] at item
    rw [← item]
    exact wordSlotApart _ valid (by omega : slot + 1 + index < 12) (by omega) k hk l hl

theorem savedReg_restored (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 30) :
    restoredSlot r < 12 ∧ savedReg (restoredSlot r) = r := by
  rcases eq29 : r == 29#5 with _ | _
  · have not29 : r ≠ 29#5 := by simpa using eq29
    rcases eq30 : r == 30#5 with _ | _
    · have not30 : r ≠ 30#5 := by simpa using eq30
      have range : r.toNat ≤ 28 := by
        have h29 : r.toNat ≠ 29 := fun eq => not29 (BitVec.eq_of_toNat_eq eq)
        have h30 : r.toNat ≠ 30 := fun eq => not30 (BitVec.eq_of_toNat_eq eq)
        omega
      have restore : restoredSlot r = r.toNat - 17 := by simp [restoredSlot, not29, not30]
      rw [restore]
      refine ⟨by omega, BitVec.eq_of_toNat_eq ?_⟩
      simp only [savedReg, if_neg (by omega : ¬r.toNat - 17 < 2), BitVec.toNat_ofNat]
      omega
    · have is30 : r = 30#5 := by simpa using eq30
      subst r; decide
  · have is29 : r = 29#5 := by simpa using eq29
    subst r; decide

theorem fetched_zero_count : ZeroCountExpected := by
  intro base s ready pc grants image readRequest zero readFrame
  obtain ⟨a, setup, ran, aReady, aPC, aStack, aMem, _, _, _, _, aCount, _, aSteps⟩ :=
    fetched_loaded_entry base s ready pc grants (fun j => by
      have ident : 4 * (8 + j.val) = 0x20 + 4 * j.val := by omega
      simpa only [ident] using image ⟨8 + j.val, by omega⟩) readRequest
  have aZero : reg a 22#5 = 0#64 := aCount.trans zero
  obtain ⟨b, dispatch, branch, bReady, bPC, bMem, bStack, _, _, bSteps⟩ :=
    fetched_range_gate base a aReady aPC
      (by rw [aMem]; exact image ⟨13, by decide⟩)
      (by rw [aMem]; exact image ⟨14, by decide⟩)
  have returnPC : b.pc = addr base 0x304 := by simpa [aZero] using bPC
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
    fetched_epilogue base b bReady returnPC bAligned
      (fun i => by
        rw [savedMem]
        have ident : 4 * (193 + i.val) = 0x304 + 4 * i.val := by omega
        simpa only [ident] using image ⟨193 + i.val, by omega⟩)
      (by rwa [savedMem, area])
  refine ⟨t, _, appendFetched ran (appendFetched branch ret), retReady, ?_, ?_, doneMem.trans savedMem,
    status, ?_, by simp [aSteps, bSteps, cSteps]⟩
  · rw [donePC, savedMem, area]
    exact readSaved s 1 (by decide)
  · rw [doneSP, sp]
    bv_omega
  · intro r lo hi
    obtain ⟨valid, original⟩ := savedReg_restored r lo hi
    rw [saved r lo hi, savedMem, area, readSaved s _ valid, original]

end Quic.OnAck.ARM64.Portable
