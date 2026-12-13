import Proofs.QuicDerSigGetX86_64Memory

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero region)
open Quic.DerIntGet.X86_64 (ByteFrame atPC reg write cmp branch store byteWord compareBelow
  compareAbove compareExpectedTag)
open Quic.Put24.Contract (Load)

def savedArgs (p : Public) (m : Mem) : Mem :=
  let f := frameAddress p
  ((m.writeSize .q (address f 40) p.input).writeSize .q (address f 48) p.found).writeSize
    .q (address f 56) p.signature

theorem readSavedFound (p : Public) (m : Mem) :
    (savedArgs p m).readSize .q (address (frameAddress p) 48) = p.found := by
  unfold savedArgs
  rw [readOtherWord _ _ _ (by decide) (by decide) (by decide)]
  exact Quic.DerIntGet.X86_64.readWordWrite _ _ _

theorem readSavedInput (p : Public) (m : Mem) :
    (savedArgs p m).readSize .q (address (frameAddress p) 40) = p.input := by
  unfold savedArgs
  rw [readOtherWord _ _ _ (by decide) (by decide) (by decide),
    readOtherWord _ _ _ (by decide) (by decide) (by decide)]
  exact Quic.DerIntGet.X86_64.readWordWrite _ _ _

theorem readSavedSignature (p : Public) (m : Mem) :
    (savedArgs p m).readSize .q (address (frameAddress p) 56) = p.signature := by
  exact Quic.DerIntGet.X86_64.readWordWrite _ _ _

def saveTrace (p : Public) : List Access :=
  [⟨address p.entry 26, none, some (address (frameAddress p) 40, 8)⟩,
   ⟨address p.entry 31, none, some (address (frameAddress p) 48, 8)⟩,
   ⟨address p.entry 36, none, some (address (frameAddress p) 56, 8)⟩,
   ⟨address p.entry 41, some (p.bounds, 8), none⟩]

structure HeaderState (p : Public) (s : Cpu) (original : Mem) : Prop where
  mem : s.mem = savedArgs p original
  rsp : s.regs.rsp = frameAddress p
  input : s.regs.rdi = p.input
  signature : s.regs.rcx = p.signature
  count : s.regs.r8.toNat = p.count
  live : s.ms = none

theorem saveArgs {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (enough : let p := key (os := os) l g.cpu; 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (capacityTrace p ++ saveTrace p) g.cpu t ∧
      t.rip = address p.entry 44 ∧ HeaderState p t g.cpu.mem ∧
      ByteFrame p.stackWritable.Contains g.cpu.mem t.mem ∧ Frame g.cpu t := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  obtain ⟨s, headRun, route, m, sp, live, frame, atInput, atBounds, atFound, atSignature⟩ :=
    capacityPrefix h
  have good : ¬ (p.foundCapacity < 8 ∨ p.signatureCapacity < 64) := by
    change 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity at enough
    omega
  have pc : s.rip = address b 26 := by
    change s.rip = address b (capacitySite p) at route
    simpa only [capacitySite, if_neg good] using route
  let s0 := scalar b s 5
  let s1 := scalar b s0 6
  let s2 := scalar b s1 7
  let t := scalar b s2 8
  let f := frameAddress p
  let m0 := g.cpu.mem.writeSize .q (address f 40) p.input
  let m1 := m0.writeSize .q (address f 48) p.found
  let m2 := m1.writeSize .q (address f 56) p.signature
  have stack : s.regs.rsp = f := sp
  have mem0 : s0.mem = m0 := by
    change s.mem.writeSize .q (s.regs.rsp + 40#64) (s.regs.rdi &&& BitVec.allOnes 64) = m0
    rw [BitVec.and_allOnes, m, stack, atInput]
    rfl
  have mem1 : s1.mem = m1 := by
    change s0.mem.writeSize .q (s.regs.rsp + 48#64) (s.regs.rdx &&& BitVec.allOnes 64) = m1
    rw [BitVec.and_allOnes, mem0, stack, atFound]
    rfl
  have mem2 : s2.mem = m2 := by
    change s1.mem.writeSize .q (s.regs.rsp + 56#64) (s.regs.rcx &&& BitVec.allOnes 64) = m2
    rw [BitVec.and_allOnes, mem1, stack, atSignature]
    rfl
  have a0 := stackWrite h.geometry (i := 40) (by decide) g.cpu.mem p.input
  have a1 := a0.trans (stackWrite h.geometry (i := 48) (by decide) m0 p.found)
  have a2 := a1.trans (stackWrite h.geometry (i := 56) (by decide) m1 p.signature)
  have localized {a : Mem} (h : ByteFrame p.stackWritable.Contains g.cpu.mem a) :
      ByteFrame (LocalWrites p g.extents) g.cpu.mem a := h.mono (fun _ => Or.inl)
  have ready : BlockReady b [5,6,7,8] s :=
    ⟨by decide, pc, m.symm ▸ h.image, by intro impossible; contradiction,
      by decide, rfl, mem0.symm ▸ wrapperImageOfFrame h (localized a0), by intro impossible; contradiction,
      by decide, rfl, mem1.symm ▸ wrapperImageOfFrame h (localized a1), by intro impossible; contradiction,
      by decide, rfl, mem2.symm ▸ wrapperImageOfFrame h (localized a2), by intro impossible; contradiction, trivial⟩
  have code := codeCanonical h
  obtain ⟨tail, laterFrame, laterLive⟩ := blockExec (integer := integerActual l) ready live code.1 code.2
  have event : blockTrace b [5,6,7,8] s = saveTrace p := by
    change [Access.mk s.rip none (some (({base := some .rsp, disp := 40} : Ea).addr s _, 8)),
      ⟨address b 31, none, some (({base := some .rsp, disp := 48} : Ea).addr s0 _, 8)⟩,
      ⟨address b 36, none, some (({base := some .rsp, disp := 56} : Ea).addr s1 _, 8)⟩,
      ⟨address b 41, some (({base := some .rsi} : Ea).addr s2 _, 8), none⟩] = _
    simp [saveTrace, s0, s1, s2, scalar, atPC, store, pc, Ea.addr, Ea.offset, Regs.get,
      Scale.toVal, stack, atBounds, address, p, key, b, f]
  rw [event] at tail
  have sameCount : s2.mem.readSize .q s.regs.rsi = g.cpu.mem.readSize .q p.bounds := by
    have captured := readCallerBounds h.geometry (localized (show ByteFrame p.stackWritable.Contains
      g.cpu.mem s2.mem from mem2.symm ▸ a2)) (i := 0) (by decide)
    rw [address_zero] at captured
    exact (congrArg (s2.mem.readSize .q) atBounds).trans captured
  have result : HeaderState p t g.cpu.mem := by
    refine ⟨mem2, ?_, ?_, ?_, ?_, laterLive⟩
    · exact stack
    · exact atInput
    · exact atSignature
    · change (s2.mem.readSize .q s.regs.rsi).toNat = _
      rw [sameCount]
      rfl
  exact ⟨t, append headRun tail, rfl, result, mem2.symm ▸ a2, frame.trans laterFrame⟩

def countTrace (p : Public) : List Access :=
  [⟨address p.entry 44, none, none⟩, ⟨address p.entry 48, none, none⟩] ++
  if p.count < 8 then [] else [⟨address p.entry 54, none, none⟩, ⟨address p.entry 58, none, none⟩]

theorem countGate {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) {s : Cpu}
    (state : HeaderState (key (os := os) l g.cpu) s g.cpu.mem)
    (pc : s.rip = address l.actualEntry 44)
    (img : HasImage l.actualEntry s.mem) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (countTrace p) s t ∧
      t.rip = address p.entry (if p.count < 8 ∨ 72 < p.count then 193 else 64) ∧
      HeaderState p t g.cpu.mem ∧ Frame s t := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let a := scalar b s 9
  let c := scalar b a 10
  let d := scalar b c 11
  let t := scalar b d 12
  have count : s.regs.r8.toNat = p.count := state.count
  have branch1 : Cc.b.eval a.flags = decide (p.count < 8) := by
    change Cc.b.eval (Flags.sub .q s.regs.r8 8 s.flags) = _
    rw [compareBelow]
    simp [count]
  have cValue : c = atPC b (if p.count < 8 then 193 else 54) a := by
    unfold c scalar branch
    rw [branch1]
    by_cases short : p.count < 8 <;> simp [short]
  have dValue : d = atPC b 58 (cmp (atPC b (if p.count < 8 then 193 else 54) a) .q s.regs.r8 72) := by
    unfold d
    rw [cValue]
    rfl
  have branch2 : Cc.a.eval d.flags = decide (72 < p.count) := by
    rw [dValue]
    change Cc.a.eval (Flags.sub .q s.regs.r8 72 _) = _
    rw [compareAbove]
    simp [count]
  have tValue : t = atPC b (if 72 < p.count then 193 else 64) d := by
    unfold t scalar branch
    rw [branch2]
    by_cases long : 72 < p.count <;> simp [long]
  have headReady : BlockReady b [9,10] s :=
    ⟨by decide, pc, img, by intro impossible; contradiction,
      by decide, rfl, img, by intro impossible; contradiction, trivial⟩
  have code := codeCanonical h
  obtain ⟨headRun, headFrame, headLive⟩ := blockExec (integer := integerActual l) headReady state.live code.1 code.2
  have trace : blockTrace b [9,10] s =
      [⟨address p.entry 44, none, none⟩, ⟨address p.entry 48, none, none⟩] := by
    change [Access.mk s.rip none none, ⟨address b 48, none, none⟩] = _
    rw [pc]
    rfl
  rw [trace] at headRun
  have saved : HeaderState p c g.cpu.mem := by
    rw [cValue]
    exact ⟨state.mem, state.rsp, state.input, state.signature, state.count, state.live⟩
  by_cases short : p.count < 8
  · have dst : c.rip = address p.entry (if p.count < 8 ∨ 72 < p.count then 193 else 64) := by
      rw [cValue, if_pos short, if_pos (Or.inl short)]
      rfl
    refine ⟨c, ?_, dst, saved, headFrame⟩
    change Executes b (integerActual l) (countTrace p) s c
    simpa only [countTrace, if_pos short, List.append_nil] using headRun
  · have at54 : c.rip = address b 54 := by rw [cValue, if_neg short]; rfl
    have cMem : c.mem = s.mem := by rw [cValue]; rfl
    have tailReady : BlockReady b [11,12] c :=
      ⟨by decide, at54, cMem.symm ▸ img, by intro impossible; contradiction,
        by decide, rfl, cMem.symm ▸ img, by intro impossible; contradiction, trivial⟩
    have cLive : c.ms = none := headLive
    obtain ⟨tail, restFrame, _⟩ := blockExec (integer := integerActual l) tailReady cLive code.1 code.2
    have more : blockTrace b [11,12] c =
        [⟨address p.entry 54, none, none⟩, ⟨address p.entry 58, none, none⟩] := by
      change [Access.mk c.rip none none, ⟨address b 58, none, none⟩] = _
      rw [at54]
      rfl
    rw [more] at tail
    have dst : t.rip = address p.entry (if p.count < 8 ∨ 72 < p.count then 193 else 64) := by
      simp only [tValue, or_iff_right short]
      rfl
    have same : HeaderState p t g.cpu.mem := by
      rw [tValue, dValue]
      exact ⟨state.mem, state.rsp, state.input, state.signature, state.count, state.live⟩
    refine ⟨t, ?_, dst, same, headFrame.trans restFrame⟩
    change Executes b (integerActual l) (countTrace p) s t
    simpa only [countTrace, if_neg short] using append headRun tail

abbrev sequencePassed (p : Public) : Prop :=
  (p.bytes[0]?.getD 0).toBitVec.toNat = 48 ∧
    (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2

def tagTrace (p : Public) : List Access :=
  [⟨address p.entry 64, some (p.input, 1), none⟩, ⟨address p.entry 67, none, none⟩]

def lengthTrace (p : Public) : List Access :=
  [⟨address p.entry 69, some (address p.input 1, 1), none⟩, ⟨address p.entry 73, none, none⟩,
   ⟨address p.entry 77, none, none⟩, ⟨address p.entry 80, none, none⟩]

private theorem byteNat (octet : BitVec 8) : (octet.setWidth 64).toNat = octet.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := octet.isLt
  omega

private theorem compareTag (octet : BitVec 8) (f : Flags) :
    Cc.ne.eval (Flags.sub .b (octet.setWidth 64) 48 f) = decide (octet.toNat ≠ 48) := by
  apply Bool.eq_iff_iff.mpr
  have modByte (n : Nat) : n &&& 255 = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc,
    Size.mask, ← BitVec.toNat_inj, byteNat, BitVec.toNat_and, modByte]
  have := octet.isLt
  omega

theorem sequenceGate {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) {s : Cpu}
    (state : HeaderState (key (os := os) l g.cpu) s g.cpu.mem) (pc : s.rip = address l.actualEntry 64)
    (minCount : 8 ≤ (key (os := os) l g.cpu).count)
    (maxCount : (key (os := os) l g.cpu).count ≤ 72)
    (frame : ByteFrame (key (os := os) l g.cpu).stackWritable.Contains g.cpu.mem s.mem) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l)
      (tagTrace p ++ (if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 then lengthTrace p else [])) s t ∧
      t.rip = address p.entry (if sequencePassed p then 82 else 193) ∧
      HeaderState p t g.cpu.mem ∧ Frame s t := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let a := scalar b s 13
  let c := scalar b a 14
  let d := scalar b c 15
  let e := scalar b d 16
  let f := scalar b e 17
  let t := scalar b f 18
  let tagOk := (p.bytes[0]?.getD 0).toBitVec.toNat = 48
  let lenOk := (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2
  have input : s.regs.rdi = p.input := state.input
  have localized := frame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl)
  have read (j : Nat) (hj : j < p.count) :
      s.mem.read (address p.input j) = (p.bytes[j]?.getD 0).toBitVec := by
    rw [readInputByte h.geometry localized (Nat.lt_of_lt_of_le hj h.geometry.declared.1)]
    have jbytes : j < p.bytes.length := by rwa [h.geometry.captured]
    rw [List.getElem?_eq_getElem jbytes, Option.getD_some]
    exact congrArg UInt8.toBitVec (Quic.DerIntGet.slice_get g.cpu.mem.read p.input p.count j hj).symm
  have routeTag : Cc.ne.eval a.flags = decide (¬ tagOk) := by
    change Cc.ne.eval (Flags.sub .b ((s.mem.read (address s.regs.rdi 0)).setWidth 64) 48 s.flags) = _
    rw [input, read 0 (Nat.lt_of_lt_of_le (by decide) minCount)]
    exact compareTag _ _
  have cValue : c = atPC b (if tagOk then 69 else 193) a := by
    unfold c scalar branch
    rw [routeTag]
    by_cases good : tagOk <;> simp [good]
  have cMem : c.mem = s.mem := by rw [cValue]; rfl
  have cHeader : HeaderState p c g.cpu.mem := by
    rw [cValue]
    exact ⟨state.mem, state.rsp, state.input, state.signature, state.count, state.live⟩
  have img := wrapperImageOfFrame h localized
  have headReady : BlockReady b [13,14] s :=
    ⟨by decide, pc, img, by intro impossible; contradiction,
      by decide, rfl, img, by intro impossible; contradiction, trivial⟩
  have code := codeCanonical h
  obtain ⟨headRun, headFrame, _⟩ := blockExec (integer := integerActual l) headReady state.live code.1 code.2
  have trace : blockTrace b [13,14] s = tagTrace p := by
    change [Access.mk s.rip (some (({base := some .rdi} : Ea).addr s _, 1)) none,
      ⟨address b 67, none, none⟩] = _
    simp [tagTrace, Ea.addr, Ea.offset, Regs.get, Scale.toVal, pc, input, p, key, b]
  rw [trace] at headRun
  change ∃ t, Executes b (integerActual l) (tagTrace p ++ if tagOk then lengthTrace p else []) s t ∧
    t.rip = address p.entry (if tagOk ∧ lenOk then 82 else 193) ∧ HeaderState p t g.cpu.mem ∧ Frame s t
  by_cases tag : tagOk
  · have at69 : c.rip = address b 69 := by rw [cValue, if_pos tag]; rfl
    have tailReady : BlockReady b [15,16,17,18] c :=
      ⟨by decide, at69, cMem.symm ▸ img, by intro impossible; contradiction,
        by decide, rfl, cMem.symm ▸ img, by intro impossible; contradiction,
        by decide, rfl, cMem.symm ▸ img, by intro impossible; contradiction,
        by decide, rfl, cMem.symm ▸ img, by intro impossible; contradiction, trivial⟩
    obtain ⟨tail, laterFrame, _⟩ :=
      blockExec (integer := integerActual l) tailReady cHeader.live code.1 code.2
    have tailTrace : blockTrace b [15,16,17,18] c = lengthTrace p := by
      change [Access.mk c.rip (some (({base := some .rdi, disp := 1} : Ea).addr c _, 1)) none,
        ⟨address b 73, none, none⟩, ⟨address b 77, none, none⟩, ⟨address b 80, none, none⟩] = _
      have cInput : c.regs.rdi = p.input := cHeader.input
      simp [lengthTrace, Ea.addr, Ea.offset, Regs.get, Scale.toVal, at69, cInput, p, key, address, b]
    rw [tailTrace] at tail
    have len : e.regs.r9.toNat = p.count - 2 := by
      change (c.regs.r8 - 2#64).toNat = p.count - 2
      have count : c.regs.r8.toNat = p.count := cHeader.count
      rw [BitVec.toNat_sub, count]
      change (2^64 - 2 + p.count) % 2^64 = _
      have eq : 2^64 - 2 + p.count = 2^64 + (p.count - 2) := by
        change 8 ≤ p.count at minCount
        omega
      rw [eq, Nat.add_mod, Nat.mod_self, Nat.zero_add]
      have fit : p.count - 2 < 2^64 := by change p.count ≤ 72 at maxCount; omega
      rw [Nat.mod_mod, Nat.mod_eq_of_lt fit]
    have first : d.regs.rax.toNat = (p.bytes[1]?.getD 0).toBitVec.toNat := by
      change ((c.mem.read (address c.regs.rdi 1)).setWidth 64).toNat = _
      rw [byteNat, cMem, cHeader.input]
      exact congrArg BitVec.toNat (read 1 (Nat.lt_of_lt_of_le (by decide) minCount))
    have routeLen : Cc.ne.eval f.flags = decide (¬ lenOk) := by
      change Cc.ne.eval (Flags.sub .q d.regs.rax e.regs.r9 _) = _
      rw [compareExpectedTag, first, len]
    have tValue : t = atPC b (if lenOk then 82 else 193) f := by
      unfold t scalar branch
      rw [routeLen]
      by_cases ok : lenOk <;> simp [ok]
    have final : HeaderState p t g.cpu.mem := by
      rw [tValue]
      exact ⟨cHeader.mem, cHeader.rsp, cHeader.input, cHeader.signature, cHeader.count, cHeader.live⟩
    refine ⟨t, ?_, ?_, final, headFrame.trans laterFrame⟩
    · simpa only [if_pos tag] using append headRun tail
    · simp only [tValue, tag, true_and]
      rfl
  · refine ⟨c, ?_, ?_, cHeader, headFrame⟩
    · simpa only [if_neg tag, List.append_nil] using headRun
    · simp only [cValue, tag, false_and, if_false]
      rfl

def headerTrace (p : Public) : List Access :=
  (capacityTrace p ++ saveTrace p) ++ countTrace p ++
    if p.count < 8 ∨ 72 < p.count then []
    else tagTrace p ++ if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 then lengthTrace p else []

theorem validCapacityHeader {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (enough : let p := key (os := os) l g.cpu; 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity) :
    let p := key (os := os) l g.cpu
    ∃ t, Executes l.actualEntry (integerActual l) (headerTrace p) g.cpu t ∧
      t.rip = address p.entry
        (if p.count < 8 ∨ 72 < p.count then 193 else if sequencePassed p then 82 else 193) ∧
      HeaderState p t g.cpu.mem ∧ ByteFrame p.stackWritable.Contains g.cpu.mem t.mem ∧ Frame g.cpu t := by
  let p := key (os := os) l g.cpu
  obtain ⟨s, headRun, pc, saved, scope, abi⟩ := saveArgs h enough
  have img := wrapperImageOfFrame h (scope.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  obtain ⟨t, countRun, route, counted, countedABI⟩ := countGate h saved pc img
  have same : t.mem = s.mem := counted.mem.trans saved.mem.symm
  have scopes : ByteFrame p.stackWritable.Contains g.cpu.mem t.mem := same.symm ▸ scope
  change t.rip = address p.entry (if p.count < 8 ∨ 72 < p.count then 193 else 64) at route
  by_cases bad : p.count < 8 ∨ 72 < p.count
  · refine ⟨t, ?_, ?_, counted, scopes, abi.trans countedABI⟩
    · change Executes l.actualEntry (integerActual l) (headerTrace p) g.cpu t
      simpa only [headerTrace, if_pos bad, List.append_nil] using append headRun countRun
    · change t.rip = address p.entry
        (if p.count < 8 ∨ 72 < p.count then 193 else if sequencePassed p then 82 else 193)
      simpa only [if_pos bad] using route
  · have atTag : t.rip = address l.actualEntry 64 := by simpa only [if_neg bad] using route
    have lo : 8 ≤ p.count := Nat.le_of_not_gt (fun a => bad (Or.inl a))
    have hi : p.count ≤ 72 := Nat.le_of_not_gt (fun a => bad (Or.inr a))
    obtain ⟨u, exec, dest, finished, finishABI⟩ := sequenceGate h counted atTag lo hi scopes
    have memory : u.mem = t.mem := finished.mem.trans counted.mem.symm
    refine ⟨u, ?_, ?_, finished, memory.symm ▸ scopes, abi.trans (countedABI.trans finishABI)⟩
    · change Executes l.actualEntry (integerActual l) (headerTrace p) g.cpu u
      simpa only [headerTrace, if_neg bad, List.append_assoc] using append headRun (append countRun exec)
    · change u.rip = address p.entry
        (if p.count < 8 ∨ 72 < p.count then 193 else if sequencePassed p then 82 else 193)
      simpa only [if_neg bad] using dest

end Quic.DerSigGet.X86_64
