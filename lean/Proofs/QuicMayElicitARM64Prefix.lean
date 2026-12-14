import Expected.QuicMayElicitARM64Trace
import Expected.QuicMayElicitARM64Frame

namespace Quic.MayElicit.ARM64Frame

open Arm64
open Quic.RingFree.ARM64 (CountedSteps)
set_option maxHeartbeats 500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false

theorem decode_prefix : (words.take 7).map decode = insts.map some := by
  decide +kernel

private theorem samePerm8 (m : Memory) (p a : Word) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem samePerm64 (m : Memory) (p a x : Word) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, samePerm8]

theorem sameCanWrite (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n := by
  unfold Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, samePerm64, ih]

theorem stableWrite (m : Memory) (a : Word) (n : Nat) (slots : List (Word × Word)) :
    (slots.foldl (fun m (p, v) => m.write64 p v) m).canWrite a n = m.canWrite a n := by
  induction slots generalizing m with
  | nil => rfl
  | cons slot slots ih => simp only [List.foldl_cons, ih, sameCanWrite]

private theorem writes (base : Word) (s : State) (e : Prefix base s) (i : Fin 7) (n : Nat) :
    (memAt s n).canWrite (frameBase s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  unfold memAt
  rw [stableWrite]
  exact e.2.2.2.1 i

private def frame (s : State) : State := s.writeReg64 .sp (frameBase s)

private def framed (s : State) : State := (frame s).writeReg64 (.gpr 29) (frameBase s)

private def pcAt (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

private def atStep (base : Word) (s : State) : Nat → State
  | 0 => s
  | 1 => { frame s with mem := memAt s 2, pc := pcAt base 1 }
  | 2 => { framed s with mem := memAt s 2, pc := pcAt base 2 }
  | 3 => { framed s with mem := memAt s 4, pc := pcAt base 3 }
  | 4 => { framed s with mem := memAt s 6, pc := pcAt base 4 }
  | 5 => { framed s with mem := memAt s 7, pc := pcAt base 5 }
  | 6 => { (framed s).writeReg64 .x1 (frameBase s + 56) with mem := memAt s 7, pc := pcAt base 6 }
  | _ => { ((framed s).writeReg64 .x1 (frameBase s + 56)).writeReg64 .lr (pcAt base 7)
             with mem := memAt s 7, pc := base - 0x5c70 }

private theorem aligned (s : State) (h : s.spAligned = true) : (frame s).spAligned = true := by
  simp only [State.spAligned, frame, State.writeReg64, beq_iff_eq] at *
  have test (v : Word) : v &&& 15#64 = 0#64 ↔ v.toNat % 16 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_zero]
    change v.toNat &&& (2 ^ 4 - 1) = 0 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [test] at h ⊢
  unfold frameBase
  rw [BitVec.toNat_sub]
  have bounded := s.sp.isLt
  change (2^64 - 64 + s.sp.toNat) % 2^64 % 16 = 0
  omega

private theorem writePair (base : Word) (s : State) (lo hi : Reg) (off : Word)
    (align : s.spAligned = true)
    (wlo : s.mem.canWrite (s.sp + off) 8 = true)
    (whi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.stp .W64 lo hi (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 lo)).write64
        (s.sp + off + 8) (s.readReg64 hi))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [wlo, whi]
  rfl

private theorem eval0 {base : Word} {s : State} (e : Prefix base s) :
    (program base).evalInst insts[0]! (atStep base s 0) = atStep base s 1 := by
  have align := e.2.2.1
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have w0 := writes base s e ⟨0, by decide⟩ 0
  have w1 := writes base s e ⟨1, by decide⟩ 0
  simp only [memAt, List.take_zero, List.foldl_nil, show BitVec.ofNat 64 (8 * (⟨0, by decide⟩ : Fin 7).val) = 0#64 from rfl, BitVec.add_zero, frameBase] at w0
  change s.mem.canWrite (s.sp - 64#64 + 8) 8 = true at w1
  rw [BitVec.sub_eq_add_neg] at w0 w1
  change (if !(s.mem.canWrite (s.sp + -64#64) 8 && s.mem.canWrite (s.sp + -64#64 + 8) 8) then _ else _) = _
  change s.mem.canWrite (s.sp + (-64#64)) 8 = true at w0
  rw [w0, w1]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]
  have save : memAt s 2 = (s.mem.write64 (frameBase s) (reg s 29)).write64
      (frameBase s + 8) (reg s 30) := rfl
  change ((((s.setMem ((s.mem.write64 (s.sp + (-64#64)) (reg s 29)).write64
    (s.sp + (-64#64) + 8) (reg s 30))).writeReg64 .sp (s.sp + (-64#64))).advancePC)) = _
  change _ = { frame s with mem := memAt s 2, pc := base + 4 }
  change memAt s 2 = (s.mem.write64 (s.sp - 64#64) (reg s 29)).write64 (s.sp - 64#64 + 8) (reg s 30) at save
  rw [← BitVec.sub_eq_add_neg, ← save]
  simp only [State.advancePC, State.setPC, State.setMem, State.writeReg64, frame, frameBase, e.1]
  rfl

private theorem eval1 {base : Word} {s : State}  :
    (program base).evalInst insts[1]! (atStep base s 1) = atStep base s 2 := by
  change ((atStep base s 1).writeReg64 (.gpr 29) _).advancePC = _
  simp [atStep, frame, framed, frameBase, pcAt, State.advancePC, State.setPC, State.writeReg64, State.readReg64, State.readReg, BitVec.add_assoc]

private theorem eval2 {base : Word} {s : State} (e : Prefix base s) :
    (program base).evalInst insts[2]! (atStep base s 2) = atStep base s 3 := by
  have stackAlign := aligned s e.2.2.1
  change (program base).evalInst (.stp .W64 .x0 .x1 (.Offset .sp 16)) _ = _
  rw [writePair]
  · simp [atStep, frame, framed, frameBase, pcAt, reg, memAt, spills, State.advancePC, State.readReg64,
      State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  · exact stackAlign
  · exact writes base s e ⟨2, by decide⟩ 2
  · rw [BitVec.add_assoc, show (16 : Word) + 8 = 24 by decide]
    exact writes base s e ⟨3, by decide⟩ 2

private theorem eval3 {base : Word} {s : State} (e : Prefix base s) :
    (program base).evalInst insts[3]! (atStep base s 3) = atStep base s 4 := by
  have stackAlign := aligned s e.2.2.1
  change (program base).evalInst (.stp .W64 (.gpr 2) (.gpr 3) (.Offset .sp 32)) _ = _
  rw [writePair]
  · simp [atStep, frame, framed, frameBase, pcAt, reg, memAt, spills, State.advancePC, State.readReg64,
      State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  · exact stackAlign
  · exact writes base s e ⟨4, by decide⟩ 4
  · rw [BitVec.add_assoc, show (32 : Word) + 8 = 40 by decide]
    exact writes base s e ⟨5, by decide⟩ 4

private theorem eval4 {base : Word} {s : State} (e : Prefix base s) :
    (program base).evalInst insts[4]! (atStep base s 4) = atStep base s 5 := by
  have stackAlign := aligned s e.2.2.1
  change (if !(atStep base s 4).spAligned then _ else _) = _
  have h : (atStep base s 4).spAligned = true := stackAlign
  rw [h]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(memAt s 6).canWrite (frameBase s + 48) 8 then _ else _) = _
  have w : (memAt s 6).canWrite (frameBase s + 48) 8 = true :=
    writes base s e ⟨6, by decide⟩ 6
  rw [w]
  simp [atStep, frame, framed, frameBase, pcAt, reg, memAt, spills, State.advancePC, State.readReg64,
    State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, Memory.writeSized]

private theorem eval5 {base : Word} {s : State}  :
    (program base).evalInst insts[5]! (atStep base s 5) = atStep base s 6 := by
  change ((atStep base s 5).writeReg64 .x1 (AddWithCarry64 (frameBase s) 56 false).1).advancePC = _
  have add : (AddWithCarry64 (frameBase s) 56 false).1 = frameBase s + 56 := by
    change (0#65 + ((56#64).setWidth 65 + (frameBase s).setWidth 65)).setWidth 64 = _
    bv_omega
  rw [add]
  simp [atStep, pcAt, State.advancePC, State.setPC, State.writeReg64, BitVec.add_assoc]

private theorem eval6 {base : Word} {s : State}  :
    (program base).evalInst insts[6]! (atStep base s 6) = atStep base s 7 := by
  change (((atStep base s 6).writeReg64 .lr ((atStep base s 6).pc + 4)).setPC
    ((atStep base s 6).pc + (-0x5c88))) = _
  simp [atStep, pcAt, State.setPC, State.writeReg64, RegFile.write, BitVec.add_assoc,
    BitVec.sub_eq_add_neg, show 24#64 + 4#64 = 28#64 by decide,
    show 24#64 + (-0x5c88 : Word) = -0x5c70#64 by decide]

private theorem evalStep {base : Word} {s : State} (e : Prefix base s) (i : Nat) (hi : i < 7) :
    (program base).evalInst insts[i]! (atStep base s i) = atStep base s (i + 1) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eval0 e
  · exact eval1
  · exact eval2 e
  · exact eval3 e
  · exact eval4 e
  · exact eval5
  · exact eval6

private theorem fetchedStep {base : Word} {s : State} (e : Prefix base s)
    (i : Nat) (hi : i < 7) : Retired base insts[i]! (atStep base s i) (atStep base s (i + 1)) := by
  rw [← evalStep e i hi]
  have go {s : State} {i : Instr} (live : s.status = .Running)
      (read : (program base).fetchMem s.mem s.pc = some i) :
      Retired base i s ((program base).evalInst i s) := ⟨.exec live read, read⟩
  apply go
  · have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact e.2.1
  · have pc := e.1
    have image := e.2.2.2.2
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (program base).fetchMem s.mem s.pc = _
      rw [pc]
      simpa [memAt] using image ⟨0, by decide⟩ ⟨0, by decide⟩
    · exact image ⟨2, by decide⟩ ⟨1, by decide⟩
    · exact image ⟨2, by decide⟩ ⟨2, by decide⟩
    · exact image ⟨4, by decide⟩ ⟨3, by decide⟩
    · exact image ⟨6, by decide⟩ ⟨4, by decide⟩
    · exact image ⟨7, by decide⟩ ⟨5, by decide⟩
    · exact image ⟨7, by decide⟩ ⟨6, by decide⟩

theorem sameCanExec (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canExec a n = m.canExec a n := by
  unfold Memory.canExec
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, samePerm64, ih]

theorem sameRead32 (m : Memory) (p a x : Word)
    (apart : ∀ i j, i < 4 → j < 8 → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.write64 p x).read32 a = m.read32 a := by
  have each (i : Nat) (hi : i < 4) :
      (m.write64 p x).cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i) := by
    have zero : a + BitVec.ofNat 64 i ≠ p := by simpa using apart i 0 hi (by decide)
    simp [Memory.write64, Memory.write8, zero, apart i 1 hi (by decide),
      apart i 2 hi (by decide), apart i 3 hi (by decide), apart i 4 hi (by decide),
      apart i 5 hi (by decide), apart i 6 hi (by decide), apart i 7 hi (by decide)]
  simp only [Memory.read32, Memory.read8, BitVec.add_zero]
  rw [show (m.write64 p x).cells a = m.cells a by simpa using each 0 (by decide)]
  rw [show (m.write64 p x).cells (a + 1#64) = m.cells (a + 1#64) from each 1 (by decide),
      show (m.write64 p x).cells (a + 2#64) = m.cells (a + 2#64) from each 2 (by decide),
      show (m.write64 p x).cells (a + 3#64) = m.cells (a + 3#64) from each 3 (by decide)]


theorem stableRead32 (m : Memory) (a : Word) (slots : List (Word × Word))
    (apart : ∀ w ∈ slots, ∀ i j, i < 4 → j < 8 →
      a + BitVec.ofNat 64 i ≠ w.1 + BitVec.ofNat 64 j) :
    let t := slots.foldl (fun m (p, v) => m.write64 p v) m
    t.read32 a = m.read32 a ∧ t.canExec a 4 = m.canExec a 4 := by
  induction slots generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons w slots ih =>
    have tail := ih (m.write64 w.1 w.2) (fun v hv => apart v (by simp [hv]))
    exact ⟨tail.1.trans (sameRead32 _ _ _ _ (apart w (by simp))),
      tail.2.trans (sameCanExec _ _ _ _ _)⟩

theorem spillOffset (s : State) (w : Word × Word) (member : w ∈ spills s) :
    ∃ k : Nat, k ≤ 48 ∧ w.1 = frameBase s + BitVec.ofNat 64 k := by
  simp only [spills, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨16, by decide, rfl⟩
  · exact ⟨24, by decide, rfl⟩
  · exact ⟨32, by decide, rfl⟩
  · exact ⟨40, by decide, rfl⟩
  · exact ⟨48, by decide, rfl⟩

private theorem prepare {base : Word} {s : State} (e : Entry base s) : Prefix base s := by
  refine ⟨e.pc, e.running, e.aligned, e.writable, ?_⟩
  intro n i
  obtain ⟨align, exec, image⟩ := e.image i
  have stable := stableRead32 s.mem (base + BitVec.ofNat 64 (4 * i.val))
    ((spills s).take n.val) (by
      intro w member j k hj hk
      obtain ⟨off, bound, loc⟩ := spillOffset s w (List.mem_of_mem_take member)
      rw [loc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact Ne.symm (e.separated (off + k) (4 * i.val + j) (by omega)
        (by have := i.isLt; omega)))
  have before : i.val < 7 := i.isLt
  have range : i.val < words.length := by change i.val < 38; omega
  have takeRange : i.val < (words.take 7).length := by simp [words]
  have instRange : i.val < insts.length := before
  have decoded : decode words[i.val]! = some insts[i.val]! := by
    have point := congrArg (fun xs : List (Option Instr) => xs[i.val]?) decode_prefix
    dsimp only at point
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem takeRange,
      List.getElem?_eq_getElem instRange] at point
    simpa only [List.getElem_take, getElem!_pos words i.val range, getElem!_pos insts i.val instRange] using
      (Option.some.inj point)
  change (program base).fetchMem (memAt s n.val) (base + BitVec.ofNat 64 (4 * i.val)) = _
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  have mRead : (memAt s n.val).read32 (base + BitVec.ofNat 64 (4 * i.val)) = words[i.val]! :=
    stable.1.trans image
  have mExec : (memAt s n.val).canExec (base + BitVec.ofNat 64 (4 * i.val)) 4 = true :=
    stable.2.trans exec
  simpa only [Bool.false_eq_true, if_false, align, mExec, Bool.not_true, mRead,
    ne_eq, not_true_eq_false] using decoded

theorem fetched_prefix : PrefixExpected := by
  intro base s entry
  have e := prepare entry
  refine ⟨atStep base s 7, ?_, rfl, e.2.1, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact .next (fetchedStep e 0 (by decide)).1 <| .next (fetchedStep e 1 (by decide)).1 <|
      .next (fetchedStep e 2 (by decide)).1 <| .next (fetchedStep e 3 (by decide)).1 <|
      .next (fetchedStep e 4 (by decide)).1 <| .next (fetchedStep e 5 (by decide)).1 <|
      .next (fetchedStep e 6 (by decide)).1 <| .zero _
  all_goals simp [atStep, frame, framed, pcAt, reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

open Resources Contract

theorem prefix_trace {base : Word} {s : State} (entry : Entry base s) (ring : Word) :
    Logged base s (expectedBlock (gateKey s base ring) armPrefix) (atStep base s 7) := by
  have e := prepare entry
  have log := Logged.next (fetchedStep e 0 (by decide)) <|
      Logged.next (fetchedStep e 1 (by decide)) <| Logged.next (fetchedStep e 2 (by decide)) <|
      Logged.next (fetchedStep e 3 (by decide)) <| Logged.next (fetchedStep e 4 (by decide)) <|
      Logged.next (fetchedStep e 5 (by decide)) <| Logged.next (fetchedStep e 6 (by decide)) <|
      Logged.done _
  have pc := entry.pc
  simp [atStep, frame, framed, frameBase, pcAt, pc, insts, observeGate, State.readReg64,
    State.writeReg64, BitVec.add_assoc] at log
  simpa [atStep, frame, framed, frameBase, pcAt, pc, State.writeReg64, expectedBlock, gateKey,
    armPrefix, Row.spans, Span.event, wr, BitVec.sub_eq_add_neg, BitVec.add_assoc] using log

theorem Logged.counted {base : Word} {s t : State} {obs : Observations}
    (logged : Logged base s obs t) : CountedSteps (program base) obs.length s t := by
  induction logged with
  | done => exact .zero _
  | next one _ ih => exact .next one.1 ih

theorem step_deterministic {p : Program} (internal : ∀ a, p.externAt? a = none)
    {s a b : State} (first : Step p s a) (second : Step p s b) : a = b := by
  have unhooked := internal s.pc
  cases first <;> cases second <;> simp_all

theorem Logged.unique {base : Word} {s t u : State} {xs ys : Observations}
    (l : Logged base s xs t) (r : Logged base s ys u) (len : xs.length = ys.length) :
    xs = ys ∧ t = u := by
  induction l generalizing ys u with
  | done => cases r <;> simp_all
  | next one _ ih =>
    cases r with
    | done => simp at len
    | next other rest =>
      cases step_deterministic (fun _ => rfl) one.1 other.1
      cases Option.some.inj (one.2.symm.trans other.2)
      obtain ⟨rfl, rfl⟩ := ih rest (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

end Quic.MayElicit.ARM64Frame
