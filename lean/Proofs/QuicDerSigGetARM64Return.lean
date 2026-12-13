import Proofs.QuicDerSigGetARM64SecondCall

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero callReturn region)
open Quic.DerIntGet.ARM64 (ByteFrame r64 readWordWrite ne64 compare64)
open Quic.Put24.Contract (Load)

def returnTrace (p : Public) : List Access :=
  [⟨address p.entry 204, some (p.sp - 80, 16), none⟩, ⟨address p.entry 208, none, none⟩]

structure RestoreReady (initial s : State) : Prop where
  sp : s.sp = initial.sp - 80
  fp : s.mem.read64 s.sp = r64 initial (.gpr 29)
  lr : s.mem.read64 (address s.sp 8) = r64 initial .lr
  read0 : s.mem.canRead s.sp 8 = true
  read8 : s.mem.canRead (address s.sp 8) 8 = true
  live : s.status = .Running

theorem restoreReturn {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (atRestore : s.pc = address l.actualEntry 204)
    (setup : RestoreReady g.state s) (image : HasImage l.actualEntry s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (returnTrace p) s t ∧
      t.pc = p.continuation ∧ t.sp = p.sp ∧ t.mem = s.mem ∧ t.status = .Running ∧
      t.regs.read 29 = g.state.regs.read 29 ∧ t.regs.read 30 = g.state.regs.read 30 ∧
      ∀ j : BitVec 5, j ≠ 29 → j ≠ 30 → t.regs.read j = s.regs.read j := by
  let p := key (os := os) l g.state
  let base := l.actualEntry
  let a := scalar base s 51
  let t := scalar base a 52
  have aligned : s.spAligned = true := by
    apply spAlignedOf
    rw [setup.sp]
    exact frameBaseAligned h.stackAligned
  have grant : allowed s 51 := by
    change s.spAligned = true ∧ s.mem.canRead (address s.sp 0) 8 = true ∧
      s.mem.canRead (address s.sp 8) 8 = true
    rw [address_zero]
    exact ⟨aligned, setup.read0, setup.read8⟩
  have one := step (integer := integerActual l) image ⟨51, by decide⟩ atRestore grant setup.live
  have two := step (integer := integerActual l) (s := a) image ⟨52, by decide⟩ (by rfl) trivial setup.live
  have run := appendStable one two
  have trace : [observe (instructions[51]'(by decide)) s, observe (instructions[52]'(by decide)) a] =
      returnTrace p := by
    simp only [returnTrace, instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, atRestore]
    change [Access.mk (address base 204) (some (s.sp, 16)) none,
      Access.mk (address base 208) none none] = _
    rw [setup.sp]
    rfl
  refine ⟨t, trace ▸ run, ?_, ?_, rfl, setup.live, ?_, ?_, ?_⟩
  · change r64 a .lr = callReturn l
    have lr : r64 a .lr = s.mem.read64 (address s.sp 8) := by
      simp [a, scalar, r64, State.readReg64, State.setPC, State.writeReg64, RegFile.read, RegFile.write]
    rw [lr, setup.lr]
    exact h.link
  · change address s.sp 80 = g.state.sp
    rw [setup.sp]
    change (g.state.sp - 80#64) + 80#64 = g.state.sp
    bv_omega
  · change a.regs.read 29 = g.state.regs.read 29
    simp [a, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write, setup.fp]
    rfl
  · change a.regs.read 30 = g.state.regs.read 30
    simp [a, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write, setup.lr]
    rfl
  · intro j diff29 diff30
    change a.regs.read j = s.regs.read j
    have n29 : j ≠ 29#5 := diff29
    have n30 : j ≠ 30#5 := diff30
    simp [a, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write, n29, n30]

def publicationTrace (p : Public) : List Access :=
  [⟨address p.entry 192, some (address (p.sp - 80) 64, 8), none⟩,
   ⟨address p.entry 196, none, some (p.found, 8)⟩,
   ⟨address p.entry 200, none, none⟩]

theorem publishFound {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (pc : s.pc = address l.actualEntry 192) (restore : RestoreReady g.state s)
    (pointer : s.mem.read64 (address s.sp 64) = (key (os := os) l g.state).found)
    (read : s.mem.canRead (address s.sp 64) 8 = true)
    (enough : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (scope : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (publicationTrace p) s t ∧
      t.pc = address p.entry 204 ∧ RestoreReady g.state t ∧ t.readReg64 .x0 = 0 ∧
      t.mem = s.mem.write64 p.found (r64 s .x9) ∧
      HasImage l.actualEntry t.mem ∧
      ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = s.regs.read i := by
  let p := key (os := os) l g.state
  let base := l.actualEntry
  let a := scalar base s 48
  let b := scalar base a 49
  let t := scalar base b 50
  let m := s.mem.write64 p.found (r64 s .x9)
  have memB : b.mem = m := by
    change s.mem.write64 (address (s.mem.read64 (address s.sp 64)) 0) (r64 s .x9) = _
    rw [address_zero, pointer]
  have memT : t.mem = m := memB
  have writes : ByteFrame (region p.found g.extents.found).Contains s.mem m := by
    apply ByteFrame.word
    intro j hj
    have valid : (region p.found g.extents.found).Valid := h.geometry.valid _ (by simp [p])
    exact Quic.DerIntGet.contains_of_index _ valid (Nat.lt_of_lt_of_le hj
      (Nat.le_trans enough h.geometry.declared.2.1))
  have separate :
      (region p.found g.extents.found).Disjoint (region p.entry imageARM64.length) :=
    h.geometry.exclusive _ (by simp [p]) _ (by simp [p])
  have img := wrapperImageOfFrame h scope
  have nextImg : HasImage base m := by
    intro j
    obtain ⟨alignment, executable, word⟩ := img j
    refine ⟨alignment, ?_, ?_⟩
    · simpa [Memory.canExec, Memory.allPerm, writes.1] using executable
    · rw [← word]
      apply Quic.DerIntGet.ARM64.agreeRead32
      intro k hk
      rw [Quic.DerIntGet.address_add]
      apply writes.2
      have valid : (region p.entry imageARM64.length).Valid := h.geometry.valid _ (by simp [p])
      have within : 4 * j.val + k < 212 := by
        have bound : j.val < 53 := j.isLt
        omega
      exact fun hit => separate _ hit (Quic.DerIntGet.contains_of_index _ valid within)
  have ib : HasImage base b.mem := memB.symm ▸ nextImg
  have aligned : s.spAligned = true := by
    apply spAlignedOf
    rw [restore.sp]
    exact frameBaseAligned h.stackAligned
  have write : allowed a 49 := by
    change s.mem.canWrite (address (s.mem.read64 (address s.sp 64)) 0) 8 = true
    rw [address_zero, pointer, scope.canWrite]
    exact h.foundWritable (Nat.le_trans enough h.geometry.declared.2.1)
  have one := step (integer := integerActual l) img ⟨48, by decide⟩ pc
    (show allowed s 48 from ⟨aligned, read⟩) restore.live
  have two := step (integer := integerActual l) (s := a) img ⟨49, by decide⟩ (by rfl) write restore.live
  have three := step (integer := integerActual l) (s := b) ib ⟨50, by decide⟩ (by rfl) trivial restore.live
  have run := appendStable one (appendStable two three)
  have trace : [observe (instructions[48]'(by decide)) s,
      observe (instructions[49]'(by decide)) a, observe (instructions[50]'(by decide)) b] =
      publicationTrace p := by
    simp only [publicationTrace, instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, pc]
    change [Access.mk (address base 192) (some (address s.sp 64, 8)) none,
      Access.mk (address base 196) none (some (s.mem.read64 (address s.sp 64) + 0#64, 8)),
      Access.mk (address base 200) none none] = _
    rw [BitVec.add_zero, pointer, restore.sp]
    rfl
  have outside (off : Nat) (small : off + 8 ≤ 80) (j : Nat) (hj : j < 8) :
      ¬ (region p.found g.extents.found).Contains (address (address s.sp off) j) := by
    have size : os.profile.stack = 0 := by cases os <;> rfl
    have stack : p.stack os.profile = region (p.sp - 80) 80 := by simp [Public.stack, size]
    have valid : (region (p.sp - 80) 80).Valid := stack ▸ h.geometry.valid _ (by simp [p])
    have apart := h.geometry.writableDisjoint.2.1
    rw [restore.sp, Quic.DerIntGet.address_add]
    intro found
    apply apart _ found
    rw [stack]
    exact Quic.DerIntGet.contains_of_index _ valid (by omega)
  refine ⟨t, trace ▸ run, rfl, ⟨restore.sp, ?_, ?_, ?_, ?_, restore.live⟩, rfl,
    memT, memT.symm ▸ nextImg, ?_⟩
  · change t.mem.read64 s.sp = _
    rw [memT, ← address_zero s.sp]
    exact (writes.read64 (outside 0 (by decide))).trans (by simpa only [address_zero] using restore.fp)
  · change t.mem.read64 (address s.sp 8) = _
    rw [memT]
    exact (writes.read64 (outside 8 (by decide))).trans restore.lr
  · change t.mem.canRead s.sp 8 = true
    rw [memT]
    exact writeWordReadable _ _ _ restore.read0
  · change t.mem.canRead (address s.sp 8) 8 = true
    rw [memT]
    exact writeWordReadable _ _ _ restore.read8
  · intro i nonvolatile
    have hz : i ≠ 0#5 := by intro eq; subst i; contradiction
    have ht : i ≠ 2#5 := by intro eq; subst i; contradiction
    simp [t, b, a, scalar, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, hz, ht]

def finalCheckTrace (p : Public) (matched : Bool) : List Access :=
  let f := p.sp - 80
  [⟨address p.entry 156, some (address f 48, 8), none⟩,
   ⟨address p.entry 160, some (address f 16, 8), none⟩,
   ⟨address p.entry 164, none, none⟩, ⟨address p.entry 168, none, none⟩] ++
  if matched then [⟨address p.entry 172, none, none⟩, ⟨address p.entry 176, none, none⟩]
  else [⟨address p.entry 188, none, none⟩]

structure Marked (s t : State) (found : Address) : Prop where
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status
  word : r64 t .x9 = found
  unchanged : ∀ i : BitVec 5, i ≠ 9 → i ≠ 10 → t.regs.read i = s.regs.read i

theorem rejectMarker {base integer : Address} {s : State} (img : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = address base 188) :
    ∃ t, StableExecutes base integer [⟨address base 188, none, none⟩] s t ∧
      Marked s t 0 ∧ t.pc = address base 192 := by
  let t := scalar base s 47
  have run := step (integer := integer) img ⟨47, by decide⟩ pc trivial live
  have trace : observe (instructions[47]'(by decide)) s = ⟨address base 188, none, none⟩ := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero,
      observe, Quic.DerIntGet.ARM64.observe, pc]
  change StableExecutes base integer [observe (instructions[47]'(by decide)) s] s t at run
  refine ⟨t, ?_, ⟨rfl, rfl, rfl, rfl, ?_⟩, rfl⟩
  · simpa only [trace] using run
  · intro i apart _
    have diff : i ≠ 9#5 := apart
    simp [t, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write, diff]

theorem matchEnd {base integer : Address} {p : Public} {s : State} (img : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = address base 156)
    (entry : p.entry = base) (sp : s.sp = p.sp - 80) (alignment : s.spAligned = true)
    (nextGrant : s.mem.canRead (address s.sp 48) 8 = true)
    (countGrant : s.mem.canRead (address s.sp 16) 8 = true) :
    let matched := decide ((s.mem.read64 (address s.sp 48)).toNat =
      (s.mem.read64 (address s.sp 16)).toNat)
    ∃ t, StableExecutes base integer (finalCheckTrace p matched) s t ∧
      Marked s t (if matched then 1 else 0) ∧ t.pc = address base 192 := by
  let a := scalar base s 39
  let b := scalar base a 40
  let c := scalar base b 41
  let d := scalar base c 42
  let count := (s.mem.read64 (address s.sp 16)).toNat
  let next := (s.mem.read64 (address s.sp 48)).toNat
  have one := step (integer := integer) img ⟨39, by decide⟩ pc
    (show allowed s 39 from ⟨alignment, nextGrant⟩) live
  have two := step (integer := integer) (s := a) img ⟨40, by decide⟩ (by rfl)
    (show allowed a 40 from ⟨alignment, countGrant⟩) live
  have three := step (integer := integer) (s := b) img ⟨41, by decide⟩ (by rfl) trivial live
  have four := step (integer := integer) (s := c) img ⟨42, by decide⟩ (by rfl) trivial live
  have comp : ConditionHolds .NE c.pstate = decide (next ≠ count) := ne64 (r64 b .x9) (r64 b .x10)
  have path : d =
      if next = count then c.setPC (address base 172) else c.setPC (address base 188) := by
    by_cases good : next = count <;> simp [d, scalar, comp, good]
  let first : List Access :=
    [⟨address base 156, some (address (p.sp - 80) 48, 8), none⟩,
     ⟨address base 160, some (address (p.sp - 80) 16, 8), none⟩,
     ⟨address base 164, none, none⟩, ⟨address base 168, none, none⟩]
  have events : [observe (instructions[39]'(by decide)) s, observe (instructions[40]'(by decide)) a,
      observe (instructions[41]'(by decide)) b, observe (instructions[42]'(by decide)) c] = first := by
    simp only [first, instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, State.readReg64, pc]
    change [Access.mk (address base 156) (some (address s.sp 48, 8)) none,
      Access.mk (address base 160) (some (address s.sp 16, 8)) none,
      Access.mk (address base 164) none none, Access.mk (address base 168) none none] = _
    rw [sp]
  have execution : StableExecutes base integer first s d :=
    events ▸ appendStable one (appendStable two (appendStable three four))
  have common (dst : Address) : (c.setPC dst).mem = s.mem ∧
      (c.setPC dst).sp = s.sp ∧ (c.setPC dst).status = s.status ∧
      ∀ i : BitVec 5, i ≠ 9 → i ≠ 10 → (c.setPC dst).regs.read i = s.regs.read i := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro i diff9 diff10
    have n9 : i ≠ 9#5 := diff9
    have n10 : i ≠ 10#5 := diff10
    simp [c, b, a, scalar, State.setPC, State.setPState, State.writeReg64, RegFile.read,
      RegFile.write, n9, n10]
  have before : d.mem = s.mem ∧ d.sp = s.sp ∧ d.status = s.status ∧
      ∀ i : BitVec 5, i ≠ 9 → i ≠ 10 → d.regs.read i = s.regs.read i := by
    rw [path]
    split <;> apply common
  have imageD : HasImage base d.mem := before.1.symm ▸ img
  have liveD := before.2.2.1.trans live
  change ∃ t, StableExecutes base integer (finalCheckTrace p (decide (next = count))) s t ∧
    Marked s t (if decide (next = count) then 1 else 0) ∧ t.pc = address base 192
  by_cases same : next = count
  · let e := scalar base d 43
    let t := scalar base e 44
    have atD : d.pc = address base 172 := by rw [path, if_pos same]; rfl
    have five := step (integer := integer) imageD ⟨43, by decide⟩ atD trivial liveD
    have six := step (integer := integer) (s := e) imageD ⟨44, by decide⟩ (by rfl) trivial liveD
    have trace : [observe (instructions[43]'(by decide)) d, observe (instructions[44]'(by decide)) e] =
        [Access.mk (address base 172) none none, Access.mk (address base 176) none none] := by
      simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
        Quic.DerIntGet.ARM64.observe, atD]
      rfl
    have segment : StableExecutes base integer
        [observe (instructions[43]'(by decide)) d, observe (instructions[44]'(by decide)) e] d t :=
      appendStable five six
    have tail : StableExecutes base integer _ d t := trace ▸ segment
    refine ⟨t, ?_, ⟨before.1, before.2.1, before.2.2.1, ?_, ?_⟩, rfl⟩
    · simpa only [finalCheckTrace, decide_eq_true same, if_true, entry] using appendStable execution tail
    · simp [same, t, e, scalar, r64, State.readReg64, State.setPC, State.writeReg64,
        RegFile.read, RegFile.write]
    · intro i diff9 diff10
      have n9 : i ≠ 9#5 := diff9
      simpa [t, e, scalar, State.setPC, State.writeReg64, RegFile.read, RegFile.write, n9]
        using before.2.2.2 i diff9 diff10
  · have atD : d.pc = address base 188 := by rw [path, if_neg same]; rfl
    obtain ⟨t, tail, marked, atT⟩ := rejectMarker (integer := integer) imageD liveD atD
    refine ⟨t, ?_, ⟨marked.mem.trans before.1, marked.sp.trans before.2.1,
      marked.live.trans before.2.2.1, ?_, fun i n9 n10 =>
        (marked.unchanged i n9 n10).trans (before.2.2.2 i n9 n10)⟩, atT⟩
    · simpa only [finalCheckTrace, decide_eq_false same, Bool.false_eq_true, if_false, entry]
        using appendStable execution tail
    · simpa [same] using marked.word

end Quic.DerSigGet.ARM64
