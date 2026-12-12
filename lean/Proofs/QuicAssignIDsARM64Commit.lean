import Proofs.QuicAssignIDsARM64Scan
import Proofs.QuicStreamCreditARM64Memory

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
open Quic.StreamCredit.ARM64 (read8_write64_other read64_write64_other read64_write64
  perm_write64 writable_write64 readable_write64)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem keptTrans {s t u : Machine} (a : preserved s t) (b : preserved t u) : preserved s u := by
  refine ⟨fun q hq => (b.1 q hq).trans (a.1 q hq), ?_⟩
  have h := congrArg (fun m : Machine =>
    {m with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc}) b.2
  exact h.trans a.2

theorem ScanFrame.kept {s t : Machine} (f : ScanFrame s t) : preserved s t :=
  ⟨fun q hq => f.registers q (.inr hq), f.ambient⟩

theorem put_kept (base : Address) (i : Nat) (s : Machine) (r : BitVec 5) (v : Word)
    (small : r.toNat ≤ 9) : preserved s (put base i s r v) := by
  refine ⟨?_, rfl⟩
  intro q hq
  have neq : q ≠ r := by intro eq; subst q; omega
  have nzr : r ≠ 31#5 := by intro eq; subst r; exact (by decide : ¬ (31#5).toNat ≤ 9) small
  simp [put, advanceTo, State.setPC, State.writeReg64, RegFile.write, RegFile.read, neq, nzr]

theorem keptLink {s t : Machine} (h : preserved s t) : t.readReg64 .lr = s.readReg64 .lr := by
  change reg t 30#5 = reg s 30#5
  simp [reg, State.readReg64, h.1 30#5 (by decide)]

theorem stepGuard {base stop : Address} {s : Machine}
    (ready : Ready base stop s) (pc : s.pc = site base 7) :
    ∃ t, Walk base stop [idle base 7, idle base 8] s t ∧ Ready base stop t ∧
      t.pc = site base (if reg s 4 ≤ reg s 3 then 27 else 9) ∧ ScanFrame s t := by
  let a := flags base 8 s (compareFlags (reg s 3) (reg s 4))
  let j := if reg s 4 ≤ reg s 3 then 27 else 9
  let t := advanceTo base j a
  have p0 : Walk base stop [idle base 7] s a :=
    stepCmp (i := 7) (a := 3) (b := 4) (by decide) rfl ready pc
  have ra : Ready base stop a := ready.flags 8 _
  have p1 := stepCond (i := 8) (j := 27) (cc := .CS) (delta := 76)
    (by decide) rfl (by decide) ra rfl
  have carry : ConditionHolds .CS a.pstate ↔ reg s 4 ≤ reg s 3 := by
    change (compareFlags (reg s 3) (reg s 4)).c = true ↔ _
    rw [compareCarry, decide_eq_true_eq]
  have dest : (if ConditionHolds .CS a.pstate then 27 else 9) = j := by simp [j, carry]
  rw [dest] at p1
  exact ⟨t, p0.append p1, ra.advanceTo j, rfl,
    (ScanFrame.flags base 8 s _).trans (ScanFrame.advanceTo base j a)⟩

theorem stepInitialScan {base stop : Address} {s : Machine} {b : Layout} {links : List Flag}
    (ready : Ready base stop s) (pc : s.pc = site base 9) (conn : reg s 1 = b.conn)
    (permission : s.mem.canRead (address b.conn headOffset) 8 = true)
    (first : s.mem.read64 (address b.conn headOffset) = linkWord links.head?) :
    ∃ t, Walk base stop [readAt base 9 (address b.conn headOffset), idle base 10] s t ∧
      Ready base stop t ∧ t.pc = site base 11 ∧ reg t 6 = linkWord links.head? ∧
      reg t 7 = 0 ∧ ScanFrame s t := by
  let a := put base 10 s 6 (linkWord links.head?)
  let t := put base 11 a 7 0
  have p0 := stepLoad (i := 9) (d := 6) (r := 1) (off := 2184)
    (by decide) rfl ready pc (by simpa only [conn] using permission)
  have word : readWord s 1 2184 = linkWord links.head? := by
    unfold readWord
    rw [conn]
    exact first
  rw [conn, word] at p0
  have ra : Ready base stop a := ready.put 10 6 _
  have p1 : Walk base stop [idle base 10] a t :=
    stepImm (i := 10) (d := 7) (v := 0) (by decide) rfl ra rfl
  refine ⟨t, p0.append p1, ra.put 11 7 _, rfl, ?_, ?_,
    (ScanFrame.put base 10 s _ (by decide)).trans (ScanFrame.put base 11 a _ (by decide))⟩
  · change reg t 6#5 = _
    simp [t, a]
  · change reg t 7#5 = _
    simp [t]

theorem stepResult {base stop : Address} {s : Machine}
    (ready : Ready base stop s) (pc : s.pc = site base 20) :
    ∃ t, Walk base stop [idle base 20] s t ∧ Ready base stop t ∧
      t.pc = site base (if reg s 7 = 0 then 27 else 21) ∧ reg t 7 = reg s 7 ∧ ScanFrame s t := by
  let dest := if reg s 7 = 0 then 27 else 21
  let t := advanceTo base dest s
  exact ⟨t, stepCBZ (i := 20) (j := 27) (r := 7) (delta := 28)
    (by decide) rfl (by decide) ready pc, ready.advanceTo dest, rfl, rfl, ScanFrame.advanceTo base dest s⟩

theorem stepExit {base stop : Address} {s : Machine}
    (ready : Ready base stop s) (pc : s.pc = site base 27) (link : s.readReg64 .lr = stop) :
    ∃ t, Walk base stop [idle base 27, idle base 28] s t ∧ t.pc = stop ∧
      t.status = .Running ∧ reg t 0 = 0 ∧ t.mem = s.mem ∧ preserved s t := by
  let a := put base 28 s 0 0
  let t := a.setPC stop
  have pa : Walk base stop [idle base 27] s a :=
    stepImm (i := 27) (d := 0) (v := 0) (by decide) rfl ready pc
  have at28 := stepReturn (i := 28) (by decide) rfl (show Ready base stop a from ready.put 28 0 _)
    rfl (show a.readReg64 .lr = stop by rw [keptLink (put_kept base 28 s 0 0 (by decide)), link])
  refine ⟨t, pa.append at28, rfl, ready.live, ?_, rfl, ?_⟩
  · change reg a 0#5 = _
    simp [a]
  · exact keptTrans (put_kept base 28 s 0 0 (by decide)) ⟨fun _ _ => rfl, rfl⟩

theorem canExecWrite (m : Memory) (a v q : Word) (n : Nat) :
    (m.write64 a v).canExec q n = m.canExec q n := by
  unfold Memory.canExec
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write64, ih]

def CodeApart (base a : Address) : Prop :=
  ∀ i < 8, ∀ j < 116, address a i ≠ address base j

theorem imageWrite {m : Memory} {base a value : Address} (img : HasImage base m)
    (apart : CodeApart base a) : HasImage base (m.write64 a value) := by
  intro i
  obtain ⟨align, exec, bytes⟩ := img i
  refine ⟨align, (canExecWrite m a value _ 4).trans exec, ?_⟩
  rw [← bytes]
  have hi : i.val < 29 := i.isLt
  have preserve (j : Nat) (hj : j < 4) :
      (m.write64 a value).read8 (address (site base i.val) j) =
        m.read8 (address (site base i.val) j) := by
    apply read8_write64_other
    intro k hk
    unfold site
    rw [address_add]
    exact (apart k hk (4 * i.val + j) (by omega)).symm
  unfold Memory.read32
  rw [show (m.write64 a value).read8 (site base i.val + 0#64) =
       m.read8 (site base i.val + 0#64) from preserve 0 (by decide)]
  rw [show (m.write64 a value).read8 (site base i.val + 1#64) =
       m.read8 (site base i.val + 1#64) from preserve 1 (by decide),
      show (m.write64 a value).read8 (site base i.val + 2#64) =
       m.read8 (site base i.val + 2#64) from preserve 2 (by decide),
      show (m.write64 a value).read8 (site base i.val + 3#64) =
       m.read8 (site base i.val + 3#64) from preserve 3 (by decide)]

theorem codeApart {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : Guest}
    (h : Loaded os l s) {a : Address} (fit : Fits s.layout.stateRegion a 8) :
    CodeApart l.actualEntry a := by
  intro i hi j hj
  have pair := List.pairwise_cons.mp h.geometry.separate
  have away : s.layout.stateRegion.Disjoint (codeRegion os.profile (key (os := os) l s)) :=
    pair.1 _ (by simp)
  have fetch : Fits (codeRegion os.profile (key (os := os) l s)) l.actualEntry 116 := by
    cases os <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact noAlias h.wellFormed.bValid h.geometry.validCode away fit fetch hi hj

def write (base : Address) (i : Nat) (s : Machine) (a v : Address) : Machine :=
  advanceTo base i (s.setMem (s.mem.write64 a v))

@[simp] theorem reg_write (base : Address) (i : Nat) (s : Machine)
    (a v : Address) (r : BitVec 5) : reg (write base i s a v) r = reg s r := rfl

theorem stepStore {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5} {off : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = store d r off)
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (allowed : s.mem.canWrite (reg s r + off) 8 = true) :
    Walk base stop [writeAt base i (reg s r + off)] s
      (write base (i+1) s (reg s r + off) (reg s d)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, store, writeAt, evalAddrMode, pc]
  · rw [op, storeEffect _ _ _ _ _ allowed]
    exact advance base i _ pc

theorem Ready.write {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (i : Nat) {a : Address} (v : Word) (away : CodeApart base a) :
    Ready base stop (ARM64.write base i s a v) :=
  ⟨imageWrite ready.loaded away, ready.live, ready.apart⟩

theorem stepIncrease {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 24) :
    Walk base stop [idle base 24] s (put base 25 s 3 (reg s 3 + 1)) := by
  apply atStep (i := ⟨24, by decide⟩) ready pc
  · simp [instructions, observation, idle, pc]
  · change (program base).evalInst (.addSubImm .W64 .ADD (g 3) (g 3) 1 false) s = _
    have effect : (program base).evalInst (.addSubImm .W64 .ADD (g 3) (g 3) 1 false) s =
        (s.writeReg64 (g 3) (reg s 3 + 1)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
        State.writeReg, addResult]
    rw [effect]
    exact advance base 24 _ pc

theorem stepID {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (pc : s.pc = site base 22) :
    Walk base stop [idle base 22] s (put base 23 s 9 (reg s 9 ||| (reg s 3 <<< 2))) := by
  apply atStep (i := ⟨22, by decide⟩) ready pc
  · simp [instructions, observation, idle, pc]
  · change (program base).evalInst (.logicalShift .W64 .ORR (g 9) (g 9) (g 3) .LSL 2) s = _
    rw [orEffect]
    exact advance base 22 _ pc

def commitTrace (base : Address) (b : Layout) (slot : Nat) : List Access :=
  [readAt base 21 (address b.conn roleOffset), idle base 22, writeAt base 23 (b.idWord slot),
    idle base 24, writeAt base 25 b.openedWord, idle base 26]

theorem commit {base stop : Address} {s : Machine} {b : Layout} {slot opened limit : Nat}
    {role : Word}
    (ready : Ready base stop s) (pc : s.pc = site base 21)
    (regs : RunRegisters s b opened limit) (selected : reg s 7 = b.stream slot)
    (roleRead : s.mem.canRead (address b.conn roleOffset) 8 = true)
    (roleWord : s.mem.read64 (address b.conn roleOffset) = role)
    (idWrite : s.mem.canWrite (b.idWord slot) 8 = true)
    (countWrite : s.mem.canWrite b.openedWord 8 = true)
    (apartID : CodeApart base (b.idWord slot)) (apartCount : CodeApart base b.openedWord) :
    ∃ t, Walk base stop (commitTrace base b slot) s t ∧ Ready base stop t ∧
      t.pc = site base 7 ∧ RunRegisters t b (opened+1) limit ∧
      t.mem = (s.mem.write64 (b.idWord slot) (role ||| (BitVec.ofNat 64 opened <<< 2))).write64
        b.openedWord (BitVec.ofNat 64 (opened+1)) ∧ preserved s t := by
  let a := put base 22 s 9 role
  let value := role ||| (BitVec.ofNat 64 opened <<< 2)
  let c := put base 23 a 9 value
  let d := write base 24 c (b.idWord slot) value
  let e := put base 25 d 3 (BitVec.ofNat 64 (opened+1))
  let f := write base 26 e b.openedWord (BitVec.ofNat 64 (opened+1))
  let t := advanceTo base 7 f
  have w21 := stepLoad (i := 21) (d := 9) (r := 1) (off := 16)
    (by decide) rfl ready pc (by simpa only [regs.conn] using roleRead)
  have value21 : readWord s 1 16 = role := by
    unfold readWord
    rw [regs.conn]
    exact roleWord
  rw [value21, regs.conn] at w21
  have ra : Ready base stop a := ready.put 22 9 _
  have w22 := stepID ra rfl
  have value22 : reg a 9 ||| (reg a 3 <<< 2) = value := by
    change reg a 9#5 ||| (reg a 3#5 <<< 2) = value
    simp [a, value, show reg s 3#5 = BitVec.ofNat 64 opened from regs.count]
  rw [value22] at w22
  have rc : Ready base stop c := ra.put 23 9 _
  have ptr23 : reg c 7 = b.stream slot := by
    change reg c 7#5 = _
    simpa [c, a] using selected
  have v23 : reg c 9 = value := by change reg c 9#5 = value; simp [c]
  have w23 := stepStore (i := 23) (d := 9) (r := 7) (off := 32)
    (by decide) rfl rc rfl (by rw [ptr23]; exact idWrite)
  rw [ptr23, v23] at w23
  have rd : Ready base stop d := rc.write 24 value apartID
  have w24 := stepIncrease rd rfl
  have v24 : reg d 3 + 1 = BitVec.ofNat 64 (opened+1) := by
    change reg c 3#5 + 1 = _
    rw [show reg c 3#5 = reg s 3#5 by simp [c, a]]
    rw [show reg s 3#5 = BitVec.ofNat 64 opened from regs.count, BitVec.ofNat_add]
    rfl
  rw [v24] at w24
  have re : Ready base stop e := rd.put 25 3 _
  have ptr25 : reg e 1 = b.conn := by
    change reg e 1#5 = _
    rw [show reg e 1#5 = reg c 1#5 by
      simp [e, d]]
    simpa [c, a] using regs.conn
  have v25 : reg e 3 = BitVec.ofNat 64 (opened+1) := by
    change reg e 3#5 = _
    simp [e]
  have w25 := stepStore (i := 25) (d := 3) (r := 1) (off := 2152)
    (by decide) rfl re rfl (by
      rw [ptr25]
      change (s.mem.write64 (b.idWord slot) value).canWrite b.openedWord 8 = true
      rwa [writable_write64])
  rw [ptr25, v25] at w25
  have rf : Ready base stop f := re.write 26 _ apartCount
  have w26 := stepBranch (i := 26) (j := 7) (delta := -76) (by decide) rfl (by decide) rf rfl
  refine ⟨t, w21.append (w22.append (w23.append (w24.append (w25.append w26)))),
    rf.advanceTo 7, rfl, ?_, rfl, ?_⟩
  · refine ⟨ptr25, ?_, v25, ?_, ?_⟩
    · change reg e 2#5 = _
      rw [show reg e 2#5 = reg c 2#5 by simp [e, d]]
      simpa [c, a] using regs.table
    · change reg e 4#5 = _
      rw [show reg e 4#5 = reg c 4#5 by simp [e, d]]
      simpa [c, a] using regs.limit
    · change reg e 5#5 = _
      rw [show reg e 5#5 = reg c 5#5 by simp [e, d]]
      simpa [c, a] using regs.stride
  · refine keptTrans (put_kept base 22 s 9 role (by decide)) ?_
    refine keptTrans (put_kept base 23 a 9 value (by decide)) ?_
    refine keptTrans (show preserved c d from ⟨fun _ _ => rfl, rfl⟩) ?_
    refine keptTrans (put_kept base 25 d 3 (BitVec.ofNat 64 (opened+1)) (by decide)) ?_
    exact ⟨fun _ _ => rfl, rfl⟩

end Quic.AssignIDs.ARM64
