import Proofs.QuicAssignIDsARM64Branches
import Proofs.QuicAssignIDsScan

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def selectedAddress (b : Layout) : Option Nat → Address
  | none => 0
  | some slot => b.stream slot

def linkWord (row : Option Flag) : Word :=
  row.elim noSlot fun (slot, _) => BitVec.ofNat 64 slot

def rowTrace (base : Address) (b : Layout) (row : Flag) : List Access :=
  [idle base 11, idle base 12, idle base 13, readAt base 14 (b.idWord row.1),
    idle base 15, idle base 16] ++ (if row.2 then [idle base 17] else []) ++
    [readAt base 18 (address (b.stream row.1) nextOffset), idle base 19]

def scanTrace (base : Address) (b : Layout) (links : List Flag) : List Access :=
  links.flatMap (rowTrace base b) ++ [idle base 11, idle base 12]

theorem scanTrace_length (base : Address) (b : Layout) (links : List Flag) :
    (scanTrace base b links).length ≤ 9 * links.length + 2 := by
  induction links with
  | nil => change 2 ≤ 2; omega
  | cons row tail ih =>
    change ((rowTrace base b row) ++ tail.flatMap (rowTrace base b) ++ _).length ≤ _
    have hrow : (rowTrace base b row).length ≤ 9 := by
      unfold rowTrace
      cases row.2 <;> simp
    simp only [scanTrace, List.length_append, List.length_cons, List.length_nil] at ih
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

structure ScanFrame (s t : Machine) : Prop where
  registers : ∀ q : BitVec 5, q.toNat < 6 ∨ 9 < q.toNat →
    t.regs.read q = s.regs.read q
  memory : t.mem = s.mem
  ambient : {t with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc} = s

theorem ScanFrame.refl (s : Machine) : ScanFrame s s :=
  ⟨fun _ _ => rfl, rfl, rfl⟩

theorem ScanFrame.trans {s t u : Machine} (a : ScanFrame s t) (b : ScanFrame t u) :
    ScanFrame s u := by
  refine ⟨fun q hq => (b.registers q hq).trans (a.registers q hq), b.memory.trans a.memory, ?_⟩
  have h := congrArg (fun m : Machine =>
    {m with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc}) b.ambient
  exact h.trans a.ambient

theorem ScanFrame.put (base : Address) (i : Nat) (s : Machine) {r : BitVec 5} (v : Word)
    (hr : 6 ≤ r.toNat ∧ r.toNat ≤ 9) : ScanFrame s (put base i s r v) := by
  refine ⟨?_, rfl, rfl⟩
  intro q hq
  have neq : q ≠ r := by intro eq; subst q; omega
  have nzr : r ≠ 31#5 := by intro eq; subst r; exact (by decide : ¬ (6 ≤ (31#5).toNat ∧ (31#5).toNat ≤ 9)) hr
  simp [ARM64.put, ARM64.advanceTo, State.setPC, State.writeReg64, RegFile.write, RegFile.read, neq, nzr]

theorem ScanFrame.flags (base : Address) (i : Nat) (s : Machine) (v : PState) :
    ScanFrame s (flags base i s v) := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem ScanFrame.advanceTo (base : Address) (i : Nat) (s : Machine) :
    ScanFrame s (advanceTo base i s) := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem ScanFrame.reg {s t : Machine} (f : ScanFrame s t) (q : BitVec 5)
    (hq : q.toNat < 6 ∨ 9 < q.toNat) : reg t q = reg s q := by
  simp [ARM64.reg, State.readReg64, f.registers q hq]

theorem slot_address (b : Layout) (slot : Nat) :
    address b.state b.streamOffset + BitVec.ofNat 64 slot * 352 = b.stream slot := by
  unfold Layout.stream address streamSize
  change b.state + BitVec.ofNat 64 b.streamOffset + BitVec.ofNat 64 slot * BitVec.ofNat 64 352 = _
  rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem link_ne {p : Input} {b : Layout} (wf : WellFormed b p) {slot : Nat}
    (hs : slot < b.streamCount) :
    BitVec.ofNat 64 slot ≠ noSlot := by
  have := wf.streamsBounded
  intro eq
  have hn := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slot < 2^64 by omega)] at hn
  change slot = 18446744073709551615 at hn
  omega

theorem testLink {base stop : Address} {s : Machine}
    (ready : Ready base stop s) (pc : s.pc = site base 11) :
    ∃ t, Walk base stop [idle base 11, idle base 12] s t ∧ Ready base stop t ∧
      t.pc = site base (if reg s 6 = noSlot then 20 else 13) ∧
      reg t 6 = reg s 6 ∧ reg t 7 = reg s 7 ∧ ScanFrame s t := by
  let a := flags base 12 s (AddWithCarry64 (reg s 6) 1 false).2
  let j := if reg s 6 = noSlot then 20 else 13
  let t := advanceTo base j a
  have p0 : Walk base stop [idle base 11] s a :=
    stepMinusOne (a := 6) (i := 11) (by decide) rfl ready pc
  have p1 := stepCond (i := 12) (j := 20) (cc := .EQ) (delta := 32)
    (by decide) rfl (by decide) (show Ready base stop a from ready.flags 12 _) rfl
  have z : ConditionHolds .EQ a.pstate ↔ reg s 6 = noSlot := by
    change (AddWithCarry64 (reg s 6) 1 false).2.z = true ↔ _
    rw [minusOneZero, decide_eq_true_eq]
    rfl
  have next : (if ConditionHolds .EQ a.pstate then 20 else 13) = j := by
    by_cases h : reg s 6 = noSlot <;> simp [j, z]
  rw [next] at p1
  exact ⟨t, p0.append p1, (ready.flags 12 _).advanceTo j, rfl, rfl, rfl,
    (ScanFrame.flags base 12 s _).trans (ScanFrame.advanceTo base j a)⟩

theorem scanRow {base stop : Address} {s : Machine} {b : Layout} {input : Input}
    (wf : WellFormed b input) (ready : Ready base stop s) (pc : s.pc = site base 11)
    (regs : RunRegisters s b opened limit) (row : Flag) (next : Option Flag)
    (inTable : row.1 < b.streamCount) (cursor : reg s 6 = linkWord (some row))
    (idRead : s.mem.canRead (b.idWord row.1) 8 = true)
    (nextRead : s.mem.canRead (address (b.stream row.1) nextOffset) 8 = true)
    (pendingID : (s.mem.read64 (b.idWord row.1) = noID) ↔ row.2 = true)
    (nextWord : s.mem.read64 (address (b.stream row.1) nextOffset) = linkWord next) :
    ∃ t, Walk base stop (rowTrace base b row) s t ∧ Ready base stop t ∧
      t.pc = site base 11 ∧ reg t 6 = linkWord next ∧
      reg t 7 = (if row.2 then b.stream row.1 else reg s 7) ∧ ScanFrame s t := by
  obtain ⟨a, wa, readyA, pcA, cursorA, selectedA, fa⟩ := testLink ready pc
  have notEnd : reg s 6 ≠ noSlot := cursor ▸ link_ne wf inTable
  rw [if_neg notEnd] at pcA
  let b1 := put base 14 a 8 (b.stream row.1)
  have value : reg a 2 + reg a 6 * reg a 5 = b.stream row.1 := by
    rw [fa.reg 2 (by decide), cursorA, regs.table, fa.reg 5 (by decide), regs.stride, cursor]
    exact slot_address b row.1
  have w13 := stepMadd (i := 13) (d := 8) (a := 6) (b := 5) (c := 2)
    (by decide) rfl readyA pcA
  rw [value] at w13
  have fb1 : ScanFrame a b1 := ScanFrame.put base 14 a _ (by decide)
  have rb1 : Ready base stop b1 := readyA.put 14 8 _
  have slotB1 : reg b1 8 = b.stream row.1 := by change reg b1 8#5 = _; simp [b1]
  let idWord := s.mem.read64 (b.idWord row.1)
  let b2 := put base 15 b1 9 idWord
  have read14 : b1.mem.canRead (reg b1 8 + 32) 8 = true := by
    rw [slotB1, fb1.memory, fa.memory]
    exact idRead
  have w14 := stepLoad (i := 14) (d := 9) (r := 8) (off := 32)
    (by decide) rfl rb1 rfl read14
  have word14 : readWord b1 8 32 = idWord := by
    simp only [readWord, slotB1, fb1.memory, fa.memory]
    rfl
  rw [word14, slotB1] at w14
  have rb2 : Ready base stop b2 := rb1.put 15 9 _
  have slotB2 : reg b2 8 = b.stream row.1 := by
    change reg b2 8#5 = _
    simpa [b2] using slotB1
  have valueB2 : reg b2 9 = idWord := by change reg b2 9#5 = _; simp [b2]
  let b3 := flags base 16 b2 (AddWithCarry64 idWord 1 false).2
  have w15 := stepMinusOne (i := 15) (a := 9) (by decide) rfl rb2 rfl
  rw [valueB2] at w15
  have rb3 : Ready base stop b3 := rb2.flags 16 _
  have bit : ConditionHolds .NE b3.pstate ↔ row.2 = false := by
    change (!(AddWithCarry64 idWord 1 false).2.z) = true ↔ _
    rw [minusOneZero]
    simp [idWord, pendingID]
  have w16 := stepCond (i := 16) (j := 18) (cc := .NE) (delta := 8)
    (by decide) rfl (by decide) rb3 rfl
  have fb2 : ScanFrame b1 b2 := ScanFrame.put base 15 b1 _ (by decide)
  have fb3 : ScanFrame b2 b3 := ScanFrame.flags base 16 b2 _
  have selectedB3 : reg b3 7 = reg s 7 := by
    change reg b2 7#5 = _
    rw [show reg b2 7#5 = reg b1 7#5 by simp [b2],
      show reg b1 7#5 = reg a 7#5 by simp [b1]]
    exact selectedA
  have slotB3 : reg b3 8 = b.stream row.1 := slotB2
  have middle :
      ∃ c, Walk base stop ([idle base 16] ++ if row.2 then [idle base 17] else []) b3 c ∧
        Ready base stop c ∧ c.pc = site base 18 ∧ reg c 8 = b.stream row.1 ∧
        reg c 7 = (if row.2 then b.stream row.1 else reg s 7) ∧ ScanFrame b3 c := by
    cases hb : row.2
    · rw [if_pos (bit.mpr hb)] at w16
      exact ⟨advanceTo base 18 b3, w16, rb3.advanceTo 18, rfl, slotB3, selectedB3,
        ScanFrame.advanceTo base 18 b3⟩
    · have neq : ¬ ConditionHolds .NE b3.pstate := by simp [bit, hb]
      rw [if_neg neq] at w16
      let c1 := advanceTo base 17 b3
      have rc1 : Ready base stop c1 := rb3.advanceTo 17
      have w17 := stepMove (i := 17) (d := 7) (r := 8) (by decide) rfl rc1 rfl
      have value : reg c1 8 = b.stream row.1 := slotB3
      rw [value] at w17
      let c := put base 18 c1 7 (b.stream row.1)
      have sc : reg c 7 = b.stream row.1 := by change reg c 7#5 = _; simp [c]
      have ptr : reg c 8 = b.stream row.1 := by
        change reg c 8#5 = _
        simpa [c, c1] using slotB3
      exact ⟨c, w16.append w17, rc1.put 18 7 _, rfl, ptr, sc,
        (ScanFrame.advanceTo base 17 b3).trans (ScanFrame.put base 18 c1 _ (by decide))⟩
  obtain ⟨c, wc, rc, pcC, slotC, selC, fc⟩ := middle
  let d := put base 19 c 6 (linkWord next)
  let t := advanceTo base 11 d
  have fm := fa.trans (fb1.trans (fb2.trans (fb3.trans fc)))
  have canRead : c.mem.canRead (reg c 8 + 24) 8 = true := by
    rw [slotC, fm.memory]
    exact nextRead
  have w18 := stepLoad (i := 18) (d := 6) (r := 8) (off := 24) (by decide) rfl rc pcC canRead
  have word18 : readWord c 8 24 = linkWord next := by
    rw [readWord, slotC, fm.memory]
    exact nextWord
  rw [word18, slotC] at w18
  have rd : Ready base stop d := rc.put 19 6 _
  have w19 := stepBranch (i := 19) (j := 11) (delta := -32) (by decide) rfl (by decide) rd rfl
  refine ⟨t, ?_, rd.advanceTo 11, rfl, ?_, ?_,
    fm.trans ((ScanFrame.put base 19 c _ (by decide)).trans (ScanFrame.advanceTo base 11 d))⟩
  · simpa only [rowTrace, List.append_assoc] using
      wa.append (w13.append (w14.append (w15.append (wc.append (w18.append w19)))))
  · change reg d 6#5 = _
    simp [d]
  · change reg d 7#5 = _
    simpa [d] using selC

def FlagImage (b : Layout) (m : Memory) : List Flag → Prop
  | [] => True
  | row :: rest =>
    ((m.read64 (b.idWord row.1) = noID) ↔ row.2 = true) ∧
      m.read64 (address (b.stream row.1) nextOffset) = linkWord rest.head? ∧
      FlagImage b m rest

theorem RunRegisters.scanFrame {s t : Machine} {b : Layout} {opened limit : Nat}
    (h : RunRegisters s b opened limit) (f : ScanFrame s t) :
    RunRegisters t b opened limit :=
  ⟨(f.reg 1 (by decide)).trans h.conn, (f.reg 2 (by decide)).trans h.table,
    (f.reg 3 (by decide)).trans h.count, (f.reg 4 (by decide)).trans h.limit,
    (f.reg 5 (by decide)).trans h.stride⟩

theorem scanList {base stop : Address} {s : Machine} {b : Layout} {input : Input}
    (wf : WellFormed b input) (ready : Ready base stop s) (pc : s.pc = site base 11)
    (regs : RunRegisters s b opened limit) (links : List Flag) (old : Option Nat)
    (inTable : ∀ row ∈ links, row.1 < b.streamCount)
    (cursor : reg s 6 = linkWord links.head?)
    (selected : reg s 7 = selectedAddress b old)
    (idRead : ∀ row ∈ links, s.mem.canRead (b.idWord row.1) 8 = true)
    (nextRead : ∀ row ∈ links, s.mem.canRead (address (b.stream row.1) nextOffset) 8 = true)
    (agrees : FlagImage b s.mem links) :
    ∃ t, Walk base stop (scanTrace base b links) s t ∧ Ready base stop t ∧
      t.pc = site base 20 ∧ reg t 7 = selectedAddress b (scan old links) ∧ ScanFrame s t := by
  induction links generalizing s old with
  | nil =>
    obtain ⟨t, walk, rt, pt, _, chosen, frame⟩ := testLink ready pc
    have none : reg s 6 = noSlot := cursor
    rw [if_pos none] at pt
    exact ⟨t, walk, rt, pt, chosen.trans selected, frame⟩
  | cons row rest ih =>
    obtain ⟨idPending, nextID, remainder⟩ := agrees
    have hr : row ∈ row :: rest := List.mem_cons_self
    obtain ⟨a, wa, ra, pa, next, chosen, fa⟩ := scanRow wf ready pc regs row rest.head?
      (inTable row hr) cursor (idRead row hr) (nextRead row hr) idPending nextID
    let new := (pendingSlot row).or old
    have chosenNew : reg a 7 = selectedAddress b new := by
      rw [chosen, selected]
      cases bit : row.2 <;> simp [new, pendingSlot, bit, Option.or, selectedAddress]
    obtain ⟨t, wt, rt, pt, ct, ft⟩ := ih ra pa (regs.scanFrame fa) new
      (fun r hr => inTable r (List.mem_cons_of_mem row hr)) next chosenNew
      (fun r hr => by rw [fa.memory]; exact idRead r (List.mem_cons_of_mem row hr))
      (fun r hr => by rw [fa.memory]; exact nextRead r (List.mem_cons_of_mem row hr))
      (fa.memory.symm ▸ remainder)
    exact ⟨t, by simpa only [scanTrace, List.flatMap_cons, List.append_assoc] using wa.append wt,
      rt, pt, ct, fa.trans ft⟩

end Quic.AssignIDs.ARM64
