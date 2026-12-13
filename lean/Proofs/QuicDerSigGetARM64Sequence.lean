import Proofs.QuicDerSigGetARM64Header

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)
open Quic.DerIntGet.ARM64 (compare32 compare64 ne64 r32 r64)

private theorem tagCompare (octet : BitVec 8) :
    ConditionHolds .NE (compare32 (octet.zeroExtend 32) 48) = decide (octet.toNat ≠ 48) := by
  have eq : ConditionHolds .EQ (compare32 (octet.zeroExtend 32) 48) =
      decide (octet.toNat = 48) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, compare32, AddWithCarry32, ← BitVec.toNat_inj,
      BitVec.toNat_setWidth]
    have bound := octet.isLt
    omega
  change (!ConditionHolds .EQ (compare32 (octet.zeroExtend 32) 48)) = _
  rw [eq]
  by_cases h : octet.toNat = 48 <;> simp [h]

structure HeaderRegisters (s t : State) : Prop where
  mem : t.mem = s.mem
  sp : t.sp = s.sp
  live : t.status = s.status
  unchanged : ∀ i : BitVec 5, i ≠ 10 → i ≠ 11 → t.regs.read i = s.regs.read i

theorem tagGate {base integer : Address} {s : State} (image : HasImage base s.mem)
    (atStart : s.pc = address base 60) (live : s.status = .Running)
    (read : s.mem.canRead (r64 s .x0) 1 = true) :
    ∃ t, StableExecutes base integer
      [⟨address base 60, some (r64 s .x0, 1), none⟩, ⟨address base 64, none, none⟩,
        ⟨address base 68, none, none⟩] s t ∧ HeaderRegisters s t ∧
      t.pc = address base (if (s.mem.read8 (r64 s .x0)).toNat = 48 then 72 else 188) := by
  let a := scalar base s 15
  let b := scalar base a 16
  let t := scalar base b 17
  have grant : allowed s 15 := by
    change s.mem.canRead (address (r64 s .x0) 0) 1 = true
    rwa [Quic.DerIntGet.address_zero]
  have one := step (integer := integer) image ⟨15, by decide⟩ atStart grant live
  have two := step (integer := integer) (s := a) image ⟨16, by decide⟩ (by rfl) trivial live
  have three := step (integer := integer) (s := b) image ⟨17, by decide⟩ (by rfl) trivial live
  have run := appendStable one (appendStable two three)
  change StableExecutes base integer [observe (instructions[15]'(by decide)) s,
    observe (instructions[16]'(by decide)) a, observe (instructions[17]'(by decide)) b] s t at run
  have trace : [observe (instructions[15]'(by decide)) s,
      observe (instructions[16]'(by decide)) a, observe (instructions[17]'(by decide)) b] =
      [⟨address base 60, some (r64 s .x0,1), none⟩, ⟨address base 64, none, none⟩,
        ⟨address base 68, none, none⟩] := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, atStart]
    change [Access.mk (address base 60) (some (r64 s .x0 + 0#64, 1)) none, _, _] = _
    rw [BitVec.add_zero]
    rfl
  rw [trace] at run
  have check : ConditionHolds .NE b.pstate = decide ((s.mem.read8 (r64 s .x0)).toNat ≠ 48) := by
    have width : r32 a .x10 = (s.mem.read8 (r64 s .x0)).zeroExtend 32 := by
      simp [a, scalar, r32, State.readReg32, State.readReg64, State.setPC, State.writeReg64,
        RegFile.read, RegFile.write, BitVec.setWidth_setWidth_of_le]
    change ConditionHolds .NE (compare32 (r32 a .x10) 48) = _
    rw [width, tagCompare]
  have alternatives : t =
      if (s.mem.read8 (r64 s .x0)).toNat = 48 then b.setPC (address base 72)
      else b.setPC (address base 188) := by
    by_cases good : (s.mem.read8 (r64 s .x0)).toNat = 48 <;> simp [t, scalar, check, good]
  refine ⟨t, run, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · intro i h10 _
    have diff : i ≠ 10#5 := h10
    rw [alternatives]
    split <;> simp [b, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, diff]
  · rw [alternatives]
    split <;> rfl

theorem lengthGate {base integer : Address} {s : State} {count : Nat}
    (image : HasImage base s.mem) (atStart : s.pc = address base 72) (live : s.status = .Running)
    (read : s.mem.canRead (address (r64 s .x0) 1) 1 = true)
    (n : (r64 s .x9).toNat = count) (min : 2 ≤ count) :
    ∃ t, StableExecutes base integer
      [⟨address base 72, some (address (r64 s .x0) 1, 1), none⟩,
        ⟨address base 76, none, none⟩, ⟨address base 80, none, none⟩, ⟨address base 84, none, none⟩] s t ∧
      HeaderRegisters s t ∧
      t.pc = address base (if (s.mem.read8 (address (r64 s .x0) 1)).toNat = count - 2 then 88 else 188) := by
  let a := scalar base s 18
  let b := scalar base a 19
  let c := scalar base b 20
  let t := scalar base c 21
  have one := step (integer := integer) image ⟨18, by decide⟩ atStart
    (show allowed s 18 from read) live
  have two := step (integer := integer) (s := a) image ⟨19, by decide⟩ (by rfl) trivial live
  have three := step (integer := integer) (s := b) image ⟨20, by decide⟩ (by rfl) trivial live
  have four := step (integer := integer) (s := c) image ⟨21, by decide⟩ (by rfl) trivial live
  have run := appendStable one (appendStable two (appendStable three four))
  change StableExecutes base integer [observe (instructions[18]'(by decide)) s,
    observe (instructions[19]'(by decide)) a, observe (instructions[20]'(by decide)) b,
    observe (instructions[21]'(by decide)) c] s t at run
  have trace : [observe (instructions[18]'(by decide)) s, observe (instructions[19]'(by decide)) a,
      observe (instructions[20]'(by decide)) b, observe (instructions[21]'(by decide)) c] =
        [⟨address base 72, some (address (r64 s .x0) 1, 1), none⟩, ⟨address base 76, none, none⟩,
          ⟨address base 80, none, none⟩, ⟨address base 84, none, none⟩] := by
    simp only [instructions, List.getElem_cons_succ, List.getElem_cons_zero, observe,
      Quic.DerIntGet.ARM64.observe, evalAddrMode, atStart]
    rfl
  rw [trace] at run
  have octet : (r64 b .x10).toNat = (s.mem.read8 (address (r64 s .x0) 1)).toNat := by
    change ((s.mem.read8 (address (r64 s .x0) 1)).zeroExtend 64).toNat = _
    exact Quic.DerIntGet.ARM64.byteWord _
  have size : (r64 b .x11).toNat = count - 2 := by
    change (r64 s .x9 - 2#64).toNat = _
    have le : 2#64 ≤ r64 s .x9 := by
      change 2 ≤ (r64 s .x9).toNat
      rwa [n]
    rw [BitVec.toNat_sub_of_le le, n]
    rfl
  have check : ConditionHolds .NE c.pstate =
      decide ((s.mem.read8 (address (r64 s .x0) 1)).toNat ≠ count - 2) := by
    change ConditionHolds .NE (compare64 (r64 b .x10) (r64 b .x11)) = _
    rw [ne64, octet, size]
  have alternatives : t =
      if (s.mem.read8 (address (r64 s .x0) 1)).toNat = count - 2 then c.setPC (address base 88)
      else c.setPC (address base 188) := by
    by_cases good : (s.mem.read8 (address (r64 s .x0) 1)).toNat = count - 2 <;>
      simp [t, scalar, check, good]
  refine ⟨t, run, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · rw [alternatives]
    split <;> rfl
  · intro i h10 h11
    have diff10 : i ≠ 10#5 := h10
    have diff11 : i ≠ 11#5 := h11
    rw [alternatives]
    split <;> simp [c, b, a, scalar, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, diff10, diff11]
  · rw [alternatives]
    split <;> rfl

open Quic.DerIntGet (region)
open Quic.DerIntGet.ARM64 (ByteFrame)
open Quic.Put24.Contract (Load)

def tagTrace (p : Public) : List Access :=
  [⟨address p.entry 60, some (p.input, 1), none⟩,
   ⟨address p.entry 64, none, none⟩, ⟨address p.entry 68, none, none⟩]

def lengthTrace (p : Public) : List Access :=
  [⟨address p.entry 72, some (address p.input 1, 1), none⟩,
   ⟨address p.entry 76, none, none⟩, ⟨address p.entry 80, none, none⟩,
   ⟨address p.entry 84, none, none⟩]

theorem sequenceGate {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {s : State} (ready : ArgsSaved g.state s) (pc : s.pc = address l.actualEntry 60)
    (count : (r64 s .x9).toNat = (key (os := os) l g.state).count)
    (minimum : 8 ≤ (key (os := os) l g.state).count)
    (frame : ByteFrame (key (os := os) l g.state).stackWritable.Contains g.state.mem s.mem) :
    let p := key (os := os) l g.state
    let tagOk := (p.bytes[0]?.getD 0).toBitVec.toNat = 48
    let lengthOk := (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2
    ∃ t, StableExecutes l.actualEntry (integerActual l)
      (tagTrace p ++ if tagOk then lengthTrace p else []) s t ∧
      HeaderRegisters s t ∧ t.pc = address p.entry (if tagOk ∧ lengthOk then 88 else 188) := by
  let p := key (os := os) l g.state
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have stack : p.stack os.profile = p.stackWritable := by simp [Public.stack, Public.stackWritable, size]
  have apart : p.stackWritable.Disjoint (region p.input g.extents.input) := by
    rw [← stack]
    exact h.geometry.exclusive _ (by simp [p]) _ (by simp [p])
  have valid : (region p.input g.extents.input).Valid := h.geometry.valid _ (by simp [p])
  have read (j : Nat) (hj : j < p.count) :
      s.mem.canRead (address p.input j) 1 = true ∧
        s.mem.read8 (address p.input j) = (p.bytes[j]?.getD 0).toBitVec := by
    have ext := Nat.lt_of_lt_of_le hj h.geometry.declared.1
    refine ⟨?_, ?_⟩
    · rw [ready.mem]
      exact savedArgsReadable _ (h.inputReadable j ext)
    · rw [frame.read8 (fun onStack => apart _ onStack
        (Quic.DerIntGet.contains_of_index _ valid ext))]
      have jbytes : j < p.bytes.length := by rwa [h.geometry.captured]
      rw [List.getElem?_eq_getElem jbytes, Option.getD_some]
      exact congrArg UInt8.toBitVec (Quic.DerIntGet.slice_get g.state.mem.read8 p.input p.count j hj).symm
  have input : r64 s .x0 = p.input := ready.unchanged 0 (by decide) (by decide)
  have img := wrapperImageOfFrame h (frame.mono (Q := LocalWrites p g.extents) (fun _ => Or.inl))
  obtain ⟨a, run, preserved, route⟩ := tagGate (integer := integerActual l) img pc ready.live (by
    rw [input]
    simpa only [Quic.DerIntGet.address_zero] using (read 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) minimum)).1)
  rw [input] at run route
  have tag := (read 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) minimum)).2
  rw [Quic.DerIntGet.address_zero] at tag
  rw [tag] at route
  change StableExecutes l.actualEntry (integerActual l) (tagTrace p) s a at run
  change ∃ t, StableExecutes l.actualEntry (integerActual l)
    (tagTrace p ++ if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 then lengthTrace p else []) s t ∧
    HeaderRegisters s t ∧ t.pc = address p.entry
      (if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 ∧
          (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2 then 88 else 188)
  by_cases good : (p.bytes[0]?.getD 0).toBitVec.toNat = 48
  · have inA : r64 a .x0 = p.input :=
      (preserved.unchanged 0 (by decide) (by decide)).trans input
    have countA : (r64 a .x9).toNat = p.count := by
      change (a.regs.read 9).toNat = p.count
      rw [preserved.unchanged 9 (by decide) (by decide)]
      exact count
    have imgA : HasImage l.actualEntry a.mem := preserved.mem.symm ▸ img
    obtain ⟨t, next, keep, exit⟩ := lengthGate (integer := integerActual l) imgA
      (by simpa only [if_pos good] using route) (preserved.live.trans ready.live)
      (by rw [inA, preserved.mem]; exact (read 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) minimum)).1) countA (Nat.le_trans (by decide : 2 ≤ 8) minimum)
    rw [inA, preserved.mem, (read 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) minimum)).2] at exit
    rw [inA] at next
    change StableExecutes l.actualEntry (integerActual l) (lengthTrace p) a t at next
    refine ⟨t, ?_, ⟨keep.mem.trans preserved.mem, keep.sp.trans preserved.sp,
      keep.live.trans preserved.live, fun i a b => (keep.unchanged i a b).trans
        (preserved.unchanged i a b)⟩, ?_⟩
    · simpa only [if_pos good] using appendStable run next
    · simpa only [good, true_and] using exit
  · refine ⟨a, ?_, preserved, ?_⟩
    · simpa only [if_neg good, List.append_nil] using run
    · simpa only [good, false_and, if_false] using route

abbrev sequencePassed (p : Public) : Prop :=
  (p.bytes[0]?.getD 0).toBitVec.toNat = 48 ∧
    (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2

def headerTrace (p : Public) : List Access :=
  stackTrace p ++ capacityTrace p ++ argTrace p ++ countTrace p ++
    if p.count < 8 ∨ 72 < p.count then []
    else tagTrace p ++ if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 then lengthTrace p else []

structure HeaderReady (s t : State) (p : Public) : Prop where
  sp : t.sp = s.sp - 80
  mem : t.mem = savedArgs s
  live : t.status = .Running
  count : (r64 t .x9).toNat = p.count
  unchanged : ∀ i : BitVec 5, i ≠ 29 → i ≠ 9 → i ≠ 10 → i ≠ 11 →
    t.regs.read i = s.regs.read i

theorem validCapacityHeader {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (found : 8 ≤ (key (os := os) l g.state).foundCapacity)
    (signature : 64 ≤ (key (os := os) l g.state).signatureCapacity) :
    let p := key (os := os) l g.state
    ∃ t, StableExecutes l.actualEntry (integerActual l) (headerTrace p) g.state t ∧
      HeaderReady g.state t p ∧ ByteFrame p.stackWritable.Contains g.state.mem t.mem ∧
      t.pc = address p.entry
        (if p.count < 8 ∨ 72 < p.count then 188 else if sequencePassed p then 88 else 188) := by
  let p := key (os := os) l g.state
  have foundOk : ¬p.foundCapacity < 8 := Nat.not_lt.mpr found
  have signatureOk : ¬p.signatureCapacity < 64 := Nat.not_lt.mpr signature
  obtain ⟨a, runA, readyA, pcA, frameA⟩ := capacityPrefix h
  have capacity : ¬(p.foundCapacity < 8 ∨ p.signatureCapacity < 64) :=
    fun h => h.elim foundOk signatureOk
  change a.pc = address p.entry (4 * capacitySite p) at pcA
  obtain ⟨b, runB, readyB, pcB, frameB⟩ := saveArgs h readyA
    (by simpa only [capacitySite, if_neg capacity] using pcA) frameA
  obtain ⟨c, runC, readyC, pcC, count, mem⟩ := countGate h readyB pcB frameB
  change c.pc = address p.entry (countEnd p) at pcC
  have run := appendStable (appendStable runA runB) runC
  have frameC : ByteFrame p.stackWritable.Contains g.state.mem c.mem := mem.symm ▸ frameB
  change ∃ t, StableExecutes l.actualEntry (integerActual l) (headerTrace p) g.state t ∧
    HeaderReady g.state t p ∧ ByteFrame p.stackWritable.Contains g.state.mem t.mem ∧
    t.pc = address p.entry
      (if p.count < 8 ∨ 72 < p.count then 188 else if sequencePassed p then 88 else 188)
  by_cases bounded : p.count < 8 ∨ 72 < p.count
  · refine ⟨c, ?_, ⟨readyC.sp, readyC.mem, readyC.live, count,
        fun j n29 n9 _ _ => readyC.unchanged j n29 n9⟩, frameC, ?_⟩
    · simpa only [headerTrace, if_pos bounded, List.append_nil] using run
    · simpa only [countEnd, if_pos bounded] using pcC
  · have enough : 8 ≤ p.count := Nat.le_of_not_gt (fun short => bounded (Or.inl short))
    obtain ⟨t, last, keep, exit⟩ := sequenceGate h readyC
      (by simpa only [countEnd, if_neg bounded] using pcC) count enough frameC
    refine ⟨t, ?_, ⟨keep.sp.trans readyC.sp, keep.mem.trans readyC.mem,
      keep.live.trans readyC.live, ?_, fun j n29 n9 n10 n11 =>
        (keep.unchanged j n10 n11).trans (readyC.unchanged j n29 n9)⟩,
      keep.mem.symm ▸ frameC, ?_⟩
    · simpa only [headerTrace, if_neg bounded] using appendStable run last
    · change (t.regs.read 9).toNat = p.count
      rw [keep.unchanged 9 (by decide) (by decide)]
      exact count
    · simpa only [if_neg bounded, sequencePassed] using exit

end Quic.DerSigGet.ARM64
