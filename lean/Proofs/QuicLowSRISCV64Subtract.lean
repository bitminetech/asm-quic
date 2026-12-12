import Proofs.QuicLowSRISCV64Run

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def subtractionEvents (p : Public) (i : Nat) : List Access :=
  [event p.entry 140, ⟨address p.entry 144, some (address p.buffer i, 1), none⟩,
   event p.entry 148, ⟨address p.entry 152, some (address p.entry (orderOffset + i), 1), none⟩,
   event p.entry 156, event p.entry 160, event p.entry 164,
   ⟨address p.entry 168, none, some (address p.buffer i, 1)⟩,
   event p.entry 172, event p.entry 176]

def subtractTrace (p : Public) : Nat → List Access
  | 0 => []
  | i+1 => subtractionEvents p i ++ subtractTrace p i

def subtractTrace_length (p : Public) (remaining : Nat) :
    (subtractTrace p remaining).length = 10 * remaining := by
  induction remaining with
  | zero => rfl
  | succ i ih => simp [subtractTrace, subtractionEvents, ih, Nat.mul_succ, Nat.add_comm]; omega

def lowerUnchanged (s : Guest) (t : RAMMachine) (n : Nat) : Prop :=
  ∀ i < n, s.machine.mem[(s.physicalAt (address s.buffer i)).toNat]? =
    t.mem[(s.physicalAt (address s.buffer i)).toNat]?

structure AtSubtract (l : Quic.Put24.Contract.Load .linuxRV) (s : Guest) (t : RAMMachine)
    (i : Nat) (carry : Bool) : Prop where
  atPC : t.regs.get? .PC = some (address l.actualEntry 140)
  buf : t.regs.get? .x10 = some s.buffer
  table : t.regs.get? .x11 = some (address l.actualEntry orderOffset)
  idx : t.regs.get? .x12 = some (BitVec.ofNat 64 i)
  borrow : t.regs.get? .x15 = some (BitVec.ofNat 64 carry.toNat)
  frame : ProtectedFrame s.footprint s.machine t
  unread : lowerUnchanged s t (i + 1)

theorem physicalDifferent {l s} (h : Loaded l s) (i j : Nat) (hi : i < 32)
    (hj : j < 32) (neq : i ≠ j) :
    (s.physicalAt (address s.buffer i)).toNat ≠ (address (s.physicalAt s.buffer) j).toNat := by
  rw [h.physicalBuffer i hi]
  intro same
  have equal : address (s.physicalAt s.buffer) i = address (s.physicalAt s.buffer) j :=
    BitVec.eq_of_toNat_eq same
  simp only [address] at equal
  have bits : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have ns := congrArg BitVec.toNat bits
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at ns
  exact neq ns

theorem initialUnread (s : Guest) (t : RAMMachine)
    (f : ProtectedFrame fullRAM s.machine t) : lowerUnchanged s t 32 :=
  fun _ _ => f.2 _ trivial

theorem storePreservesLower {l s} (h : Loaded l s) {t : RAMMachine} (i : Nat) (hi : i < 32)
    (b : BitVec 8) (known : lowerUnchanged s t (i + 1)) (pc : Address) :
    lowerUnchanged s (setPCs (patchRAM t (address (s.physicalAt s.buffer) i) b) pc) i := by
  intro j hj
  change _ = (patchRAM t (address (s.physicalAt s.buffer) i) b).mem[_]?
  rw [patchRAM_outside _ _ _ _ (physicalDifferent h j i (by omega) hi (by omega))]
  exact known j (by omega)

theorem borrowInstruction (x y : BitVec 8) (carry : Bool) :
    zero_extend (m := 64) (bool_to_bit (zopz0zI_s (byteDiff x y carry) 0)) =
      BitVec.ofNat 64 (byteBorrow x y carry).toNat := by
  rw [show zopz0zI_s (byteDiff x y carry) 0 = (byteDiff x y carry).slt 0 by
    simp [zopz0zI_s, BitVec.slt_eq_decide]]
  rw [byteBorrow_sign]
  cases byteBorrow x y carry <;> decide

theorem subtractContinue (i : Nat) (hi : i < 32) :
    condition .BGE (BitVec.ofNat 64 i - 1) 0 = decide (0 < i) := by
  have cast : ∀ j : Fin 32, condition .BGE (BitVec.ofNat 64 j.val - 1) 0 =
    decide (0 < j.val) := by decide +kernel
  exact cast ⟨i, hi⟩

private theorem subRegister {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {a b d : BitVec 5} {ra rb rd : Register}
    (dest : UsedReg d rd) (src1 : UsedReg a ra) (src2 : UsedReg b rb)
    (f : ProtectedFrame s.footprint s.machine t)
    (site : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .RTYPE (r b, r a, r d, .SUB)))
    (x y : Address) (rx : t.regs.get? ra = some (src1.width.symm ▸ x))
    (ry : t.regs.get? rb = some (src2.width.symm ▸ y)) :
    Executes [event l.actualEntry i] t
      (advance t rd (dest.width.symm ▸ (x-y)) (address l.actualEntry (i+4))) :=
  stepRegister h dest f site pc enc x y (x-y)
    (stagedReg src1 _ rx) (stagedReg src2 _ ry) rfl (.inr (.inl rfl))

private theorem addRegister {l s} (h : Loaded l s) {t : RAMMachine} {i : Nat}
    {a b d : BitVec 5} {ra rb rd : Register}
    (dest : UsedReg d rd) (src1 : UsedReg a ra) (src2 : UsedReg b rb)
    (f : ProtectedFrame s.footprint s.machine t)
    (site : i ∈ sites) (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (enc : expandedAt i = some (4, .RTYPE (r b, r a, r d, .ADD)))
    (x y : Address) (rx : t.regs.get? ra = some (src1.width.symm ▸ x))
    (ry : t.regs.get? rb = some (src2.width.symm ▸ y)) :
    Executes [event l.actualEntry i] t
      (advance t rd (dest.width.symm ▸ (x+y)) (address l.actualEntry (i+4))) :=
  stepRegister h dest f site pc enc x y (x+y)
    (stagedReg src1 _ rx) (stagedReg src2 _ ry) rfl (.inl rfl)

private theorem borrowRegister {l s t} (h : Loaded l s)
    (f : ProtectedFrame s.footprint s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry 164))
    (x y : BitVec 8) (carry : Bool)
    (known : t.regs.get? .x14 = some (byteDiff x y carry)) :
    Executes [event l.actualEntry 164] t
      (advance t .x15 (BitVec.ofNat 64 (byteBorrow x y carry).toNat)
        (address l.actualEntry 168)) :=
  stepRegister h UsedReg.x15 f (by decide) pc rfl (byteDiff x y carry) 0 _
    (stagedReg .x14 _ known) (readZero _) (borrowInstruction x y carry)
    (.inr (.inr (.inr rfl)))

theorem subtractRound {l s t i carry} (h : Loaded l s) (hi : i < 32)
    (start : AtSubtract l s t i carry) :
    let p := key l s
    let a := address s.buffer i
    let b := before s a
    let d := Comparison.order.table i
    let byte := (byteDiff d b carry).setWidth 8
    let nextCarry := byteBorrow d b carry
    ∃ u, Executes (subtractionEvents p i) t u ∧
      u.mem = (patchRAM t (address (s.physicalAt s.buffer) i) byte).mem ∧
      u.regs.get? .x10 = some s.buffer ∧ ProtectedFrame s.footprint s.machine u ∧
      (if 0 < i then AtSubtract l s u (i-1) nextCarry
       else u.regs.get? .PC = some (address l.actualEntry 180)) := by
  let base := l.actualEntry
  let a := address s.buffer i
  let b := before s a
  let d := Comparison.order.table i
  let idx := BitVec.ofNat 64 i
  let p := address (s.physicalAt s.buffer) i
  let table := address base orderOffset
  let tableAt := address base (orderOffset + i)
  let b64 := b.zeroExtend 64
  let d64 := d.zeroExtend 64
  let firstDiff := d64 - b64
  let incoming := BitVec.ofNat 64 carry.toNat
  let diff := byteDiff d b carry
  let byte := diff.setWidth 8
  let nextCarry := byteBorrow d b carry
  let nextVal := BitVec.ofNat 64 nextCarry.toNat
  let nextIdx := idx - 1
  let finish := address base (if 0 < i then 140 else 180)
  let t0 := t

  let t1 := advance t0 .x16 a (address base 144)
  have f1 : ProtectedFrame s.footprint s.machine t1 := writeFrame start.frame UsedReg.x16 a _
  let t2 := advance t1 .x13 b64 (address base 148)
  have f2 : ProtectedFrame s.footprint s.machine t2 := writeFrame f1 UsedReg.x13 b64 _
  let t3 := advance t2 .x17 tableAt (address base 152)
  have f3 : ProtectedFrame s.footprint s.machine t3 := writeFrame f2 UsedReg.x17 tableAt _
  let t4 := advance t3 .x14 d64 (address base 156)
  have f4 : ProtectedFrame s.footprint s.machine t4 := writeFrame f3 UsedReg.x14 d64 _
  let t5 := advance t4 .x14 firstDiff (address base 160)
  have f5 : ProtectedFrame s.footprint s.machine t5 := writeFrame f4 UsedReg.x14 firstDiff _
  let t6 := advance t5 .x14 diff (address base 164)
  have f6 : ProtectedFrame s.footprint s.machine t6 := writeFrame f5 UsedReg.x14 diff _
  let t7 := advance t6 .x15 nextVal (address base 168)
  have f7 : ProtectedFrame s.footprint s.machine t7 := writeFrame f6 UsedReg.x15 nextVal _
  let t8 := setPCs (patchRAM t7 p byte) (address base 172)
  have f8 : ProtectedFrame s.footprint s.machine t8 :=
    frame_trans f7 (frame_trans (frame_patch _ _ _ _ (h.bufferUnprotected i hi))
      (frameSetPCs _ _ _))
  let t9 := advance t8 .x12 nextIdx (address base 176)
  have f9 : ProtectedFrame s.footprint s.machine t9 := writeFrame f8 UsedReg.x12 nextIdx _
  let u := setPCs t9 finish
  have fu : ProtectedFrame s.footprint s.machine u := frame_trans f9 (frameSetPCs _ _ _)
  have update1 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x16) (known : t0.regs.get? q = some w) :
      t1.regs.get? q = some w :=
    (regAdvanceOther (r := .x16) t0 a (address base 144) hn hp hr).trans known
  have write1 : t1.regs.get? .x16 = some a :=
    regAdvanceSame (r := .x16) t0 a (address base 144) (by decide)
  have update2 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x13) (known : t1.regs.get? q = some w) :
      t2.regs.get? q = some w :=
    (regAdvanceOther (r := .x13) t1 b64 (address base 148) hn hp hr).trans known
  have write2 : t2.regs.get? .x13 = some b64 :=
    regAdvanceSame (r := .x13) t1 b64 (address base 148) (by decide)
  have update3 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x17) (known : t2.regs.get? q = some w) :
      t3.regs.get? q = some w :=
    (regAdvanceOther (r := .x17) t2 tableAt (address base 152) hn hp hr).trans known
  have write3 : t3.regs.get? .x17 = some tableAt :=
    regAdvanceSame (r := .x17) t2 tableAt (address base 152) (by decide)
  have update4 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x14) (known : t3.regs.get? q = some w) :
      t4.regs.get? q = some w :=
    (regAdvanceOther (r := .x14) t3 d64 (address base 156) hn hp hr).trans known
  have write4 : t4.regs.get? .x14 = some d64 :=
    regAdvanceSame (r := .x14) t3 d64 (address base 156) (by decide)
  have update5 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x14) (known : t4.regs.get? q = some w) :
      t5.regs.get? q = some w :=
    (regAdvanceOther (r := .x14) t4 firstDiff (address base 160) hn hp hr).trans known
  have write5 : t5.regs.get? .x14 = some firstDiff :=
    regAdvanceSame (r := .x14) t4 firstDiff (address base 160) (by decide)
  have update6 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x14) (known : t5.regs.get? q = some w) :
      t6.regs.get? q = some w :=
    (regAdvanceOther (r := .x14) t5 diff (address base 164) hn hp hr).trans known
  have write6 : t6.regs.get? .x14 = some diff :=
    regAdvanceSame (r := .x14) t5 diff (address base 164) (by decide)
  have update7 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x15) (known : t6.regs.get? q = some w) :
      t7.regs.get? q = some w :=
    (regAdvanceOther (r := .x15) t6 nextVal (address base 168) hn hp hr).trans known
  have write7 : t7.regs.get? .x15 = some nextVal :=
    regAdvanceSame (r := .x15) t6 nextVal (address base 168) (by decide)
  have update8 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (known : t7.regs.get? q = some w) :
      t8.regs.get? q = some w :=
    (regSetPCs (patchRAM t7 p byte) (address base 172) q hn hp).trans known
  have update9 {q : Register} {w : RegisterType q} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (hr : q ≠ .x12) (known : t8.regs.get? q = some w) :
      t9.regs.get? q = some w :=
    (regAdvanceOther (r := .x12) t8 nextIdx (address base 176) hn hp hr).trans known
  have write9 : t9.regs.get? .x12 = some nextIdx :=
    regAdvanceSame (r := .x12) t8 nextIdx (address base 176) (by decide)
  have r1 : Executes [event base 140] t0 t1 :=
    addRegister h .x16 .x10 .x12 start.frame (by decide) start.atPC rfl s.buffer idx start.buf start.idx
  have r2 : Executes [⟨address base 144, some (a, 1), none⟩] t1 t2 :=
    stepInputByte h f1 i hi (start.unread i (by omega)) .x16 .x13 write1
      (atAdvance _ _ _ _) (by decide) rfl
  have r3 : Executes [event base 148] t2 t3 := by
    have v := addRegister h UsedReg.x17 UsedReg.x11 UsedReg.x12 f2
      (i := 148) (by decide) (atAdvance _ _ _ _) rfl table idx (update2 (by decide) (by decide) (by decide) (update1 (by decide) (by decide) (by decide) start.table)) (update2 (by decide) (by decide) (by decide) (update1 (by decide) (by decide) (by decide) start.idx))
    rw [show table + idx = tableAt from nextAddress _ _ _] at v
    exact v
  have r4 : Executes [⟨address base 152, some (tableAt, 1), none⟩] t3 t4 := by
    have v := stepTableByte h f3 (32 + i) (by omega) (j := 152) UsedReg.x17 UsedReg.x14
      (by simpa only [tableAt, t3, orderOffset, halfOffset, ← Nat.add_assoc] using write3)
      (atAdvance _ _ _ _) (by decide) rfl
    simpa only [tableAt, orderOffset, halfOffset, ← Nat.add_assoc, t4, d64, d,
      Comparison.table, Comparison.strength, Nat.reduceAdd] using v
  have r5 : Executes [event base 156] t4 t5 :=
    subRegister h .x14 .x14 .x13 f4 (by decide) (atAdvance _ _ _ _) rfl d64 b64 write4 (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) write2))
  have r6 : Executes [event base 160] t5 t6 :=
    subRegister h .x14 .x14 .x15 f5 (by decide) (atAdvance _ _ _ _) rfl firstDiff incoming
      write5 (update5 (by decide) (by decide) (by decide) (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) (update2 (by decide) (by decide) (by decide) (update1 (by decide) (by decide) (by decide) start.borrow)))))
  have r7 : Executes [event base 164] t6 t7 :=
    borrowRegister h f6 (atAdvance _ _ _ _) d b carry write6
  have grant : OrdinaryByteWrite (put t7 .nextPC (address base 172)) a p := by
    have f := frame_trans f7 (frame_put _ t7 .nextPC (address base 172) (by simp [ScratchRegister]))
    exact h.stable.transportWrite _ _ a p f.1 f.2 (h.store i hi)
  have r8 : Executes [⟨address base 168, none, some (a, 1)⟩] t7 t8 :=
    stepByteStore h f7 (by decide) (atAdvance _ _ _ _) rfl a p diff
      (UsedReg.x16.read _ _ (update7 (by decide) (by decide) (by decide) (update6 (by decide) (by decide) (by decide) (update5 (by decide) (by decide) (by decide) (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) (update2 (by decide) (by decide) (by decide) write1))))))) (stagedReg .x16 _ (update7 (by decide) (by decide) (by decide) (update6 (by decide) (by decide) (by decide) (update5 (by decide) (by decide) (by decide) (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) (update2 (by decide) (by decide) (by decide) write1)))))))
      (stagedReg .x14 _ (update7 (by decide) (by decide) (by decide) write6)) grant
  have r9 : Executes [event base 172] t8 t9 := by
    have v := stepAdd h UsedReg.x12 f8 (i := 172) (by decide) (atSetPCs _ _) rfl idx
      (stagedReg .x12 _ (update8 (by decide) (by decide) (update7 (by decide) (by decide) (by decide) (update6 (by decide) (by decide) (by decide) (update5 (by decide) (by decide) (by decide) (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) (update2 (by decide) (by decide) (by decide) (update1 (by decide) (by decide) (by decide) start.idx)))))))))
    have eq : idx + sign_extend (m := 64) (-1 : BitVec 12) = nextIdx := by
      change idx + -(1 : BitVec 64) = idx - 1
      rw [BitVec.sub_eq_add_neg]
    erw [eq] at v
    exact v
  have target : address base 176 + sign_extend (m := 64) (-36#13) = address base 140 := by
    change (base + 176#64) + (-36#64) = base + 140#64
    simp only [BitVec.add_assoc]
    rw [show 176#64 + (-36#64) = 140#64 by decide]
  have r10 : Executes [event base 176] t9 u := by
    have v := stepBranch h f9 (by decide) (atAdvance _ _ _ _) rfl (by decide) target
      0 nextIdx (readZero _) (stagedReg .x12 _ write9) (decide (0 < i)) (subtractContinue i hi)
    simpa only [base, u, finish, decide_eq_true_eq, apply_ite (address l.actualEntry), Nat.reduceAdd] using v
  have assembled := r1.append (r2.append (r3.append (r4.append (r5.append
    (r6.append (r7.append (r8.append (r9.append r10))))))))
  have keep {{q : Register}} {{w : RegisterType q}} (hn : q ≠ .nextPC)
      (hp : q ≠ .PC) (known : t9.regs.get? q = some w) : u.regs.get? q = some w :=
    (regSetPCs t9 finish q hn hp).trans known
  have buf := keep (by decide) (by decide) (update9 (by decide) (by decide) (by decide) (update8 (by decide) (by decide) (update7 (by decide) (by decide) (by decide) (update6 (by decide) (by decide) (by decide) (update5 (by decide) (by decide) (by decide) (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) (update2 (by decide) (by decide) (by decide) (update1 (by decide) (by decide) (by decide) start.buf)))))))))
  refine ⟨u, ?_, rfl, buf, fu, ?_⟩
  · simpa only [subtractionEvents, key] using assembled
  · dsimp only
    split
    · rename_i positive
      have eq : nextIdx = BitVec.ofNat 64 (i - 1) := by
        cases i with
        | zero => omega
        | succ i => simp [nextIdx, idx, BitVec.ofNat_add]; bv_omega
      refine ⟨?_, buf, keep (by decide) (by decide) (update9 (by decide) (by decide) (by decide) (update8 (by decide) (by decide) (update7 (by decide) (by decide) (by decide) (update6 (by decide) (by decide) (by decide) (update5 (by decide) (by decide) (by decide) (update4 (by decide) (by decide) (by decide) (update3 (by decide) (by decide) (by decide) (update2 (by decide) (by decide) (by decide) (update1 (by decide) (by decide) (by decide) start.table))))))))), ?_,
        keep (by decide) (by decide) (update9 (by decide) (by decide) (by decide) (update8 (by decide) (by decide) write7)), fu, ?_⟩
      · simpa only [u, finish, positive, if_true] using atSetPCs t9 finish
      · rw [← eq]
        exact keep (by decide) (by decide) write9
      · have un := storePreservesLower h i hi byte start.unread (address base 172)
        simpa only [show i-1+1 = i by omega] using un
    · rename_i zero
      simpa only [u, finish, zero, if_false] using atSetPCs t9 finish

end Quic.LowS.RISCV64
