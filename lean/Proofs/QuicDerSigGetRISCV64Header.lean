import Proofs.QuicDerSigGetRISCV64Finish

set_option maxRecDepth 1000000
set_option maxHeartbeats 600000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero region callReturn)
open Quic.DerIntGet.RISCV64 (r Assignment GPR Resolved operandIndex rvOperand branchTest)

def saveArgsTrace (p : Public) : List Access :=
  [writeAt p.entry 32 (stackSlot p 5) 8, writeAt p.entry 36 (stackSlot p 6) 8,
   writeAt p.entry 40 (stackSlot p 7) 8]

structure SavedArgs (p : Public) (g : Invocation) (s : RAMMachine) : Prop where
  input : savedWord p g s 5 = p.input
  found : savedWord p g s 6 = p.found
  signature : savedWord p g s 7 = p.signature
  link : savedWord p g s 8 = p.continuation

theorem SavedArgs.mem {p g s t} (a : SavedArgs p g s) (same : t.mem = s.mem) :
    SavedArgs p g t :=
  ⟨(liveWord_mem same).trans a.input, (liveWord_mem same).trans a.found,
    (liveWord_mem same).trans a.signature, (liveWord_mem same).trans a.link⟩

theorem saveArgs {l g s f} (a : Stage l g s 32 f (callReturn l)) (h : Loaded l g)
    (saved : SavedEntry (key l g) g s f) :
    let p := key l g
    ∃ t, Executes (saveArgsTrace p) s t ∧ Stage l g t 44 f (callReturn l) ∧
      SavedArgs p g t ∧ ByteFrame g p.stackWritable.Contains s t := by
  let p := key l g
  obtain ⟨u, saveInput, a36, frameU, input, keepU⟩ :=
    a.storeStack h 10 5 (by decide) p.input (by decide) rfl saved.sp (fun next => by
      rw [← saved.input]; exact (a.regs.stage next).at .x10)
  obtain ⟨v, saveFound, a40, frameV, found, keepV⟩ :=
    a36.storeStack h 12 6 (by decide) p.found (by decide) rfl saved.sp (fun next => by
      rw [← saved.found]; exact (a36.regs.stage next).at .x12)
  obtain ⟨t, saveSig, a44, frameT, signature, keepT⟩ :=
    a40.storeStack h 13 7 (by decide) p.signature (by decide) rfl saved.sp (fun next => by
      rw [← saved.signature]; exact (a40.regs.stage next).at .x13)
  exact ⟨t, saveInput.append (saveFound.append saveSig), a44,
    ⟨(keepT 5 (by decide) (by decide)).trans ((keepV 5 (by decide) (by decide)).trans input),
      (keepT 6 (by decide) (by decide)).trans found, signature,
      (keepT 8 (by decide) (by decide)).trans
        ((keepV 8 (by decide) (by decide)).trans ((keepU 8 (by decide) (by decide)).trans saved.savedLink))⟩,
    (frameU.trans frameV).trans frameT⟩

def countTrace (p : Public) : List Access :=
  [readAt p.entry 44 p.bounds 8, event p.entry 48, event p.entry 52] ++
    if p.count < 8 then [] else [event p.entry 56, event p.entry 60]

def badCount (p : Public) : Prop := p.count < 8 ∨ 72 < p.count
instance (p : Public) : Decidable (badCount p) := inferInstanceAs (Decidable (_ ∨ _))

structure HeaderRegisters (p : Public) (f : Assignment) : Prop where
  stack : f .x2 = frameAddress p
  input : f .x10 = p.input
  signature : f .x13 = p.signature
  count : f .x5 = BitVec.ofNat 64 p.count

theorem countGate {l g s f link} (a : Stage l g s 44 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (input : f .x10 = (key l g).input)
    (bounds : f .x11 = (key l g).bounds) (signature : f .x13 = (key l g).signature) :
    let p := key l g
    ∃ t f', Executes (countTrace p) s t ∧ Stage l g t (if badCount p then 192 else 64) f' link ∧
      HeaderRegisters p f' ∧ t.mem = s.mem := by
  let p := key l g
  change ∃ t f', Executes (countTrace p) s t ∧ Stage l g t (if badCount p then 192 else 64) f' link ∧
    HeaderRegisters p f' ∧ t.mem = s.mem
  obtain ⟨u, countRead, a48, memU⟩ := a.loadBounds h 0 (by decide) (by decide) rfl bounds
  let size := word g p.bounds
  change Executes [readAt p.entry 44 (address p.bounds 0) 8] s u at countRead
  rw [address_zero] at countRead
  change Stage l g u 48 (f.set .x5 (word g (address p.bounds 0))) link at a48
  rw [address_zero] at a48
  change Stage l g u 48 (f.set .x5 size) link at a48
  obtain ⟨v, min, a52, memV⟩ := a48.add' h .x6 none 8 8 (by decide) rfl rfl
  have sizeWord : BitVec.ofNat 64 p.count = size := by change BitVec.ofNat 64 size.toNat = size; simp
  let low := if p.count < 8 then 192 else 56
  have onLow : (if branchTest .BLTU size 8 then 192 else 56) = low := by
    change (if decide (p.count < 8) then 192 else 56) = _
    by_cases sh : p.count < 8 <;> simp [low, sh]
  have lowTest : (if branchTest .BLTU
      (rvOperand ((f.set .x5 size).set .x6 8) (some .x5))
      (rvOperand ((f.set .x5 size).set .x6 8) (some .x6)) then 192 else 52+4) = low :=
    onLow
  obtain ⟨w, lowCheck, aw, memW⟩ := a52.branch' h (some .x5) (some .x6) low .small lowTest
  let f' := (f.set .x5 size).set .x6 8
  have registers : HeaderRegisters p f' := ⟨sp, input, signature, sizeWord.symm⟩
  have start := countRead.append (min.append lowCheck)
  have same := memW.trans (memV.trans memU)
  by_cases small : p.count < 8
  · have stage : Stage l g w 192 f' link := by simpa only [low, if_pos small] using aw
    refine ⟨w, f', ?_, by simpa only [badCount, small, true_or, if_true] using stage, registers, same⟩
    simp only [countTrace, if_pos small, List.append_nil]
    exact start
  · have stage : Stage l g w 56 f' link := by simpa only [low, if_neg small] using aw
    obtain ⟨x, max, a60, memX⟩ := stage.add' h .x6 none 72 72 (by decide) rfl rfl
    have onHigh : (if branchTest .BLTU 72 size then 192 else 64) = (if badCount p then 192 else 64) := by
      change (if decide (72 < p.count) then 192 else 64) = _
      by_cases tooLarge : 72 < p.count <;> simp [badCount, small, tooLarge]
    obtain ⟨t, highCheck, atEnd, memT⟩ := a60.branch' h (some .x6) (some .x5) _ .large onHigh
    refine ⟨t, f'.set .x6 72, ?_, atEnd, ⟨registers.stack, registers.input, registers.signature, sizeWord.symm⟩,
      memT.trans (memX.trans same)⟩
    simp only [countTrace, if_neg small]
    exact start.append (max.append highCheck)


def tagTrace (p : Public) : List Access :=
  [readAt p.entry 64 p.input 1, event p.entry 68, event p.entry 72]

def lengthTrace (p : Public) : List Access :=
  [readAt p.entry 76 (address p.input 1) 1, event p.entry 80, event p.entry 84]

def tagPassed (p : Public) : Prop := (p.bytes[0]?.getD 0).toBitVec.toNat = 48
instance (p : Public) : Decidable (tagPassed p) := inferInstanceAs (Decidable (_ = _))

def sequencePassed (p : Public) : Prop :=
  tagPassed p ∧ (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2

instance (p : Public) : Decidable (sequencePassed p) := inferInstanceAs (Decidable (_ ∧ _))

def octet (p : Public) (j : Nat) : Address := (p.bytes[j]?.getD 0).toBitVec.zeroExtend 64

def sequenceTrace (p : Public) : List Access :=
  tagTrace p ++ if tagPassed p then lengthTrace p else []

theorem Stage.input' {l g s i f link imm dst q} (a : Stage l g s i f link) (h : Loaded l g)
    (site : InputAt i imm dst q) (j : Nat) (hi : j < (key l g).count)
    (ptr : f .x10 + sign_extend (m := 64) imm = address (key l g).input j) :
    ∃ t, Executes [readAt l.actualEntry i (address (key l g).input j) 1] s t ∧
      Stage l g t (i+4) (f.set .x6 (octet (key l g) j)) link ∧ t.mem = s.mem := by
  let p := key l g
  have atJ : j < p.bytes.length := by rw [h.geometry.captured]; exact hi
  have value : octet p j = (liveByte g g.machine (address p.input j)).zeroExtend 64 := by
    unfold octet
    rw [List.getElem?_eq_getElem atJ, Option.getD_some]
    have sliced : p.bytes[j] = UInt8.ofBitVec (liveByte g g.machine (address p.input j)) :=
      Quic.DerIntGet.slice_get _ _ _ _ hi
    rw [sliced]
  rw [value]
  exact ⟨_, a.input h site j (Nat.lt_of_lt_of_le hi h.geometry.declared.1) ptr⟩

theorem octetNat (p : Public) (j : Nat) : (octet p j).toNat = (p.bytes[j]?.getD 0).toBitVec.toNat := by
  unfold octet BitVec.zeroExtend
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_trans (BitVec.isLt _) (by decide : 2^8 < 2^64)

private theorem bneOctet (a b : Address) : (a != b) = decide (a.toNat ≠ b.toNat) := by
  by_cases eq : a = b
  · simp [eq]
  · have ne : a.toNat ≠ b.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    simp [eq, ne]

theorem sequenceGate {l g s f link} (a : Stage l g s 64 f link) (h : Loaded l g)
    (ready : HeaderRegisters (key l g) f)
    (bounds : let p := key l g; 8 ≤ p.count ∧ p.count ≤ 72) :
    let p := key l g
    ∃ t f', Executes (sequenceTrace p) s t ∧ Stage l g t (if sequencePassed p then 88 else 192) f' link ∧
      HeaderRegisters p f' ∧ t.mem = s.mem := by
  let p := key l g
  change ∃ t f', Executes (sequenceTrace p) s t ∧
    Stage l g t (if sequencePassed p then 88 else 192) f' link ∧ HeaderRegisters p f' ∧ t.mem = s.mem
  have countMin : 8 ≤ p.count := bounds.1
  have countMax : p.count ≤ 72 := bounds.2
  obtain ⟨u, tagRead, a68, memU⟩ := a.input' h .tag 0 (by omega) (by
    rw [ready.input, address_zero]
    exact BitVec.add_zero _)
  change Executes [readAt p.entry 64 (address p.input 0) 1] s u at tagRead
  rw [address_zero] at tagRead
  change Stage l g u 68 (f.set .x6 (octet p 0)) link at a68
  obtain ⟨v, tagConst, a72, memV⟩ := a68.add' h .x7 none 48 48 (by decide) rfl rfl
  let tagDst := if tagPassed p then 76 else 192
  have tagTest : branchTest .BNE (octet p 0) 48 = decide (¬ tagPassed p) := by
    unfold branchTest tagPassed
    rw [bneOctet, octetNat]
    rfl
  have route : (if branchTest .BNE (octet p 0) 48 then 192 else 76) = tagDst := by
    rw [tagTest]
    by_cases good : tagPassed p <;> simp [tagDst, good]
  obtain ⟨w, tagBranch, aw, memW⟩ := a72.branch' h (some .x6) (some .x7) tagDst .tag route
  let f' := (f.set .x6 (octet p 0)).set .x7 48
  have before := tagRead.append (tagConst.append tagBranch)
  have same := memW.trans (memV.trans memU)
  have hdr : HeaderRegisters p f' := ⟨ready.stack, ready.input, ready.signature, ready.count⟩
  by_cases good : tagPassed p
  · have at76 : Stage l g w 76 f' link := by simpa only [tagDst, if_pos good] using aw
    obtain ⟨x, lenRead, a80, memX⟩ := at76.input' h .len 1 (by omega) (by
      rw [hdr.input]
      rfl)
    change Stage l g x 80 (f'.set .x6 (octet p 1)) link at a80
    have size : rvOperand (f'.set .x6 (octet p 1)) (some .x5) = BitVec.ofNat 64 p.count := hdr.count
    let expected := BitVec.ofNat 64 (p.count - 2)
    have sizeMinus : rvOperand (f'.set .x6 (octet p 1)) (some .x5) + sign_extend (m := 64) (-2#12) =
        expected := by
      rw [size]
      rw [show sign_extend (m := 64) (-2#12) = -(2#64) by decide, ← BitVec.sub_eq_add_neg]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le]
      · simp [expected, Nat.mod_eq_of_lt (show p.count < 2^64 by omega),
          Nat.mod_eq_of_lt (show p.count - 2 < 2^64 by omega)]
      · change 2 ≤ (BitVec.ofNat 64 p.count).toNat
        simp [Nat.mod_eq_of_lt (show p.count < 2^64 by omega), show 2 ≤ p.count by omega]
    obtain ⟨y, lenCalc, a84, memY⟩ := a80.add' h .x7 (some .x5) (-2) expected (by decide) rfl sizeMinus
    have lenTest : branchTest .BNE (octet p 1) expected =
        decide ((p.bytes[1]?.getD 0).toBitVec.toNat ≠ p.count - 2) := by
      unfold branchTest
      rw [bneOctet, octetNat]
      simp [expected, Nat.mod_eq_of_lt (show p.count - 2 < 2^64 by omega)]
    have accept : sequencePassed p ↔ (p.bytes[1]?.getD 0).toBitVec.toNat = p.count - 2 :=
      ⟨And.right, fun eq => ⟨good, eq⟩⟩
    have lengthRoute : (if branchTest .BNE (octet p 1) expected then 192 else 88) =
        (if sequencePassed p then 88 else 192) := by
      rw [lenTest]
      by_cases valid : sequencePassed p
      · simp [valid, accept.mp valid]
      · have ne : (p.bytes[1]?.getD 0).toBitVec.toNat ≠ p.count - 2 := fun eq => valid (accept.mpr eq)
        simp [valid]
        exact ne
    obtain ⟨t, lenBranch, stage, memT⟩ := a84.branch' h (some .x6) (some .x7) _ .length lengthRoute
    refine ⟨t, _, ?_, stage, ⟨hdr.stack, hdr.input, hdr.signature, hdr.count⟩,
      memT.trans (memY.trans (memX.trans same))⟩
    simp only [sequenceTrace, if_pos good]
    exact before.append (lenRead.append (lenCalc.append lenBranch))
  · have fail : ¬ sequencePassed p := fun both => good both.1
    have last : Stage l g w 192 f' link := by simpa only [tagDst, if_neg good] using aw
    exact ⟨w, f', by simpa only [sequenceTrace, if_neg good, List.append_nil] using before,
      by simpa only [if_neg fail] using last, hdr, same⟩

def headerTrace (p : Public) : List Access :=
  capacityTrace p ++ saveArgsTrace p ++ countTrace p ++
    if badCount p then [] else sequenceTrace p

theorem executeHeader {l g} (h : Loaded l g) (enough : ¬ short (key l g)) :
    let p := key l g
    ∃ t f, Executes (headerTrace p) g.machine t ∧
      Stage l g t (if badCount p ∨ ¬ sequencePassed p then 192 else 88) f (callReturn l) ∧
      HeaderRegisters p f ∧ SavedArgs p g t ∧ ByteFrame g p.stackWritable.Contains g.machine t := by
  let p := key l g
  change ¬ short p at enough
  change ∃ t f, Executes (headerTrace p) g.machine t ∧
    Stage l g t (if badCount p ∨ ¬ sequencePassed p then 192 else 88) f (callReturn l) ∧
    HeaderRegisters p f ∧ SavedArgs p g t ∧ ByteFrame g p.stackWritable.Contains g.machine t
  obtain ⟨pre, f, first, stage, saved, frame⟩ := capacityPrefix h
  have at32 : Stage l g pre 32 f (callReturn l) := by
    change Stage l g pre (if short p then 184 else 32) f (callReturn l) at stage
    rw [if_neg enough] at stage
    exact stage
  obtain ⟨u, save, at44, args, scope⟩ := saveArgs at32 h saved
  obtain ⟨v, _, count, run, regs, memV⟩ := countGate at44 h saved.sp saved.input saved.bounds saved.signature
  have through := (frame.trans scope).memRight memV
  have before := (first.append save).append count
  change Stage l g v (if badCount p then 192 else 64) _ (callReturn l) at run
  by_cases sizeBad : badCount p
  · rw [if_pos sizeBad] at run
    refine ⟨v, _, ?_, by simpa only [sizeBad, true_or, if_true] using run, regs, args.mem memV, through⟩
    simp only [headerTrace, if_pos sizeBad, List.append_nil]
    exact before
  · rw [if_neg sizeBad] at run
    have bound : 8 ≤ p.count ∧ p.count ≤ 72 := by unfold badCount at sizeBad; omega
    obtain ⟨t, f', tail, stage, final, memT⟩ := sequenceGate run h regs bound
    refine ⟨t, f', ?_, ?_, final, args.mem (memT.trans memV), through.memRight memT⟩
    · simp only [headerTrace, if_neg sizeBad]
      exact before.append tail
    · change Stage l g t (if sequencePassed p then 88 else 192) f' (callReturn l) at stage
      by_cases pass : sequencePassed p <;> simpa only [sizeBad, false_or, pass, not_true_eq_false,
        not_false_eq_true, if_false, if_true] using stage

end Quic.DerSigGet.RISCV64
