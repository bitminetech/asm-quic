import Proofs.QuicCertMessageRISCV64Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def headerPrefixTrace (k : Public) : List Access :=
  [event k.entry 48,
   event k.entry 52,
   writeAt k.entry 56 (address (output k) 0) 1,
   writeAt k.entry 60 (address (output k) 1) 1,
   event k.entry 64,
   writeAt k.entry 68 (address (output k) 3) 1,
   event k.entry 72,
   writeAt k.entry 76 (address (output k) 2) 1,
   writeAt k.entry 80 (address (output k) 4) 1,
   writeAt k.entry 84 (address (output k) 5) 1]

def headerSuffixTrace (k : Public) : List Access :=
  [event k.entry 88,
   writeAt k.entry 92 (address (output k) 7) 1,
   event k.entry 96,
   writeAt k.entry 100 (address (output k) 6) 1,
   writeAt k.entry 104 (address (output k) 8) 1,
   writeAt k.entry 108 (address (output k) 10) 1,
   event k.entry 112,
   writeAt k.entry 116 (address (output k) 9) 1,
   event k.entry 120]

def headerTrace (k : Public) : List Access := headerPrefixTrace k ++ headerSuffixTrace k

private structure HeaderMiddle (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry 88)
  destination : t.regs.get? .x12 = some (output (key l s))
  source : t.regs.get? .x10 = some (key l s).src
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 (key l s).count)
  written : t.regs.get? .x13 = some (key l s).written
  total : t.regs.get? .x17 = some (BitVec.ofNat 64 (size (key l s)))
  frame : MachineFrame s t

private theorem readAdvanceSame (t : RAMMachine) (r : Register) (v : RegisterType r)
    (pc : Address) (other : r ≠ .PC) :
    (advance t r v pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ other).trans (read_put _ _ _)

private theorem readAdvanceOther (t : RAMMachine) (r q : Register) (v : RegisterType r)
    (pc : Address) (pcOther : q ≠ .PC) (regOther : q ≠ r) (nextOther : q ≠ .nextPC) :
    (advance t r v pc).regs.get? q = t.regs.get? q :=
  (read_put_other _ _ _ _ pcOther).trans
    ((read_put_other _ _ _ _ regOther).trans (read_put_other _ _ _ _ nextOther))

private theorem readStoreOther (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8)
    (pc : Address) (q : Register) (pcOther : q ≠ .PC) (nextOther : q ≠ .nextPC) :
    (byteStore s t a v pc).regs.get? q = t.regs.get? q :=
  (read_put_other _ _ _ _ pcOther).trans (read_put_other _ _ _ _ nextOther)

private theorem storeAddress (d : Address) (j : Nat) (imm : BitVec 12)
    (immIs : sign_extend (m := 64) imm = BitVec.ofNat 64 j) :
    d + sign_extend (m := 64) imm = address d j := by rw [immIs]; rfl

private theorem emitPrefix {l s} (h : Loaded l s) {t : RAMMachine}
    (v : ValidationResult l s t) (ok : successful (key l s)) :
    ∃ u, Executes (headerPrefixTrace (key l s)) t u ∧ HeaderMiddle l s u ∧
      u.mem = (headerPrefix s (key l s) t (BitVec.ofNat 64 (key l s).count)).mem := by
  let k := key l s
  let b := l.actualEntry
  let d := output k
  let n := BitVec.ofNat 64 k.count
  have success : expectedStatus k = 0 := ok
  have at48 : t.regs.get? .PC = some (address b 48) := by
    have pc := v.pc
    change t.regs.get? .PC = some (address b (validatedSite k)) at pc
    simpa [validatedSite, success] using pc
  have offset : k.dst + BitVec.ofNat 64 k.destinationOffset = d := rfl
  have tCnt : t.regs.get? .x14 = some n := v.count
  have count : 0 < k.count := ((status_success _).mp ok).1
  let t52 := advance t .x12 d (address b 52)
  have e48 : Executes [event b 48] t t52 := by
    simpa only [combine, offset] using
      stepRegOp h RegOpAt.destination rfl v.frame.1 at48 k.dst _ (runX12 v.destination) (runX15 (v.offset ok))
  have t52F : MachineFrame s t52 := v.frame.advance .x12 d (address b 52) (by simp [ScratchRegister])
  have t52_x10 : t52.regs.get? .x10 = some k.src := (readAdvanceOther t .x12 .x10 d (address b 52) (by decide) (by decide) (by decide)).trans v.source
  have t52_x12 : t52.regs.get? .x12 = some d := readAdvanceSame t .x12 d (address b 52) (by decide)
  have t52_x13 : t52.regs.get? .x13 = some k.written := (readAdvanceOther t .x12 .x13 d (address b 52) (by decide) (by decide) (by decide)).trans v.written
  have t52_x14 : t52.regs.get? .x14 = some n := (readAdvanceOther t .x12 .x14 d (address b 52) (by decide) (by decide) (by decide)).trans tCnt
  have t52_x17 : t52.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t .x12 .x17 d (address b 52) (by decide) (by decide) (by decide)).trans (v.total ok)
  let t56 := advance t52 .x15 (11) (address b 56)
  have e52 : Executes [event b 52] t52 t56 :=
    stepAdd h AddAt.tag rfl t52F.1 (atAdvance t .x12 d (address b 52)) 0 (runZero t52 _)
  have t56F : MachineFrame s t56 := t52F.advance .x15 (11) (address b 56) (by simp [ScratchRegister])
  have t56_x10 : t56.regs.get? .x10 = some k.src := (readAdvanceOther t52 .x15 .x10 (11) (address b 56) (by decide) (by decide) (by decide)).trans t52_x10
  have t56_x12 : t56.regs.get? .x12 = some d := (readAdvanceOther t52 .x15 .x12 (11) (address b 56) (by decide) (by decide) (by decide)).trans t52_x12
  have t56_x13 : t56.regs.get? .x13 = some k.written := (readAdvanceOther t52 .x15 .x13 (11) (address b 56) (by decide) (by decide) (by decide)).trans t52_x13
  have t56_x14 : t56.regs.get? .x14 = some n := (readAdvanceOther t52 .x15 .x14 (11) (address b 56) (by decide) (by decide) (by decide)).trans t52_x14
  have t56_x17 : t56.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t52 .x15 .x17 (11) (address b 56) (by decide) (by decide) (by decide)).trans t52_x17
  have t56_x15 : t56.regs.get? .x15 = some (11) := readAdvanceSame t52 .x15 (11) (address b 56) (by decide)
  let t60 := byteStore s t56 (address d 0) ((11 : Address).truncate 8) (address b 60)
  have e56 : Executes [writeAt b 56 (address d 0) 1] t56 t60 := by
    have fit : 0 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.tag ok fit t56F.1 (atAdvance t52 .x15 (11) (address b 56)) d (11)
      (t56_x12)
      (runX15 (t56_x15)) (storeAddress d 0 _ rfl)
  have t60F : MachineFrame s t60 :=
    t56F.storeByte h (address d 0) (outputWritable h ok 0 (by change 0 < size k; unfold size messageSize; omega)) ((11 : Address).truncate 8) (address b 60)
  have t60_x10 : t60.regs.get? .x10 = some k.src := (readStoreOther s t56 (address d 0) ((11 : Address).truncate 8) (address b 60) .x10 (by decide) (by decide)).trans t56_x10
  have t60_x12 : t60.regs.get? .x12 = some d := (readStoreOther s t56 (address d 0) ((11 : Address).truncate 8) (address b 60) .x12 (by decide) (by decide)).trans t56_x12
  have t60_x13 : t60.regs.get? .x13 = some k.written := (readStoreOther s t56 (address d 0) ((11 : Address).truncate 8) (address b 60) .x13 (by decide) (by decide)).trans t56_x13
  have t60_x14 : t60.regs.get? .x14 = some n := (readStoreOther s t56 (address d 0) ((11 : Address).truncate 8) (address b 60) .x14 (by decide) (by decide)).trans t56_x14
  have t60_x17 : t60.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t56 (address d 0) ((11 : Address).truncate 8) (address b 60) .x17 (by decide) (by decide)).trans t56_x17
  let t64 := byteStore s t60 (address d 1) ((0 : Address).truncate 8) (address b 64)
  have e60 : Executes [writeAt b 60 (address d 1) 1] t60 t64 := by
    have fit : 1 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.messageTop ok fit t60F.1 (atSetPCs t56 (address b 60)) d (0)
      (t60_x12)
      (runZero _) (storeAddress d 1 _ rfl)
  have t64F : MachineFrame s t64 :=
    t60F.storeByte h (address d 1) (outputWritable h ok 1 (by change 1 < size k; unfold size messageSize; omega)) ((0 : Address).truncate 8) (address b 64)
  have t64_x10 : t64.regs.get? .x10 = some k.src := (readStoreOther s t60 (address d 1) ((0 : Address).truncate 8) (address b 64) .x10 (by decide) (by decide)).trans t60_x10
  have t64_x12 : t64.regs.get? .x12 = some d := (readStoreOther s t60 (address d 1) ((0 : Address).truncate 8) (address b 64) .x12 (by decide) (by decide)).trans t60_x12
  have t64_x13 : t64.regs.get? .x13 = some k.written := (readStoreOther s t60 (address d 1) ((0 : Address).truncate 8) (address b 64) .x13 (by decide) (by decide)).trans t60_x13
  have t64_x14 : t64.regs.get? .x14 = some n := (readStoreOther s t60 (address d 1) ((0 : Address).truncate 8) (address b 64) .x14 (by decide) (by decide)).trans t60_x14
  have t64_x17 : t64.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t60 (address d 1) ((0 : Address).truncate 8) (address b 64) .x17 (by decide) (by decide)).trans t60_x17
  let t68 := advance t64 .x15 (n + 9) (address b 68)
  have e64 : Executes [event b 64] t64 t68 :=
    stepAdd h AddAt.messageLength rfl t64F.1 (atSetPCs t60 (address b 64)) n (runX14 (t64_x14) _)
  have t68F : MachineFrame s t68 := t64F.advance .x15 (n + 9) (address b 68) (by simp [ScratchRegister])
  have t68_x10 : t68.regs.get? .x10 = some k.src := (readAdvanceOther t64 .x15 .x10 (n + 9) (address b 68) (by decide) (by decide) (by decide)).trans t64_x10
  have t68_x12 : t68.regs.get? .x12 = some d := (readAdvanceOther t64 .x15 .x12 (n + 9) (address b 68) (by decide) (by decide) (by decide)).trans t64_x12
  have t68_x13 : t68.regs.get? .x13 = some k.written := (readAdvanceOther t64 .x15 .x13 (n + 9) (address b 68) (by decide) (by decide) (by decide)).trans t64_x13
  have t68_x14 : t68.regs.get? .x14 = some n := (readAdvanceOther t64 .x15 .x14 (n + 9) (address b 68) (by decide) (by decide) (by decide)).trans t64_x14
  have t68_x17 : t68.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t64 .x15 .x17 (n + 9) (address b 68) (by decide) (by decide) (by decide)).trans t64_x17
  have t68_x15 : t68.regs.get? .x15 = some (n + 9) := readAdvanceSame t64 .x15 (n + 9) (address b 68) (by decide)
  let t72 := byteStore s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72)
  have e68 : Executes [writeAt b 68 (address d 3) 1] t68 t72 := by
    have fit : 3 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.messageLow ok fit t68F.1 (atAdvance t64 .x15 (n + 9) (address b 68)) d (n + 9)
      (t68_x12)
      (runX15 (t68_x15)) (storeAddress d 3 _ rfl)
  have t72F : MachineFrame s t72 :=
    t68F.storeByte h (address d 3) (outputWritable h ok 3 (by change 3 < size k; unfold size messageSize; omega)) ((n + 9 : Address).truncate 8) (address b 72)
  have t72_x10 : t72.regs.get? .x10 = some k.src := (readStoreOther s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72) .x10 (by decide) (by decide)).trans t68_x10
  have t72_x12 : t72.regs.get? .x12 = some d := (readStoreOther s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72) .x12 (by decide) (by decide)).trans t68_x12
  have t72_x13 : t72.regs.get? .x13 = some k.written := (readStoreOther s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72) .x13 (by decide) (by decide)).trans t68_x13
  have t72_x14 : t72.regs.get? .x14 = some n := (readStoreOther s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72) .x14 (by decide) (by decide)).trans t68_x14
  have t72_x17 : t72.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72) .x17 (by decide) (by decide)).trans t68_x17
  have t72_x15 : t72.regs.get? .x15 = some (n + 9) := (readStoreOther s t68 (address d 3) ((n + 9 : Address).truncate 8) (address b 72) .x15 (by decide) (by decide)).trans t68_x15
  let t76 := advance t72 .x15 ((n + 9) >>> 8) (address b 76)
  have e72 : Executes [event b 72] t72 t76 :=
    stepShift h ShiftAt.message t72F.1 (atSetPCs t68 (address b 72)) (n + 9)
      (runX15 (t72_x15))
  have t76F : MachineFrame s t76 := t72F.advance .x15 ((n + 9) >>> 8) (address b 76) (by simp [ScratchRegister])
  have t76_x10 : t76.regs.get? .x10 = some k.src := (readAdvanceOther t72 .x15 .x10 ((n + 9) >>> 8) (address b 76) (by decide) (by decide) (by decide)).trans t72_x10
  have t76_x12 : t76.regs.get? .x12 = some d := (readAdvanceOther t72 .x15 .x12 ((n + 9) >>> 8) (address b 76) (by decide) (by decide) (by decide)).trans t72_x12
  have t76_x13 : t76.regs.get? .x13 = some k.written := (readAdvanceOther t72 .x15 .x13 ((n + 9) >>> 8) (address b 76) (by decide) (by decide) (by decide)).trans t72_x13
  have t76_x14 : t76.regs.get? .x14 = some n := (readAdvanceOther t72 .x15 .x14 ((n + 9) >>> 8) (address b 76) (by decide) (by decide) (by decide)).trans t72_x14
  have t76_x17 : t76.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t72 .x15 .x17 ((n + 9) >>> 8) (address b 76) (by decide) (by decide) (by decide)).trans t72_x17
  have t76_x15 : t76.regs.get? .x15 = some ((n + 9) >>> 8) := readAdvanceSame t72 .x15 ((n + 9) >>> 8) (address b 76) (by decide)
  let t80 := byteStore s t76 (address d 2) (((n + 9) >>> 8 : Address).truncate 8) (address b 80)
  have e76 : Executes [writeAt b 76 (address d 2) 1] t76 t80 := by
    have fit : 2 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.messageMiddle ok fit t76F.1 (atAdvance t72 .x15 ((n + 9) >>> 8) (address b 76)) d ((n + 9) >>> 8)
      (t76_x12)
      (runX15 (t76_x15)) (storeAddress d 2 _ rfl)
  have t80F : MachineFrame s t80 :=
    t76F.storeByte h (address d 2) (outputWritable h ok 2 (by change 2 < size k; unfold size messageSize; omega)) (((n + 9) >>> 8 : Address).truncate 8) (address b 80)
  have t80_x10 : t80.regs.get? .x10 = some k.src := (readStoreOther s t76 (address d 2) (((n + 9) >>> 8 : Address).truncate 8) (address b 80) .x10 (by decide) (by decide)).trans t76_x10
  have t80_x12 : t80.regs.get? .x12 = some d := (readStoreOther s t76 (address d 2) (((n + 9) >>> 8 : Address).truncate 8) (address b 80) .x12 (by decide) (by decide)).trans t76_x12
  have t80_x13 : t80.regs.get? .x13 = some k.written := (readStoreOther s t76 (address d 2) (((n + 9) >>> 8 : Address).truncate 8) (address b 80) .x13 (by decide) (by decide)).trans t76_x13
  have t80_x14 : t80.regs.get? .x14 = some n := (readStoreOther s t76 (address d 2) (((n + 9) >>> 8 : Address).truncate 8) (address b 80) .x14 (by decide) (by decide)).trans t76_x14
  have t80_x17 : t80.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t76 (address d 2) (((n + 9) >>> 8 : Address).truncate 8) (address b 80) .x17 (by decide) (by decide)).trans t76_x17
  let t84 := byteStore s t80 (address d 4) ((0 : Address).truncate 8) (address b 84)
  have e80 : Executes [writeAt b 80 (address d 4) 1] t80 t84 := by
    have fit : 4 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.context ok fit t80F.1 (atSetPCs t76 (address b 80)) d (0)
      (t80_x12)
      (runZero _) (storeAddress d 4 _ rfl)
  have t84F : MachineFrame s t84 :=
    t80F.storeByte h (address d 4) (outputWritable h ok 4 (by change 4 < size k; unfold size messageSize; omega)) ((0 : Address).truncate 8) (address b 84)
  have t84_x10 : t84.regs.get? .x10 = some k.src := (readStoreOther s t80 (address d 4) ((0 : Address).truncate 8) (address b 84) .x10 (by decide) (by decide)).trans t80_x10
  have t84_x12 : t84.regs.get? .x12 = some d := (readStoreOther s t80 (address d 4) ((0 : Address).truncate 8) (address b 84) .x12 (by decide) (by decide)).trans t80_x12
  have t84_x13 : t84.regs.get? .x13 = some k.written := (readStoreOther s t80 (address d 4) ((0 : Address).truncate 8) (address b 84) .x13 (by decide) (by decide)).trans t80_x13
  have t84_x14 : t84.regs.get? .x14 = some n := (readStoreOther s t80 (address d 4) ((0 : Address).truncate 8) (address b 84) .x14 (by decide) (by decide)).trans t80_x14
  have t84_x17 : t84.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t80 (address d 4) ((0 : Address).truncate 8) (address b 84) .x17 (by decide) (by decide)).trans t80_x17
  let t88 := byteStore s t84 (address d 5) ((0 : Address).truncate 8) (address b 88)
  have e84 : Executes [writeAt b 84 (address d 5) 1] t84 t88 := by
    have fit : 5 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.listTop ok fit t84F.1 (atSetPCs t80 (address b 84)) d (0)
      (t84_x12)
      (runZero _) (storeAddress d 5 _ rfl)
  have t88F : MachineFrame s t88 :=
    t84F.storeByte h (address d 5) (outputWritable h ok 5 (by change 5 < size k; unfold size messageSize; omega)) ((0 : Address).truncate 8) (address b 88)
  have t88_x10 : t88.regs.get? .x10 = some k.src := (readStoreOther s t84 (address d 5) ((0 : Address).truncate 8) (address b 88) .x10 (by decide) (by decide)).trans t84_x10
  have t88_x12 : t88.regs.get? .x12 = some d := (readStoreOther s t84 (address d 5) ((0 : Address).truncate 8) (address b 88) .x12 (by decide) (by decide)).trans t84_x12
  have t88_x13 : t88.regs.get? .x13 = some k.written := (readStoreOther s t84 (address d 5) ((0 : Address).truncate 8) (address b 88) .x13 (by decide) (by decide)).trans t84_x13
  have t88_x14 : t88.regs.get? .x14 = some n := (readStoreOther s t84 (address d 5) ((0 : Address).truncate 8) (address b 88) .x14 (by decide) (by decide)).trans t84_x14
  have t88_x17 : t88.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t84 (address d 5) ((0 : Address).truncate 8) (address b 88) .x17 (by decide) (by decide)).trans t84_x17
  refine ⟨t88, ?_, ?_, rfl⟩
  · exact ((((((((e48.append e52).append e56).append e60).append e64).append e68).append e72).append e76).append e80).append e84
  · exact ⟨atSetPCs t84 (address b 88), t88_x12, t88_x10, t88_x14, t88_x13, t88_x17, t88F⟩


private theorem emitSuffix {l s} (h : Loaded l s) {t : RAMMachine}
    (v : HeaderMiddle l s t) (ok : successful (key l s)) :
    ∃ u, Executes (headerSuffixTrace (key l s)) t u ∧ CopyState l s u 0 ∧
      u.mem = (headerSuffix s (key l s) t (BitVec.ofNat 64 (key l s).count)).mem := by
  let k := key l s
  let b := l.actualEntry
  let d := output k
  let n := BitVec.ofNat 64 k.count
  have tCnt : t.regs.get? .x14 = some n := v.count
  have count : 0 < k.count := ((status_success _).mp ok).1
  let t92 := advance t .x15 (n + 5) (address b 92)
  have e88 : Executes [event b 88] t t92 :=
    stepAdd h AddAt.listLength rfl v.frame.1 v.pc n (runX14 (tCnt) _)
  have t92F : MachineFrame s t92 := v.frame.advance .x15 (n + 5) (address b 92) (by simp [ScratchRegister])
  have t92_x10 : t92.regs.get? .x10 = some k.src := (readAdvanceOther t .x15 .x10 (n + 5) (address b 92) (by decide) (by decide) (by decide)).trans v.source
  have t92_x12 : t92.regs.get? .x12 = some d := (readAdvanceOther t .x15 .x12 (n + 5) (address b 92) (by decide) (by decide) (by decide)).trans v.destination
  have t92_x13 : t92.regs.get? .x13 = some k.written := (readAdvanceOther t .x15 .x13 (n + 5) (address b 92) (by decide) (by decide) (by decide)).trans v.written
  have t92_x14 : t92.regs.get? .x14 = some n := (readAdvanceOther t .x15 .x14 (n + 5) (address b 92) (by decide) (by decide) (by decide)).trans tCnt
  have t92_x17 : t92.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t .x15 .x17 (n + 5) (address b 92) (by decide) (by decide) (by decide)).trans v.total
  have t92_x15 : t92.regs.get? .x15 = some (n + 5) := readAdvanceSame t .x15 (n + 5) (address b 92) (by decide)
  let t96 := byteStore s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96)
  have e92 : Executes [writeAt b 92 (address d 7) 1] t92 t96 := by
    have fit : 7 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.listLow ok fit t92F.1 (atAdvance t .x15 (n + 5) (address b 92)) d (n + 5)
      (t92_x12)
      (runX15 (t92_x15)) (storeAddress d 7 _ rfl)
  have t96F : MachineFrame s t96 :=
    t92F.storeByte h (address d 7) (outputWritable h ok 7 (by change 7 < size k; unfold size messageSize; omega)) ((n + 5 : Address).truncate 8) (address b 96)
  have t96_x10 : t96.regs.get? .x10 = some k.src := (readStoreOther s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96) .x10 (by decide) (by decide)).trans t92_x10
  have t96_x12 : t96.regs.get? .x12 = some d := (readStoreOther s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96) .x12 (by decide) (by decide)).trans t92_x12
  have t96_x13 : t96.regs.get? .x13 = some k.written := (readStoreOther s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96) .x13 (by decide) (by decide)).trans t92_x13
  have t96_x14 : t96.regs.get? .x14 = some n := (readStoreOther s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96) .x14 (by decide) (by decide)).trans t92_x14
  have t96_x17 : t96.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96) .x17 (by decide) (by decide)).trans t92_x17
  have t96_x15 : t96.regs.get? .x15 = some (n + 5) := (readStoreOther s t92 (address d 7) ((n + 5 : Address).truncate 8) (address b 96) .x15 (by decide) (by decide)).trans t92_x15
  let t100 := advance t96 .x15 ((n + 5) >>> 8) (address b 100)
  have e96 : Executes [event b 96] t96 t100 :=
    stepShift h ShiftAt.list t96F.1 (atSetPCs t92 (address b 96)) (n + 5)
      (runX15 (t96_x15))
  have t100F : MachineFrame s t100 := t96F.advance .x15 ((n + 5) >>> 8) (address b 100) (by simp [ScratchRegister])
  have t100_x10 : t100.regs.get? .x10 = some k.src := (readAdvanceOther t96 .x15 .x10 ((n + 5) >>> 8) (address b 100) (by decide) (by decide) (by decide)).trans t96_x10
  have t100_x12 : t100.regs.get? .x12 = some d := (readAdvanceOther t96 .x15 .x12 ((n + 5) >>> 8) (address b 100) (by decide) (by decide) (by decide)).trans t96_x12
  have t100_x13 : t100.regs.get? .x13 = some k.written := (readAdvanceOther t96 .x15 .x13 ((n + 5) >>> 8) (address b 100) (by decide) (by decide) (by decide)).trans t96_x13
  have t100_x14 : t100.regs.get? .x14 = some n := (readAdvanceOther t96 .x15 .x14 ((n + 5) >>> 8) (address b 100) (by decide) (by decide) (by decide)).trans t96_x14
  have t100_x17 : t100.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t96 .x15 .x17 ((n + 5) >>> 8) (address b 100) (by decide) (by decide) (by decide)).trans t96_x17
  have t100_x15 : t100.regs.get? .x15 = some ((n + 5) >>> 8) := readAdvanceSame t96 .x15 ((n + 5) >>> 8) (address b 100) (by decide)
  let t104 := byteStore s t100 (address d 6) (((n + 5) >>> 8 : Address).truncate 8) (address b 104)
  have e100 : Executes [writeAt b 100 (address d 6) 1] t100 t104 := by
    have fit : 6 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.listMiddle ok fit t100F.1 (atAdvance t96 .x15 ((n + 5) >>> 8) (address b 100)) d ((n + 5) >>> 8)
      (t100_x12)
      (runX15 (t100_x15)) (storeAddress d 6 _ rfl)
  have t104F : MachineFrame s t104 :=
    t100F.storeByte h (address d 6) (outputWritable h ok 6 (by change 6 < size k; unfold size messageSize; omega)) (((n + 5) >>> 8 : Address).truncate 8) (address b 104)
  have t104_x10 : t104.regs.get? .x10 = some k.src := (readStoreOther s t100 (address d 6) (((n + 5) >>> 8 : Address).truncate 8) (address b 104) .x10 (by decide) (by decide)).trans t100_x10
  have t104_x12 : t104.regs.get? .x12 = some d := (readStoreOther s t100 (address d 6) (((n + 5) >>> 8 : Address).truncate 8) (address b 104) .x12 (by decide) (by decide)).trans t100_x12
  have t104_x13 : t104.regs.get? .x13 = some k.written := (readStoreOther s t100 (address d 6) (((n + 5) >>> 8 : Address).truncate 8) (address b 104) .x13 (by decide) (by decide)).trans t100_x13
  have t104_x14 : t104.regs.get? .x14 = some n := (readStoreOther s t100 (address d 6) (((n + 5) >>> 8 : Address).truncate 8) (address b 104) .x14 (by decide) (by decide)).trans t100_x14
  have t104_x17 : t104.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t100 (address d 6) (((n + 5) >>> 8 : Address).truncate 8) (address b 104) .x17 (by decide) (by decide)).trans t100_x17
  let t108 := byteStore s t104 (address d 8) ((0 : Address).truncate 8) (address b 108)
  have e104 : Executes [writeAt b 104 (address d 8) 1] t104 t108 := by
    have fit : 8 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.certTop ok fit t104F.1 (atSetPCs t100 (address b 104)) d (0)
      (t104_x12)
      (runZero _) (storeAddress d 8 _ rfl)
  have t108F : MachineFrame s t108 :=
    t104F.storeByte h (address d 8) (outputWritable h ok 8 (by change 8 < size k; unfold size messageSize; omega)) ((0 : Address).truncate 8) (address b 108)
  have t108_x10 : t108.regs.get? .x10 = some k.src := (readStoreOther s t104 (address d 8) ((0 : Address).truncate 8) (address b 108) .x10 (by decide) (by decide)).trans t104_x10
  have t108_x12 : t108.regs.get? .x12 = some d := (readStoreOther s t104 (address d 8) ((0 : Address).truncate 8) (address b 108) .x12 (by decide) (by decide)).trans t104_x12
  have t108_x13 : t108.regs.get? .x13 = some k.written := (readStoreOther s t104 (address d 8) ((0 : Address).truncate 8) (address b 108) .x13 (by decide) (by decide)).trans t104_x13
  have t108_x14 : t108.regs.get? .x14 = some n := (readStoreOther s t104 (address d 8) ((0 : Address).truncate 8) (address b 108) .x14 (by decide) (by decide)).trans t104_x14
  have t108_x17 : t108.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t104 (address d 8) ((0 : Address).truncate 8) (address b 108) .x17 (by decide) (by decide)).trans t104_x17
  let t112 := byteStore s t108 (address d 10) ((n : Address).truncate 8) (address b 112)
  have e108 : Executes [writeAt b 108 (address d 10) 1] t108 t112 := by
    have fit : 10 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.certLow ok fit t108F.1 (atSetPCs t104 (address b 108)) d (n)
      (t108_x12)
      (runX14 (t108_x14)) (storeAddress d 10 _ rfl)
  have t112F : MachineFrame s t112 :=
    t108F.storeByte h (address d 10) (outputWritable h ok 10 (by change 10 < size k; unfold size messageSize; omega)) ((n : Address).truncate 8) (address b 112)
  have t112_x10 : t112.regs.get? .x10 = some k.src := (readStoreOther s t108 (address d 10) ((n : Address).truncate 8) (address b 112) .x10 (by decide) (by decide)).trans t108_x10
  have t112_x12 : t112.regs.get? .x12 = some d := (readStoreOther s t108 (address d 10) ((n : Address).truncate 8) (address b 112) .x12 (by decide) (by decide)).trans t108_x12
  have t112_x13 : t112.regs.get? .x13 = some k.written := (readStoreOther s t108 (address d 10) ((n : Address).truncate 8) (address b 112) .x13 (by decide) (by decide)).trans t108_x13
  have t112_x14 : t112.regs.get? .x14 = some n := (readStoreOther s t108 (address d 10) ((n : Address).truncate 8) (address b 112) .x14 (by decide) (by decide)).trans t108_x14
  have t112_x17 : t112.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t108 (address d 10) ((n : Address).truncate 8) (address b 112) .x17 (by decide) (by decide)).trans t108_x17
  let t116 := advance t112 .x15 (n >>> 8) (address b 116)
  have e112 : Executes [event b 112] t112 t116 :=
    stepShift h ShiftAt.certificate t112F.1 (atSetPCs t108 (address b 112)) (n)
      (runX14 (t112_x14))
  have t116F : MachineFrame s t116 := t112F.advance .x15 (n >>> 8) (address b 116) (by simp [ScratchRegister])
  have t116_x10 : t116.regs.get? .x10 = some k.src := (readAdvanceOther t112 .x15 .x10 (n >>> 8) (address b 116) (by decide) (by decide) (by decide)).trans t112_x10
  have t116_x12 : t116.regs.get? .x12 = some d := (readAdvanceOther t112 .x15 .x12 (n >>> 8) (address b 116) (by decide) (by decide) (by decide)).trans t112_x12
  have t116_x13 : t116.regs.get? .x13 = some k.written := (readAdvanceOther t112 .x15 .x13 (n >>> 8) (address b 116) (by decide) (by decide) (by decide)).trans t112_x13
  have t116_x14 : t116.regs.get? .x14 = some n := (readAdvanceOther t112 .x15 .x14 (n >>> 8) (address b 116) (by decide) (by decide) (by decide)).trans t112_x14
  have t116_x17 : t116.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t112 .x15 .x17 (n >>> 8) (address b 116) (by decide) (by decide) (by decide)).trans t112_x17
  have t116_x15 : t116.regs.get? .x15 = some (n >>> 8) := readAdvanceSame t112 .x15 (n >>> 8) (address b 116) (by decide)
  let t120 := byteStore s t116 (address d 9) ((n >>> 8 : Address).truncate 8) (address b 120)
  have e116 : Executes [writeAt b 116 (address d 9) 1] t116 t120 := by
    have fit : 9 < size k := by unfold size messageSize; omega
    exact stepStoreByte h StoreAt.certMiddle ok fit t116F.1 (atAdvance t112 .x15 (n >>> 8) (address b 116)) d (n >>> 8)
      (t116_x12)
      (runX15 (t116_x15)) (storeAddress d 9 _ rfl)
  have t120F : MachineFrame s t120 :=
    t116F.storeByte h (address d 9) (outputWritable h ok 9 (by change 9 < size k; unfold size messageSize; omega)) ((n >>> 8 : Address).truncate 8) (address b 120)
  have t120_x10 : t120.regs.get? .x10 = some k.src := (readStoreOther s t116 (address d 9) ((n >>> 8 : Address).truncate 8) (address b 120) .x10 (by decide) (by decide)).trans t116_x10
  have t120_x12 : t120.regs.get? .x12 = some d := (readStoreOther s t116 (address d 9) ((n >>> 8 : Address).truncate 8) (address b 120) .x12 (by decide) (by decide)).trans t116_x12
  have t120_x13 : t120.regs.get? .x13 = some k.written := (readStoreOther s t116 (address d 9) ((n >>> 8 : Address).truncate 8) (address b 120) .x13 (by decide) (by decide)).trans t116_x13
  have t120_x14 : t120.regs.get? .x14 = some n := (readStoreOther s t116 (address d 9) ((n >>> 8 : Address).truncate 8) (address b 120) .x14 (by decide) (by decide)).trans t116_x14
  have t120_x17 : t120.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readStoreOther s t116 (address d 9) ((n >>> 8 : Address).truncate 8) (address b 120) .x17 (by decide) (by decide)).trans t116_x17
  let t124 := advance t120 .x12 (address d 11) (address b 124)
  have e120 : Executes [event b 120] t120 t124 :=
    stepAdd h AddAt.payload rfl t120F.1 (atSetPCs t116 (address b 120)) d (runX12 (t120_x12) _)
  have t124F : MachineFrame s t124 := t120F.advance .x12 (address d 11) (address b 124) (by simp [ScratchRegister])
  have t124_x10 : t124.regs.get? .x10 = some k.src := (readAdvanceOther t120 .x12 .x10 (address d 11) (address b 124) (by decide) (by decide) (by decide)).trans t120_x10
  have t124_x12 : t124.regs.get? .x12 = some (address d 11) := readAdvanceSame t120 .x12 (address d 11) (address b 124) (by decide)
  have t124_x13 : t124.regs.get? .x13 = some k.written := (readAdvanceOther t120 .x12 .x13 (address d 11) (address b 124) (by decide) (by decide) (by decide)).trans t120_x13
  have t124_x14 : t124.regs.get? .x14 = some n := (readAdvanceOther t120 .x12 .x14 (address d 11) (address b 124) (by decide) (by decide) (by decide)).trans t120_x14
  have t124_x17 : t124.regs.get? .x17 = some (BitVec.ofNat 64 (size k)) := (readAdvanceOther t120 .x12 .x17 (address d 11) (address b 124) (by decide) (by decide) (by decide)).trans t120_x17
  refine ⟨t124, ?_, ?_, ?_⟩
  · exact ((((((((e88.append e92).append e96).append e100).append e104).append e108).append e112).append e116).append e120)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, t124F⟩
    · have nz : k.count ≠ 0 := by omega
      change t124.regs.get? .PC = some (address b (if 0 = k.count then 148 else 124))
      simpa [show ¬ 0 = k.count from Ne.symm nz] using (atAdvance t120 .x12 (address d 11) (address b 124))
    · simpa only [input, addrZero] using t124_x10
    · simpa only [Nat.sub_zero] using t124_x14
    · simpa only [Nat.add_zero] using t124_x12
    · exact t124_x13
    · exact t124_x17
  · rfl


theorem emitHeader {l s} (h : Loaded l s) {t : RAMMachine}
    (v : ValidationResult l s t) (ok : successful (key l s)) :
    ∃ u, Executes (headerTrace (key l s)) t u ∧ CopyState l s u 0 ∧
      u.mem = (headerMemory s (key l s) t (BitVec.ofNat 64 (key l s).count)).mem := by
  obtain ⟨mid, first, middle, prefixMem⟩ := emitPrefix h v ok
  obtain ⟨last, second, loop, suffixMem⟩ := emitSuffix h middle ok
  exact ⟨last, first.append second, loop, suffixMem.trans (headerSuffixMemory _ prefixMem)⟩

end Quic.CertMessage.RISCV64
