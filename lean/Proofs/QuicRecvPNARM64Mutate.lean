import Proofs.QuicRecvPNARM64Marshal
import Proofs.QuicRecvPNARM64Walk

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000

theorem writeRangeKeepsReady {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) {p : Address}
    (within : HelperWrites b.space.base p) (value : Word) :
    Ready l (stored s p value) := by
  let r : Region := ⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩
  have member : r ∈ codeRegions l := by simp [r, codeRegions]
  refine ⟨write64KeepsImage ready.1 value ?_, ready.2.1, ready.2.2⟩
  intro i hi j hj
  exact (helperWriteDisjoint g within member j hj i hi).symm

theorem raiseRange {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) (pc : s.pc = addr l.actualEntry 180)
    (within : HelperWrites b.space.base (w s 9 + 8))
    (write : s.mem.canWrite (w s 9 + 8) 8 = true) :
    let p := w s 9 + 8
    let t := (stored s p (w s 22)).setPC (addr l.actualEntry 224)
    Fragment l s [storedWord (addr l.actualEntry 180) p, plain l.actualEntry 184] [] t ∧
      Ready l t := by
  let q := stored s (w s 9 + 8) (w s 22)
  have step0 := storeWordExec ⟨45, by decide⟩ ready pc (.gpr 22) (.gpr 9) 8 (by decide +kernel)
    (by rfl) write
  have readyQ := writeRangeKeepsReady g ready within (w s 22)
  have pcQ : q.pc = addr l.actualEntry 184 := advanceAt pc
  have step1 := jump ⟨46, by decide⟩ readyQ pcQ 40 (by decide +kernel)
  have target : q.pc + (40 : Word) = addr l.actualEntry 224 := by
    rw [pcQ]
    simp [addr, BitVec.add_assoc]
  rw [target] at step1
  refine ⟨?_, readyTransport readyQ rfl rfl⟩
  simpa only [storedWord, pc] using step0.append step1

theorem insertFromAbove {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 188) :
    Fragment l s [plain l.actualEntry 188, plain l.actualEntry 192] []
      ((moved s 13 (w s 25)).setPC (addr l.actualEntry 200)) := by
  let q := moved s 13 (w s 25)
  have step0 := moveRegisterExec ⟨47, by decide⟩ ready pc 13 25 (by decide +kernel)
  have atQ : q.pc = addr l.actualEntry 192 := advanceAt pc
  have readyQ : Ready l q := readyTransport ready rfl rfl
  have step1 := jump ⟨48, by decide⟩ readyQ atQ 8 (by decide +kernel)
  have target : q.pc + (8 : Word) = addr l.actualEntry 200 := by
    rw [atQ]
    simp [addr, BitVec.add_assoc]
  rw [target] at step1
  exact step0.append step1

theorem insertFromEnd {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 196) :
    Fragment l s [plain l.actualEntry 196] [] (moved s 13 (w s 24)) :=
  moveRegisterExec ⟨49, by decide⟩ ready pc 13 24 (by decide +kernel)

theorem removeReturnJump {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 156) :
    Fragment l s [plain l.actualEntry 156] [] (s.setPC (addr l.actualEntry 224)) := by
  have step := jump ⟨39, by decide⟩ ready pc 68 (by decide +kernel)
  have target : s.pc + (68 : Word) = addr l.actualEntry 224 := by
    rw [pc]
    simp [addr, BitVec.add_assoc]
  rw [target] at step
  exact step

def loweredWord (s : State) := stored s (w s 9) (w s 22)

def lowerChecked (s : State) : State :=
  cmpBranchResult (moved (loweredWord s) 13 (w s 25 + 1)) 13 24 .atLeast 108

theorem lowerRange {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) (pc : s.pc = addr l.actualEntry 104)
    (within : HelperWrites b.space.base (w s 9)) (write : s.mem.canWrite (w s 9) 8 = true) :
    let t := lowerChecked s
    Fragment l s [storedWord (addr l.actualEntry 104) (w s 9), plain l.actualEntry 108,
      plain l.actualEntry 112, plain l.actualEntry 116] [] t ∧
    t.pc = addr l.actualEntry (if (w s 24).toNat ≤ (w s 25 + 1).toNat then 224 else 120) ∧
    t.mem = s.mem.write64 (w s 9) (w s 22) ∧ Ready l t ∧
    w t 13 = w s 25 + 1 ∧ (∀ r : BitVec 5, r ≠ 13#5 → w t r = w s r) := by
  let q := loweredWord s
  let m := moved q 13 (w s 25 + 1)
  have addr0 : w s 9 + (0 : Word) = w s 9 := BitVec.add_zero _
  have first := storeWordExec ⟨26, by decide⟩ ready pc (.gpr 22) (.gpr 9) 0 (by decide +kernel)
    (by rfl) (addr0.symm ▸ write)
  change Fragment l s [storedWord s.pc (w s 9 + (0 : Word))] []
    (stored s (w s 9 + (0 : Word)) (w s 22)) at first
  rw [addr0] at first
  have readyQ := writeRangeKeepsReady g ready within (w s 22)
  have pcQ : q.pc = addr l.actualEntry 108 := advanceAt pc
  have plus : Fragment l q [plain l.actualEntry 108] [] m :=
    plusOne ⟨27, by decide⟩ readyQ pcQ 13 25 (by decide +kernel)
  have readyM : Ready l m := readyTransport readyQ rfl rfl
  have pcM : m.pc = addr l.actualEntry 112 := advanceAt pcQ
  have rest := compareBranch ⟨28, by decide⟩ ⟨29, by decide⟩ rfl readyM pcM 13 24 .atLeast 108
    (by decide +kernel) (by decide +kernel)
  have keep : SameRegisters m (lowerChecked s) := cmpBranchKeeps m 13 24 .atLeast 108
  have reg13 : w m 13 = w s 25 + 1 := movedSelf q 13 (by decide) _
  have reg24 : w m 24 = w s 24 := movedOther q 13 24 (by decide) _
  refine ⟨?_, ?_, keep.memory, readyTransport readyM keep.memory keep.status, ?_, ?_⟩
  · simpa only [pc] using (first.append plus).append rest
  · unfold lowerChecked
    change (cmpBranchResult m 13 24 .atLeast 108).pc = _
    rw [cmpBranchPC pcM, reg13, reg24]
    simp [Condition.test, addr, BitVec.add_assoc, apply_ite]
  · have same : w (lowerChecked s) 13 = w m 13 := by
      simp only [w, State.readReg64, keep.general]
    exact same.trans reg13
  · intro r other
    have same : w (lowerChecked s) r = w m r := by
      simp only [w, State.readReg64, keep.general]
    exact same.trans (movedOther q 13 r other _)

def pairReadAt (low high base : BitVec 5) (off : Word) : Instr :=
  .ldp .W64 false (.gpr low) (.gpr high) (.Offset (.gpr base) off)

def pairLoaded (s : State) (low high : BitVec 5) (p : Address) : State :=
  ((s.writeReg64 (.gpr low) (s.mem.read64 p)).writeReg64
    (.gpr high) (s.mem.read64 (p + 8#64))).advancePC

theorem pairLoadExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (low high base : BitVec 5) (off : Word) (decoded : instAt site = some (pairReadAt low high base off))
    (lo : s.mem.canRead (w s base + off) 8 = true)
    (hi : s.mem.canRead (w s base + off + 8#64) 8 = true) :
    Fragment l s [pairRead l.actualEntry (4 * site.val) (w s base + off)] []
      (pairLoaded s low high (w s base + off)) := by
  let i := pairReadAt low high base off
  have eval : (slice l .recv).evalInst i s = pairLoaded s low high (w s base + off) := by
    change (if !(s.mem.canRead (w s base + off) 8 && s.mem.canRead (w s base + off + 8#64) 8)
      then _ else _) = _
    rw [lo, hi]
    rfl
  have executed := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc decoded) (recvScalar site decoded) (Fragment.done ((slice l .recv).evalInst i s))
  rw [eval] at executed
  simpa [i, callsAt, observe, pairReadAt, evalAddrMode, pairRead, pc, w] using executed

private theorem pairRegs (s : State) (p : Address) (lo hi r : BitVec 5)
    (differentLo : r ≠ lo) (differentHi : r ≠ hi) :
    w (pairLoaded s lo hi p) r = w s r := by
  exact (movedOther (s.writeReg64 (.gpr lo) (s.mem.read64 p)) hi r differentHi _).trans
    (movedOther s lo r differentLo _)

def bridgeChecked (s : State) : State :=
  let q := pairLoaded s 14 15 (w s 9 + 16)
  let m := moved q 15 (s.mem.read64 (w s 9 + 16 + 8#64) + 1)
  cmpBranchResult m 15 22 .unequal 92

theorem bridgeTest {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 120)
    (lo : s.mem.canRead (w s 9 + 16) 8 = true)
    (hi : s.mem.canRead (w s 9 + 16 + 8#64) 8 = true) :
    let p := w s 9 + 16
    let t := bridgeChecked s
    Fragment l s [pairRead l.actualEntry 120 p, plain l.actualEntry 124, plain l.actualEntry 128,
      plain l.actualEntry 132] [] t ∧
    t.pc = addr l.actualEntry (if s.mem.read64 (p + 8#64) + 1 = w s 22 then 136 else 224) ∧
    t.mem = s.mem ∧ Ready l t ∧
    w t 14 = s.mem.read64 p ∧ (∀ r : BitVec 5, r ≠ 14#5 → r ≠ 15#5 → w t r = w s r) := by
  let p := w s 9 + 16
  let q := pairLoaded s 14 15 p
  let m := moved q 15 (s.mem.read64 (p + 8#64) + 1)
  have step0 : Fragment l s [pairRead l.actualEntry 120 p] [] q :=
    pairLoadExec ⟨30, by decide⟩ ready pc 14 15 9 16 (by decide +kernel) lo hi
  have readyQ : Ready l q := readyTransport ready rfl rfl
  have pcQ : q.pc = addr l.actualEntry 124 := advanceAt pc
  have r15 : w q 15 = s.mem.read64 (p + 8#64) :=
    movedSelf (s.writeReg64 (.gpr 14) (s.mem.read64 p)) 15 (by decide) _
  have step1 := plusOne ⟨31, by decide⟩ readyQ pcQ 15 15 (by decide +kernel)
  rw [r15] at step1
  have readyM : Ready l m := readyTransport readyQ rfl rfl
  have pcM : m.pc = addr l.actualEntry 128 := advanceAt pcQ
  have step2 := compareBranch ⟨32, by decide⟩ ⟨33, by decide⟩ rfl readyM pcM 15 22
    .unequal 92 (by decide +kernel) (by decide +kernel)
  have keep : SameRegisters m (bridgeChecked s) := cmpBranchKeeps _ _ _ _ _
  have r15' : w m 15 = s.mem.read64 (p + 8#64) + 1 := movedSelf _ _ (by decide) _
  have r22 : w m 22 = w s 22 :=
    (movedOther q 15 22 (by decide) _).trans (pairRegs s p 14 15 22 (by decide) (by decide))
  refine ⟨(step0.append step1).append step2, ?_, keep.memory, readyTransport readyM keep.memory keep.status,
    ?_, ?_⟩
  · change (cmpBranchResult m 15 22 .unequal 92).pc = _
    rw [cmpBranchPC pcM, r15', r22]
    simp [p, Condition.test, addr, BitVec.add_assoc, apply_ite]
  · have same : w (bridgeChecked s) 14 = w m 14 := by
      simp only [w, State.readReg64, keep.general]
    have readQ : w q 14 = s.mem.read64 p :=
      (movedOther (s.writeReg64 (.gpr 14) (s.mem.read64 p)) 15 14 (by decide) _).trans
        (movedSelf s 14 (by decide) _)
    exact same.trans ((movedOther q 15 14 (by decide) _).trans readQ)
  · intro r loDiff hiDiff
    have same : w (bridgeChecked s) r = w m r := by
      simp only [w, State.readReg64, keep.general]
    exact same.trans ((movedOther q 15 r hiDiff _).trans (pairRegs s p 14 15 r loDiff hiDiff))

theorem storeBridge {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (ready : Ready l s) (pc : s.pc = addr l.actualEntry 136)
    (within : HelperWrites b.space.base (w s 9)) (write : s.mem.canWrite (w s 9) 8 = true) :
    let t := stored s (w s 9) (w s 14)
    Fragment l s [storedWord (addr l.actualEntry 136) (w s 9)] [] t ∧
      t.pc = addr l.actualEntry 140 ∧ Ready l t := by
  have zero : w s 9 + (0 : Word) = w s 9 := BitVec.add_zero _
  have step := storeWordExec ⟨34, by decide⟩ ready pc (.gpr 14) (.gpr 9) 0 (by decide +kernel)
    (by rfl) (zero.symm ▸ write)
  change Fragment l s [storedWord s.pc (w s 9 + (0 : Word))] []
    (stored s (w s 9 + (0 : Word)) (w s 14)) at step
  rw [zero, pc] at step
  exact ⟨step, advanceAt pc, writeRangeKeepsReady g ready within (w s 14)⟩

end Quic.RecvPN.ARM64
