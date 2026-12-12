import Proofs.QuicStreamCreditARM64Loads
import Proofs.QuicStreamCreditARM64Memory

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def writeAt (base : Address) (i : Nat) (a : Address) : Access := ⟨site base i, 4, none, some (a, 8)⟩

def Side.flag : Side → Word
  | .stream => maxStreamData
  | .connection => maxData

def Side.maxAddress (side : Side) (b : Buffers) : Address := address (side.slot b) side.maxOffset
def Side.flagsAddress (side : Side) (b : Buffers) : Address := address (side.slot b) side.flagsOffset

def Side.flagsReadTrace (side : Side) (base : Address) (b : Buffers) : List Access :=
  match side with
  | .stream => []
  | .connection => [readAt base (side.math + 8 + 1) (side.flagsAddress b)]

def Side.commitTrace (side : Side) (base : Address) (b : Buffers) : List Access :=
  let i := side.math + 8
  [writeAt base i (side.maxAddress b)] ++
  side.flagsReadTrace base b ++
  [plain base (side.skip - 2), writeAt base (side.skip - 1) (side.flagsAddress b)]

def Side.commitMemory (side : Side) (mem : Memory) (b : Buffers) (max flags : Word) : Memory :=
  (mem.write64 (side.maxAddress b) max).write64 (side.flagsAddress b) (flags ||| side.flag)

def ApartWords (read write : Address) : Prop :=
  ∀ i < 8, ∀ j < 8, address read i ≠ address write j

theorem commitBlock (side : Side) (base stop : Address) (s : Machine)
    (ready : Ready base stop s) (start : s.pc = site base (side.math + 8))
    (value flags : Word) (lim : reg s 11 = value)
    (flagReg : side = .stream → reg s 9 = flags)
    (flagMem : side = .connection → s.mem.read64 (side.flagsAddress (buffers s)) = flags)
    (flagRead : side = .connection → s.mem.canRead (side.flagsAddress (buffers s)) 8 = true)
    (maxWrite : s.mem.canWrite (side.maxAddress (buffers s)) 8 = true)
    (flagsWrite : s.mem.canWrite (side.flagsAddress (buffers s)) 8 = true)
    (within : CodeApart base (side.maxAddress (buffers s)) 8)
    (apart : ApartWords (side.flagsAddress (buffers s)) (side.maxAddress (buffers s))) :
    ∃ t, Walk base stop (side.commitTrace base (buffers s)) s t ∧
      t.pc = site base side.skip ∧ t.status = .Running ∧
      t.mem = side.commitMemory s.mem (buffers s) value flags ∧
      buffers t = buffers s ∧ reg t 15 = reg s 15 ∧ preserved s t := by
  let i := side.math + 8
  let midMem := s.mem.write64 (side.maxAddress (buffers s)) value
  let q1 := (s.setMem midMem).setPC (site base (i+1))
  have w0 : Walk base stop [writeAt base i (side.maxAddress (buffers s))] s q1 := by
    apply atStep ready (by cases side <;> decide) start
    · cases side <;> simp [observation, writeAt, instructions, i, Side.math, start] <;> rfl
    · have eq : eval (program base) i s = (program base).evalInst
          (.str .X64 (.gpr 11) (.Offset (.gpr side.stateReg) (BitVec.ofNat 64 side.maxOffset))) s :=
        by cases side <;> rfl
      have wr : s.mem.canWrite (reg s side.stateReg + BitVec.ofNat 64 side.maxOffset) 8 = true := by
        cases side <;> exact maxWrite
      rw [eq, storeWord _ s 11 side.stateReg _ wr]
      change (s.setMem (s.mem.write64 (reg s side.stateReg + BitVec.ofNat 64 side.maxOffset) (reg s 11))).advancePC = q1
      rw [lim]
      cases side <;> exact advance base i _ start
  have ready1 : Ready base stop q1 := ⟨image_write64 ready.loaded within value, ready.live, ready.apart⟩
  let q2 :=
    match side with
    | .stream => q1
    | .connection => (q1.writeReg64 (.gpr 9) flags).setPC (site base (i+2))
  have pc2 : q2.pc = site base (side.skip - 2) := by cases side <;> rfl
  have memory2 : q2.mem = midMem := by cases side <;> rfl
  have ready2 : Ready base stop q2 := by cases side <;> exact ⟨ready1.loaded, ready.live, ready.apart⟩
  have flag2 : reg q2 9 = flags := by cases side <;> first | exact flagReg rfl | rfl
  have w1 : Walk base stop
      (side.flagsReadTrace base (buffers s))
      q1 q2 := by
    cases side with
    | stream => exact .nil _
    | connection =>
      apply atStep ready1 (by decide) (i := i+1) rfl
      · rfl
      · have readGrant : q1.mem.canRead (reg q1 1 + 72) 8 = true :=
          readable_write64 _ _ _ _ _ (flagRead rfl)
        have orig : readWord q1 1 72 = flags :=
          (read64_write64_other _ _ _ _ apart).trans (flagMem rfl)
        have hload := loadWord (program base) q1 9 1 72 readGrant
        change (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 72)) q1 = _
        rw [hload, orig]
        exact advance base (i+1) _ rfl
  let q3 := (q2.writeReg64 (.gpr 9) (flags ||| side.flag)).setPC (site base (side.skip - 1))
  have w2 : Walk base stop [plain base (side.skip - 2)] q2 q3 := by
    apply atStep ready2 (by cases side <;> decide) pc2
    · cases side <;> rfl
    · have eq : eval (program base) (side.skip - 2) q2 = (program base).evalInst
          (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) side.flag) q2 := by cases side <;> rfl
      rw [eq]
      have effect : (program base).evalInst (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) side.flag) q2 =
          (q2.writeReg64 (.gpr 9) (reg q2 9 ||| side.flag)).advancePC := by
        simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg]
      rw [effect, flag2]
      cases side <;> exact advance base _ _ pc2
  let t := (q3.setMem (side.commitMemory s.mem (buffers s) value flags)).setPC (site base side.skip)
  have w3 : Walk base stop [writeAt base (side.skip - 1) (side.flagsAddress (buffers s))] q3 t := by
    apply atStep (show Ready base stop q3 from ⟨ready2.loaded, ready2.live, ready2.apart⟩)
      (by cases side <;> decide) rfl
    · cases side <;> rfl
    · have eq : eval (program base) (side.skip - 1) q3 = (program base).evalInst
          (.str .X64 (.gpr 9) (.Offset (.gpr side.stateReg) (BitVec.ofNat 64 side.flagsOffset))) q3 :=
        by cases side <;> rfl
      have wr : q3.mem.canWrite (reg q3 side.stateReg + BitVec.ofNat 64 side.flagsOffset) 8 = true := by
        cases side <;> exact (writable_write64 _ _ _ _ _).trans flagsWrite
      rw [eq, storeWord _ q3 9 side.stateReg _ wr]
      cases side <;> exact advance base _ _ rfl
  refine ⟨t, ?_, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simpa only [Side.commitTrace, i, List.append_assoc] using
      (w0.append w1).append (w2.append w3)
  · cases side <;> exact ready.live
  · cases side <;> rfl
  · cases side <;> rfl
  · refine ⟨?_, ?_⟩
    · intro r h0 h9 h10 h11 h12 h13 h15
      change r ≠ 9#5 at h9
      cases side <;> simp [t, q3, q2, q1, State.setMem, State.setPC, State.writeReg64, RegFile.read, RegFile.write, h9]
    · cases side <;> rfl

end Quic.StreamCredit.ARM64
