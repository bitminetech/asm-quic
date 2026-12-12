import Proofs.QuicStreamCreditARM64Math

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline

set_option linter.unusedSimpArgs false

def Side.firstLoad (side : Side) : Nat := side.math - 3

def Side.stateReg : Side → BitVec 5
  | .stream => 2
  | .connection => 1

def Side.windowOffset : Side → Nat
  | .stream => configStreamOffset
  | .connection => configConnectionOffset

def Side.doneOffset : Side → Nat
  | .stream => streamDoneOffset
  | .connection => connectionDoneOffset

def Side.maxOffset : Side → Nat
  | .stream => streamMaxOffset
  | .connection => connectionMaxOffset

def Side.flagsOffset : Side → Nat
  | .stream => streamFlagsOffset
  | .connection => connectionFlagsOffset

def Side.slot (side : Side) (b : Buffers) : Address :=
  match side with
  | .stream => b.stream
  | .connection => b.connection

def Side.loadTrace (side : Side) (base : Address) (b : Buffers) : List Access :=
  [readAt base side.firstLoad (address b.config side.windowOffset),
    readAt base (side.firstLoad + 1) (address (side.slot b) side.doneOffset),
    readAt base (side.firstLoad + 2) (address (side.slot b) side.maxOffset)]

theorem loadBlock (side : Side) (base stop : Address) (s : Machine)
    (ready : Ready base stop s) (start : s.pc = site base side.firstLoad)
    (winRead : s.mem.canRead (address (buffers s).config side.windowOffset) 8 = true)
    (doneRead : s.mem.canRead (address (side.slot (buffers s)) side.doneOffset) 8 = true)
    (maxRead : s.mem.canRead (address (side.slot (buffers s)) side.maxOffset) 8 = true) :
    let win := s.mem.read64 (address (buffers s).config side.windowOffset)
    let done := s.mem.read64 (address (side.slot (buffers s)) side.doneOffset)
    let limit := s.mem.read64 (address (side.slot (buffers s)) side.maxOffset)
    ∃ t, Walk base stop (side.loadTrace base (buffers s)) s t ∧
      t.pc = site base side.math ∧ t.status = .Running ∧ t.mem = s.mem ∧
      reg t 10 = win ∧ reg t 11 = done ∧ reg t 12 = limit ∧
      buffers t = buffers s ∧ reg t 9 = reg s 9 ∧ reg t 15 = reg s 15 ∧ preserved s t := by
  intro win done limit
  let i := side.firstLoad
  let q1 := (s.writeReg64 (.gpr 10) win).setPC (site base (i+1))
  let q2 := (q1.writeReg64 (.gpr 11) done).setPC (site base (i+2))
  let t := (q2.writeReg64 (.gpr 12) limit).setPC (site base side.math)
  have w0 : Walk base stop [readAt base i (address (buffers s).config side.windowOffset)] s q1 := by
    apply atStep ready (by cases side <;> decide) start
    · cases side <;> simp [observation, instructions, readAt, i, Side.firstLoad, Side.math, start] <;> rfl
    · have eq : eval (program base) i s = (program base).evalInst
          (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) (BitVec.ofNat 64 side.windowOffset))) s :=
        by cases side <;> rfl
      rw [eq, loadWord _ s 10 0 _ winRead]
      exact advance base i _ start
  have w1 : Walk base stop [readAt base (i+1) (address (side.slot (buffers s)) side.doneOffset)] q1 q2 := by
    apply atStep (show Ready base stop q1 from ⟨ready.loaded, ready.live, ready.apart⟩)
      (by cases side <;> decide) rfl
    · cases side <;> rfl
    · have eq : eval (program base) (i+1) q1 = (program base).evalInst
          (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr side.stateReg) (BitVec.ofNat 64 side.doneOffset))) q1 :=
        by cases side <;> rfl
      have readable : q1.mem.canRead (reg q1 side.stateReg + BitVec.ofNat 64 side.doneOffset) 8 = true := by
        cases side <;> exact doneRead
      rw [eq, loadWord _ q1 11 side.stateReg _ readable]
      cases side <;> exact advance base (i+1) _ rfl
  have w2 : Walk base stop [readAt base (i+2) (address (side.slot (buffers s)) side.maxOffset)] q2 t := by
    apply atStep (show Ready base stop q2 from ⟨ready.loaded, ready.live, ready.apart⟩)
      (by cases side <;> decide) rfl
    · cases side <;> rfl
    · have eq : eval (program base) (i+2) q2 = (program base).evalInst
          (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr side.stateReg) (BitVec.ofNat 64 side.maxOffset))) q2 :=
        by cases side <;> rfl
      have readable : q2.mem.canRead (reg q2 side.stateReg + BitVec.ofNat 64 side.maxOffset) 8 = true := by
        cases side <;> exact maxRead
      rw [eq, loadWord _ q2 12 side.stateReg _ readable]
      cases side <;> exact advance base (i+2) _ rfl
  refine ⟨t, (w0.append w1).append w2, rfl, ready.live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, rfl⟩
  intro r h0 h9 h10 h11 h12 h13 h15
  change r ≠ 10#5 at h10
  change r ≠ 11#5 at h11
  change r ≠ 12#5 at h12
  simp [t, q2, q1, State.setPC, State.writeReg64, RegFile.write, RegFile.read, h10, h11, h12]

end Quic.StreamCredit.ARM64
