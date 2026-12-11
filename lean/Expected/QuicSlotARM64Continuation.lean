import Expected.QuicSlotARM64Integration

namespace Quic.Slot.ARM64
open Arm64 Quic.Put24.Contract

def continuationWords : List (BitVec 32) := [0xf94013e0, 0xb4000040, 0x8b000360, 0xa8c37bfd, 0xd65f03c0]
def continuationProgram (base : Word) : Program := Program.ofWords base continuationWords

def observeContinuation (s : State) (i : Instr) : Observation :=
  match i with
  | .ldp .W64 _ _ _ (.PostIndex .sp _) => (s.pc, some (s.sp, 16), none)
  | _ => observe s i

inductive Continued (p : Program) : State → List Observation → State → Prop
  | done (s : State) : Continued p s [] s
  | next {s t : State} {events : List Observation} {i : Instr} :
      s.status = .Running → p.fetchMem s.mem s.pc = some i →
      Continued p (p.evalInst i s) events t →
      Continued p s (observeContinuation s i :: events) t

structure ContinueEntry (load : Load p) (site : Registered.Site) (s : State) : Prop where
  member : site ∈ Registered.incoming p
  pc : s.pc = load.actualCall + 4
  live : s.status = .Running
  loaded : ∀ off, off < 20 →
    let addr := load.actualCall + 4 + BitVec.ofNat 64 off
    ∀ h : off < site.continuation.length, s.mem.read8 addr = site.continuation[off].toBitVec
  exec : ∀ off : Nat, off < 5 →
    let pc := load.actualCall + 4 + BitVec.ofNat 64 (4 * off)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true
  stackAligned : s.spAligned = true
  readers : s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead s.sp 8 = true ∧
    s.mem.canRead (s.sp + 8) 8 = true

def ContinueMachineExpected : Prop := ∀ (p : Profile) (load : Load p) site s,
  (p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm) → ContinueEntry load site s →
  let base := load.actualCall + 4
  let output := s.sp + 32
  let offset := s.mem.read64 output
  let idle : Word → Observation := fun (i : Word) => (base + i, none, none)
  ∃ trace t, Continued (continuationProgram base) s trace t ∧
    trace = ([(base, some (output, 8), none), idle 4] : List Observation) ++
      (if offset = 0 then [] else [idle 8]) ++ [(base + 12, some (s.sp, 16), none), idle 16] ∧
    t.mem = s.mem ∧ t.pc = s.mem.read64 (s.sp + 8) ∧ t.status = .Running ∧ t.sp = s.sp + 48 ∧
    t.readReg64 (.gpr 0) = pointer (s.readReg64 (.gpr 27)) offset ∧
    t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧ t.readReg64 .lr = s.mem.read64 (s.sp + 8) ∧
    ∀ r : BitVec 5, r ≠ 0 → r ≠ 29 → r ≠ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

end Quic.Slot.ARM64
