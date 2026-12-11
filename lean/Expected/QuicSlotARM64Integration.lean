import Expected.QuicSlotARM64Run

namespace Quic.Slot.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
open Registered (LinkedCall incoming)

def StateLayout (s : State) (kind : TableKind) (size : Nat) : Prop :=
  Layout kind (s.readReg64 (.gpr 4)) (readInput s 0) (readInput s 1) (readInput s 2) size

def DataRegions (s : State) (size : Nat) (trace : List Observation) : Prop :=
  (∀ pc input output, (pc, input, output) ∈ trace →
    ∀ address width, input = some (address, width) →
    (∃ r : BitVec 5, r ∈ [0,1,2,3] ∧ address = s.readReg64 (.gpr r) ∧ width = 8) ∨
    (InRange s ∧ width = 4 ∧ Fits ⟨s.readReg64 (.gpr 4), size⟩ ⟨.read, address, width⟩)) ∧
  (∀ pc input output, (pc, input, output) ∈ trace →
    ∀ address width, output = some (address, width) →
    address = s.readReg64 (.gpr 5) ∧ width = 8)

def ByteEffects (s t : State) : Prop :=
  (∀ i, i < 8 → t.mem.read8 (s.readReg64 (.gpr 5) + BitVec.ofNat 64 i) =
    ((desired s) >>> (8 * i)).setWidth 8) ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.readReg64 (.gpr 5) + BitVec.ofNat 64 i) →
    t.mem.read8 address = s.mem.read8 address)

def RegionsExpected : Prop := ∀ base s kind size trace t,
  Entry base s → StateLayout s kind size → Complete base s trace t → DataRegions s size trace

def BytesExpected : Prop := ∀ base s trace t,
  Entry base s → Complete base s trace t → ByteEffects s t

def CallerExpected : Prop := ∀ (p : Profile) (load : Load p) s kind trace t,
  (p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm) →
  s.readReg64 (.gpr 30) = load.actualCall + 4 →
  Entry load.actualEntry s → Complete load.actualEntry s trace t →
  LinkedCall p load s.mem.read8 (fun a n => s.mem.canExec a n = true)
    kind (s.readReg64 (.gpr 4)) s.sp
    (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 2))
    (s.readReg64 (.gpr 3)) (s.readReg64 (.gpr 5)) →
  ∃ site ∈ incoming p, site.kind = kind ∧
    t.pc = load.actualCall + 4 ∧
    load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
    Registered.decodeContinuation p site.continuation = some (Registered.Frame.forProfile p) ∧
    Registered.continueAt (Registered.Frame.forProfile p) (s.readReg64 (.gpr 4)) s.sp
      t.mem.read64 = pointer (s.readReg64 (.gpr 4)) (desired s)

end Quic.Slot.ARM64
