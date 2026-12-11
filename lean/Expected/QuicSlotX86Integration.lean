import Expected.QuicSlotX86Run

namespace Quic.Slot.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
open Registered (LinkedCall incoming)

def StateLayout (s : Cpu) (kind : TableKind) (size : Nat) : Prop :=
  Layout kind s.regs.r8 (table s) (count s) (stride s) size

def DataRegions (s : Cpu) (size : Nat) (trace : List Observation) : Prop :=
  (∀ pc input output, (pc, input, output) ∈ trace →
    ∀ address width, input = some (address, width) →
    (address ∈ [s.regs.rcx, s.regs.rsi, s.regs.rdx, s.regs.rdi, s.regs.rsp] ∧ width = 8) ∨
    (InRange s ∧ width = 4 ∧ Fits ⟨s.regs.r8, size⟩ ⟨.read, address, width⟩)) ∧
  (∀ pc input output, (pc, input, output) ∈ trace →
    ∀ address width, output = some (address, width) → address = s.regs.r9 ∧ width = 8)

def ByteEffects (s t : Cpu) : Prop :=
  (∀ i, i < 8 → t.mem.read (s.regs.r9 + BitVec.ofNat 64 i) =
    ((desired s) >>> (8 * i)).setWidth 8) ∧
  (∀ address, (∀ i, i < 8 → address ≠ s.regs.r9 + BitVec.ofNat 64 i) → t.mem.read address = s.mem.read address)

def RegionsExpected : Prop := ∀ base s kind size trace t,
  Entry base s → StateLayout s kind size → Complete base s trace t → DataRegions s size trace

def BytesExpected : Prop := ∀ base s trace t,
  Entry base s → Complete base s trace t → ByteEffects s t

def CallerExpected : Prop := ∀ (p : Profile) (load : Load p) s kind trace t executable,
  (p = .linuxX86 ∨ p = .windowsX86 ∨ p = .macosX86) →
  s.mem.readSize .q s.regs.rsp = load.actualCall + 5 →
  Entry load.actualEntry s → Complete load.actualEntry s trace t →
  LinkedCall p load s.mem.read executable kind s.regs.r8 (s.regs.rsp + 8)
    s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.r9 →
  ∃ site ∈ incoming p, site.kind = kind ∧
    t.rip = load.actualCall + 5 ∧
    load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
    Registered.decodeContinuation p site.continuation = some (Registered.Frame.forProfile p) ∧
    Registered.continueAt (Registered.Frame.forProfile p) s.regs.r8 t.regs.rsp
      (t.mem.readSize .q) = pointer s.regs.r8 (desired s)

end Quic.Slot.X86_64
