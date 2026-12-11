import Expected.QuicSlotRVRun
import Expected.QuicSlotCall

noncomputable section
namespace Quic.Slot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract
open Registered (LinkedCall incoming)

abbrev Scope := Word → Nat → MemoryAccessType mem_payload → Prop

def Complete (m : LinuxMapping) (s : RAMMachine) (a : Arguments) (t : RAMMachine) : Prop :=
  (retireSteps (executionPath m a).length).run s = .ok true t

def BytesExpected : Prop := ∀ m s a footprint scope t,
  Context m s a footprint scope → Complete m s a t →
  (∀ i, i < 8 → t.mem[(a.physical + BitVec.ofNat 64 i).toNat]? =
    some (((desired m a) >>> (8 * i)).setWidth 8)) ∧
  (∀ address, (∀ i, i < 8 → address ≠ (a.physical + BitVec.ofNat 64 i).toNat) →
    t.mem[address]? = s.mem[address]?)

def physicalByte (s : RAMMachine) (base : Word) (i : Nat) : BitVec 8 :=
  s.mem[(base + BitVec.ofNat 64 i).toNat]?.getD 0

def physicalWord (s : RAMMachine) (base : Word) : Word :=
  physicalByte s base 7 ++ physicalByte s base 6 ++ physicalByte s base 5 ++ physicalByte s base 4 ++
    physicalByte s base 3 ++ physicalByte s base 2 ++ physicalByte s base 1 ++ physicalByte s base 0

def CallerExpected : Prop := ∀ (load : Load .linuxRV) m s a footprint (scope : Scope) t kind stack
    (physicalOf : Word → Word),
  a.base = load.actualEntry → a.target = load.actualCall + 4 →
  Context m s a footprint scope → Complete m s a t →
  LinkedCall .linuxRV load m.byteAt (fun base n => ∀ i, i < n → m.executable (base + BitVec.ofNat 64 i))
    kind a.state stack a.tablePtr a.countPtr a.stridePtr a.handlePtr a.output →
  physicalOf a.output = a.physical →
  ∃ site ∈ incoming .linuxRV, site.kind = kind ∧
    t.regs.get? .PC = some (load.actualCall + 4) ∧
    load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
    Registered.decodeContinuation .linuxRV site.continuation = some (Registered.Frame.forProfile .linuxRV) ∧
    Registered.continueAt (Registered.Frame.forProfile .linuxRV) a.state stack
      (fun virtual => physicalWord t (physicalOf virtual)) = pointer a.state (desired m a)

end Quic.Slot.RISCV64
