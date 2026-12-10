import Expected.QuicGet24Contract
import Requirements.QuicGet24RISCV64Equal

noncomputable section
namespace Quic.Get24.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Contract

structure LoadedEntry (load : Load .linuxRV) (c : Context) : Prop where
  entry : c.p.pc = load.actualEntry
  aligned : c.p.pc.toNat % 4 = 0
  continuation : c.p.target = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid

def publicKey (c : Context) : Public := ⟨c.p.pc, c.input, c.output, c.stack, c.p.target⟩

def All (P : Context → Prop) : Prop :=
  ∀ load c, LoadedEntry load c → P c

private def after (steps : Nat) (s : RAMMachine) (r : Register) : Option (RegisterType r) :=
  match (retireSteps steps).run s with
  | .ok true t => t.regs.get? r
  | _ => none

def Trace (c : Context) : Prop :=
  ((List.range 10).map fun i => after i c.p.entry .PC) =
    (fetches .linuxRV c.p.pc).map (fun e => some e.address) ∧
  [after 0 c.p.entry .x10, (after 1 c.p.entry .x10).map (· + 1),
    (after 2 c.p.entry .x10).map (· + 2), after 7 c.p.entry .x11] =
    (dataAccesses .linuxRV (publicKey c)).map (fun e => some e.address)

def ordinary : instruction → Bool
  | .LOAD (_, _, _, true, 1) | .STORE (_, _, _, 8) | .C_SLLI _
  | .RTYPE (_, _, _, .OR) | .C_LI _ | .C_JR (.Regidx 1) => true
  | _ => false

def requirementsFor : Baseline.Requirements := Contract.requirements
  { image := bytes
    status := All fun c => (call10 c.p).regs.get? .x10 = some 0
    capacity := All fun c => (call10 c.p).regs.get? .x10 ≠ some 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All fun c => (call10 c.p).regs.get? .x10 ≠ some 0 → (call10 c.p).mem = c.p.entry.mem
    commits := All fun c => (call10 c.p).regs.get? .x10 = some 0 ∧
      (∀ i, i < 8 → outputByte c i = ((referenceWord c >>> (8 * i)).setWidth 8))
    footprint := All fun c => Footprint .linuxRV (publicKey c) ∧ Trace c ∧
      (∀ index, (∀ i, i < 8 → index ≠ (c.p.physical + BitVec.ofNat 64 i).toNat) →
        (call10 c.p).mem[index]? = c.p.entry.mem[index]?)
    abi := CallGuarantee ∧ All fun c =>
      (call10 c.p).choiceState = c.p.entry.choiceState ∧
      (call10 c.p).tags = c.p.entry.tags ∧
      (call10 c.p).cycleCount = c.p.entry.cycleCount ∧
      (call10 c.p).sailOutput = c.p.entry.sailOutput
    execution := All fun c => (retireSteps (Profile.linuxRV.steps)).run c.p.entry = .ok true (call10 c.p)
    trace := All Trace
    disclosure := ReferenceGuarantee ∧ FrameGuarantee
    timing := All fun c => Trace c ∧ ∀ timing env other,
      publicKey c = publicKey other →
      duration timing env .linuxRV (publicKey c) = duration timing env .linuxRV (publicKey other)
    interaction := instructions.all ordinary = true }

def LinuxExpected : Prop := Baseline.Equal requirementsFor

end Quic.Get24.RISCV64
