import Expected.QuicAppendInBaseline
import Expected.QuicAppendInLeafRISCV64

noncomputable section
namespace Quic.AppendIn.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.AppendIn.Leaf Quic.RISCV64.LinuxRAM
open Leaf.RISCV64 (Guest view)

def lowHalf : BitVec 16 := 0xc06f
def highHalf : BitVec 16 := 0x961f

def atLeaf (i : Invocation .linuxRV) (s : Guest) : Guest :=
  {s with machine := put (put s.machine .nextPC i.leaf.actualEntry) .PC i.leaf.actualEntry}

structure Ready (i : Invocation .linuxRV) (s : Guest) : Prop where
  pc : s.machine.regs.get? .PC = some i.wrapper.actualEntry
  aligned : i.wrapper.actualEntry.toNat % 2 = 0
  misa : s.machine.regs.get? .misa = some 0x800000000014112d
  senvcfg : s.machine.regs.get? .senvcfg = some 0
  menvcfg : s.machine.regs.get? .menvcfg = some 0
  user : s.machine.regs.get? .cur_privilege = some .User
  fetch : InitialFetchGranules (view s s.machine) s.machine i.wrapper.actualEntry lowHalf highHalf
  leaf : Leaf.RISCV64.Loaded i.leaf (atLeaf i s)

def execute : instruction → SailM ExecutionResult
  | .JAL (off, dst) => execute_JAL off dst
  | _ => pure (.Illegal_Instruction ())

def fetchedStep : SailM (Option Access) := do
  match ← Leaf.RISCV64.fetchDecode with
  | none => return none
  | some inst =>
    let event ← Leaf.RISCV64.observe inst
    if ← retireDecoded execute 4 inst then return some event else return none

def fetched (i : Invocation .linuxRV) (s : Guest) (e : Access) (t : Guest) : Prop :=
  s.machine.regs.get? .PC ≠ some (continuation i.leaf) ∧
    fetchedStep.run s.machine = .ok (some e) t.machine ∧ {t with machine := s.machine} = s

def target : Target .linuxRV :=
  ⟨Leaf.RISCV64.machine, Ready, fetched⟩

def LinuxExpected : Prop := Baseline.Equal (requirements target)

end Quic.AppendIn.RISCV64
