import Models.QuicDetectLossRISCV64
import Expected.QuicDetectLossLinkedArtifact

noncomputable section

namespace Quic.DetectLoss.RISCV64.Linked

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Expected (MachineEvent Word)

def bytes := LinkedArtifact.rvImage ++ LinkedArtifact.fetchPadding .linuxRV
def offsets := LinkedArtifact.offsets .linuxRV
def halfword (off : Nat) : BitVec 16 := bytes[off + 1]!.toBitVec ++ bytes[off]!.toBitVec
def width (off : Nat) : Nat := if halfword off &&& 3 = 3 then 4 else 2

/-- The request occupies the old lookup words and the adjacent scratch word.
Subsequent instructions preserve their data accesses at translated offsets. -/
def dataAccess (off : Nat) : Option (Bool × Register × Word) :=
  if off < 424 then RISCV64.dataAccess off else
  if off ≥ 446 then RISCV64.dataAccess (off - 16) else
  match off with
  | 432 => some (true, .x2, 112)
  | 434 => some (true, .x2, 120)
  | 436 => some (true, .x2, 128)
  | _ => none

def observe (base : Word) (s : RAMMachine) : Option (List MachineEvent) := do
  let pc ← s.regs.get? .PC
  let offset := (pc - base).toNat
  if offset ∉ offsets then none else
  let instrFetch :=
    if pc.toNat % 4 = 0 then [MachineEvent.fetch pc 4]
    else .fetch pc 2 :: if width offset = 4 then [.fetch (pc + 2) 2] else []
  match dataAccess offset with
  | none => return instrFetch
  | some (write, reg, disp) =>
    let atAddress (address : Word) := instrFetch ++ [if write then .write (address + disp) 8 else .read (address + disp) 8]
    match reg with
    | .x2 => return atAddress (← s.regs.get? .x2)
    | .x5 => return atAddress (← s.regs.get? .x5)
    | .x10 => return atAddress (← s.regs.get? .x10)
    | .x11 => return atAddress (← s.regs.get? .x11)
    | .x19 => return atAddress (← s.regs.get? .x19)
    | .x25 => return atAddress (← s.regs.get? .x25)
    | .x31 => return atAddress (← s.regs.get? .x31)
    | _ => none

inductive Fetched (base : Word) : RAMMachine → List MachineEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head tail : List MachineEvent}
      (observation : observe base s = some head)
      (step : (retireFetched RISCV64.execute).run s = .ok true t)
      (rest : Fetched base t tail u) :
      Fetched base s (head ++ tail) u

end Quic.DetectLoss.RISCV64.Linked
