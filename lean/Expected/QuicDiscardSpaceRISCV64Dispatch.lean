import Expected.QuicDiscardSpaceRISCV64Checked

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

variable {l : Load .linuxRV}

open Quic.RISCV64.WordRAM
open Quic.DropSpaceRecords.RISCV64 (executePrologue executeBody executeRestore)

/-- The retirement loop selects its decoder using only the linked base.
    No ring or allocator invariant is needed to define a raw step. -/
private def handlerAt (base : Address) (pc : Address) :=
  let i := (pc-base).toNat
  let j := (pc-(base-48)).toNat
  if i < 28 then executePrologue else if i < 216 then executeBody else if i < 246 then executeRestore
  else if (pc-(base-672)).toNat < 42 then Quic.RecordAt.RISCV64.executeSite
  else if (pc-(base-2544)).toNat < 20 then Quic.Space.RISCV64.executeSite
  else if j < 6 then Quic.RingTidy.RISCV64.executePrefix
  else if j < 34 then Quic.RingTidy.RISCV64.executeScan else Quic.RingTidy.RISCV64.executeSuffix

private def advanceAt (base : Address) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  match (retireFetched (handlerAt base pc)).run s with
  | .ok true t => some t
  | _ => none

private def retirementAt (d : Children l) (s t : RAMMachine) : Prop :=
  SetLossTimer.RFC9002.First (advanceAt (d.load .records).actualEntry)
    (fun u => u.regs.get? .PC = some (continuation (d.load .records))) s t

private def rawAt (b : Buffers) (d : Children l) (k : Option Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, Steps b.entry [ev] s t
  | some .space => spaceRaw s t
  | some .records => retirementAt d s t
  | some .tx => freeRaw d .send s t
  | some .rx => freeRaw d .receive s t
  | some .timer => timerRaw d s t

def rawStep (b : Buffers) (d : Children l) (s t : RAMMachine) :=
  ∃ k, Location b d (pcOf s) (linkOf s) k ∧ rawAt b d k s t

/-- First return to the caller. Only the instruction semantics, dispatch
    addresses and return link enter this relation. -/
def nestedRaw (b : Buffers) (d : Children l) (s t : RAMMachine) :=
  StreamAcked.Registered.Path (rawStep b d) s t ∧ pcOf t = some b.ret

end Quic.DiscardSpace.Machine.RISCV64
