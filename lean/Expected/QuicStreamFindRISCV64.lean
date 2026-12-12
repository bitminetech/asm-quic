import Expected.QuicStreamFindContract
import Models.QuicStreamFindRISCV64RAM

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Equal)
open Quic.Put24.Contract Registered

structure Invocation where
  cpu : RAMMachine
  call : Call
  slots : List Slot
  count : Nat
  stateSize : Nat

def publicKey (load : Load .linuxRV) (s : Invocation) : Registered.Public :=
  ⟨load.actualEntry, load.actualCall + 4,
    ⟨s.call.state, s.call.headWord, s.call.queryWord, s.call.output,
      (s.cpu.regs.get? .x2).getD 0⟩,
    s.call.tableOffset, s.call.query, s.slots, s.stateSize⟩

def logicalTable (s : Invocation) : Table :=
  { id := fun i => mappedBytes s.call.env.mapping (s.call.slotAddress i + 32) 8
    next := fun i => mappedBytes s.call.env.mapping (s.call.slotAddress i + 24) 8 }

structure Entry (load : Load .linuxRV) (s : Invocation) : Prop where
  initial : s.cpu = s.call.env.entry
  pc : s.call.env.base = load.actualEntry
  resume : s.call.resume = load.actualCall + 4
  valid : Valid (logicalTable s) s.count s.slots
  listHead : WordGrant s.call.env s.call.headWord (head s.slots)
  layout : ∀ i : Address, i.toNat < s.count →
    ∃ l : StreamAt.Layout s.call.tableOffset i, l.stateBase = s.call.state ∧ l.stateSize = s.stateSize
  extents : Extents .linuxRV (publicKey load s)
  stackAligned : ∃ sp : Address, s.cpu.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  idGrant : ∀ i : Address, i.toNat < s.count →
    WordGrant s.call.env (s.call.slotAddress i + 32) ((logicalTable s).id i)
  nextGrant : ∀ i : Address, i.toNat < s.count →
    WordGrant s.call.env (s.call.slotAddress i + 24) ((logicalTable s).next i)
  linked : LoadedCall .linuxRV load (load.actualCall + 4)
    (fun a => mappedBytes s.call.env.mapping a 1)
    (fun a n => OrdinaryRead s.call.env.mapping s.cpu a n (.InstructionFetch ()))

def registered : Machine .linuxRV where
  State := Invocation
  Memory := Std.ExtHashMap Nat (BitVec 8)
  admitted := Entry
  key := publicKey
  completed := fun load s events t =>
    ∃ fetched, Complete load.actualEntry (publicKey load s).continuation s.cpu fetched t.cpu ∧
      t = {s with cpu := t.cpu} ∧
      events = ⟨fetched.map (fun event => load.actualEntry + BitVec.ofNat 64 event.1),
        reads fetched, writes fetched⟩
  memory := fun s => s.cpu.mem
  store := fun s word => (Quic.RISCV64.WordRAM.patchWord s.cpu s.call.physical word).mem
  outputBytes := fun s t i => t.cpu.mem[(s.call.physical + BitVec.ofNat 64 i).toNat]?
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (s.call.physical + BitVec.ofNat 64 i).toNat) →
    t.cpu.mem[a]? = s.cpu.mem[a]?
  status := fun s => s.cpu.regs.get? .x10
  returned := fun load s t =>
    t.cpu.regs.get? .PC = some (load.actualCall + 4) ∧
    ControlsAgree s.cpu t.cpu

def LinuxExpected : Prop := Equal registered.Requirements

end Quic.StreamFind.RISCV64
