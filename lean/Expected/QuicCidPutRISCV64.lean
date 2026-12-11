import Models.QuicCidPutRISCV64
import Expected.QuicCopyContract
import Expected.QuicCopyRISCV64RAM

noncomputable section
set_option maxHeartbeats 1400000
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Contract
open Quic.Baseline (Equal)
open Quic.Copy (address Inside ByteMemory)
open Quic.Copy.RISCV64 (ReadGrant)
open Quic.Put24.Contract (Load)

def observe (p : Public) (pc : Address) (inst : instruction) (s : RAMMachine) : Option Access :=
  let width := fetchWidth (pc - p.entry).toNat
  match inst with
  | .LOAD (imm, .Regidx r, _, _, bytes) =>
    let pointer := if r = 11 then s.regs.get? .x11 else if r = 10 then s.regs.get? .x10 else none
    pointer.map fun a => ⟨pc, width, some (a + sign_extend (m := 64) imm, bytes), none⟩
  | .STORE (imm, _, .Regidx r, bytes) =>
    if r = 12 then (s.regs.get? .x12).map fun a =>
      ⟨pc, width, none, some (a + sign_extend (m := 64) imm, bytes)⟩
    else none
  | _ => some ⟨pc, width, none, none⟩

inductive Executes (p : Public) : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes p [] s s
  | step {s t u : RAMMachine} {tail : List Access} {event : Access}
      {pc : Address} {width : Nat} {inst : instruction} :
      s.regs.get? .PC = some pc →
      Quic.Copy.RISCV64.fetchDecode.run s = .ok (some (width, inst)) s →
      observe p pc inst s = some event →
      Quic.Copy.RISCV64.fetchedStep.run s = .ok true t →
      Executes p tail t u → Executes p (event :: tail) s u

structure Input where
  state : RAMMachine
  map : LinuxMapping
  physicalAt : Address → Address
  dst : Address
  src : Address
  countPointer : Address
  stack : Address

structure Output where
  state : RAMMachine
  physicalAt : Address → Address

def view (s : RAMMachine) (physicalAt : Address → Address) : ByteMemory :=
  fun a => (s.mem[(physicalAt a).toNat]?).getD 0

def countWord (s : Input) : Address := mappedBytes s.map s.countPointer 8

def key (load : Load .linuxRV) (s : Input) : Public :=
  ⟨load.actualEntry, s.dst, s.src, s.countPointer, s.stack, continuation load, (countWord s).toNat⟩

def RegistersPreserved (s t : RAMMachine) : Prop :=
  ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x12 → r ≠ .x13 → r ≠ .x15 →
    s.regs.get? r = t.regs.get? r

def OutsidePreserved (s : Input) (now : RAMMachine) : Prop :=
  ∀ index, (∀ i, i < 32 → index ≠ (s.physicalAt (address s.dst i)).toNat) →
    s.state.mem[index]? = now.mem[index]?

def Stable (s : Input) (now : RAMMachine) : Prop :=
  RegistersPreserved s.state now ∧ OutsidePreserved s now

structure Entry (load : Load .linuxRV) (s : Input) : Prop where
  geometry : EntryGeometry .linuxRV (key load s)
  entryAlign : load.actualEntry.toNat % 4 = 0
  atPC : s.state.regs.get? .PC = some load.actualEntry
  atDst : s.state.regs.get? .x12 = some s.dst
  atSrc : s.state.regs.get? .x10 = some s.src
  atCount : s.state.regs.get? .x11 = some s.countPointer
  atStack : s.state.regs.get? .x2 = some s.stack
  stackAlign : s.stack.toNat % 16 = 0
  link : s.state.regs.get? .x1 = some (continuation load)
  linkEven : Sail.BitVec.access (continuation load) 0 = 0#1
  placement : ∀ i, i < 32 → s.physicalAt (address s.dst i) = address (s.physicalAt s.dst) i
  placementValid : (s.physicalAt s.dst).toNat + 32 ≤ 2^64
  sourceView : ∀ i, i < (key load s).count →
    view s.state s.physicalAt (address s.src i) = s.map.byteAt (address s.src i)
  noAlias : ∀ a, ¬ Inside s.dst 32 a →
    ∀ i, i < 32 → (s.physicalAt a).toNat ≠ (s.physicalAt (address s.dst i)).toNat
  /-- The ordinary Linux RAM and mapping boundary is stable under changes to
      scratch registers and the exclusive CID output span. -/
  fetch : ∀ now offset, Stable s now → offset ∈ sites →
    InitialFetchGranules s.map now (address load.actualEntry offset)
      (halfword offset) (halfword (offset + 2))
  compressed : ∀ now, Stable s now → (currentlyEnabled .Ext_Zca).run now = .ok true now
  landingPadsDisabled : ∀ now, Stable s now → (currentlyEnabled .Ext_Zicfilp).run now = .ok false now
  countRead : ∀ now, Stable s now → ReadGrant s.map now s.countPointer 8
  sourceRead : ∀ now i, Stable s now → i < (key load s).count →
    ReadGrant s.map now (address s.src i) 1
  wordWrite : ∀ now i, Stable s now → i < 4 →
    OrdinaryWordWrite now (address s.dst (8 * i)) (s.physicalAt (address s.dst (8 * i)))
  byteWrite : ∀ now i, Stable s now → i < (key load s).count →
    OrdinaryByteWrite now (address s.dst (8 + i)) (s.physicalAt (address s.dst (8 + i)))

def event (p : Public) (offset : Nat)
    (read : Option (Address × Nat) := none) (write : Option (Address × Nat) := none) : Access :=
  ⟨address p.entry offset, fetchWidth offset, read, write⟩

def setupTrace (p : Public) : List Access :=
  [event p 0 (some (p.countPointer,8)) none, event p 2 none (some (p.dst,8)),
   event p 4 none (some (address p.dst 8,8)), event p 8 none (some (address p.dst 16,8)),
   event p 12 none (some (address p.dst 24,8)), event p 16]

def transfer (p : Public) (i : Nat) : List Access :=
  [event p 18, event p 20 (some (address p.src i,1)) none,
   event p 24 none (some (address p.dst (8 + i),1)),
   event p 28, event p 30, event p 32, event p 34]

def transfers (p : Public) (first count : Nat) : List Access :=
  (List.range count).flatMap fun i => transfer p (first + i)

def suffix (p : Public) : List Access := [event p 18, event p 36, event p 38]

def trace (p : Public) : List Access := setupTrace p ++ transfers p 0 p.count ++ suffix p

def model : Model .linuxRV where
  Initial := Input
  Final := Output
  image := (imageBytes.take bodyLength).map UInt8.ofBitVec
  entry := Entry
  key := key
  run := fun load s es t => t.physicalAt = s.physicalAt ∧ Executes (key load s) es s.state t.state
  trace := trace
  before := fun s => view s.state s.physicalAt
  after := fun s => view s.state s.physicalAt
  status := fun s => (s.state.regs.get? .x10).getD 1
  abi := fun load _ s => s.state.regs.get? .PC = some (continuation load) ∧
    s.state.regs.get? .nextPC = some (continuation load)
  frame := fun _ s t => RegistersPreserved s.state t.state
  bound := fun n => 9 + 7 * n
  ordinary := fun pc => sites.map (address pc)

def LinuxExpected : Prop := Equal (requirements model)

end Quic.CidPut.RISCV64
