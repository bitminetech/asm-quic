import Expected.QuicBytesIsRISCV64Call
import Expected.QuicBytesIsBaseline
import Expected.QuicEqualRISCV64Baseline

noncomputable section
namespace Quic.BytesIs.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline hiding Address
open Quic.Put24.Contract (Load ExternalAction)
open Quic.Equal (address)
open Equal.RISCV64 (PlatformState view word samePlatform)

def nativeKey (load : Load .linuxRV) (s : PlatformState) : Public :=
  let regs := s.cpu.regs
  ⟨load.actualEntry, linkedEntries.2 + load.slide, (regs.get? .x10).getD 0, (regs.get? .x11).getD 0,
    (regs.get? .x12).getD 0, (regs.get? .x13).getD 0, (regs.get? .x14).getD 0,
    (regs.get? .x2).getD 0, load.actualCall + 4⟩

def key (load : Load .linuxRV) (s : PlatformState) : Registered.Public :=
  let k := nativeKey load s
  ⟨k.entry, k.tailEntry, k.p, k.n, k.q, k.m, k.output, k.stack, k.resume,
    (mappedBytes s.mapping k.n 8).toNat, (mappedBytes s.mapping k.m 8).toNat⟩

structure BaselineEntry (load : Load .linuxRV) (s : PlatformState) : Prop where
  admitted : Entry load (nativeKey load s) s.mapping s.physical s.footprint s.cpu
  stackAlignment : (key load s).stack.toNat % 16 = 0
  loans : ∃ external, Registered.Leases .linuxRV (key load s) external
  inputs : ∀ r ∈ Registered.inputs .linuxRV (key load s), ∀ i, i < r.size →
    view s (address r.base i) = s.mapping.byteAt (address r.base i)
  placement : ∀ i, i < 8 → s.physical (address (key load s).output i) = address (s.physical (key load s).output) i
  outside : ∀ a, (∀ i, i < 8 → a ≠ address (key load s).output i) →
    ∀ i, i < 8 → (s.physical a).toNat ≠ (address (s.physical (key load s).output) i).toNat

def observes (load : Load .linuxRV) (s : PlatformState) (trace : List Event) (t : PlatformState) : Prop :=
  Invocation (nativeKey load s).tailEntry s.cpu trace t.cpu ∧
    t.cpu.regs.get? .PC = some (key load s).resume ∧ samePlatform s t ∧
    ∀ e ∈ trace, e.pc ≠ (key load s).resume

def memoryFrame (load : Load .linuxRV) (s t : PlatformState) : Prop :=
  ∀ a, (∀ i, i < 8 → a ≠ address (key load s).output i) → view t a = view s a

def resultValue (load : Load .linuxRV) (s : PlatformState) : Address :=
  let k := key load s
  (reference (view s) k.p k.q k.count k.extent).2

def visibleMemory (load : Load .linuxRV) (s t : PlatformState) : Prop :=
  t.cpu.mem = (patchWord s.cpu (s.physical (key load s).output) (resultValue load s)).mem

def transfer (k : Public) (mapping : LinuxMapping)
    (physical : Address → Address) (footprint : Nat → Prop)
    (s : RAMMachine) (events : List Event) (t : RAMMachine) : Prop :=
  (mappedBytes mapping k.n 8 ≠ mappedBytes mapping k.m 8 → OwnExecutes s events t) ∧
  (mappedBytes mapping k.n 8 = mappedBytes mapping k.m 8 →
    ∃ headTrace suffix mid, OwnExecutes s headTrace mid ∧
      Equal.RISCV64.Entry (k.equalKey mapping) mapping physical footprint mid ∧
      Equal.RISCV64.Executes mid suffix t ∧ events = headTrace ++ suffix)

def registered : Registered.Machine .linuxRV where
  State := PlatformState
  image := [Site.readN, .readM, .compare, .saveN, .moveQ, .moveN, .moveOut, .tail, .store, .status, .finish].flatMap
    fun item => (List.range 4).map fun i => UInt8.ofNat (item.word.toNat / 2 ^ (8 * i))
  admitted := BaselineEntry
  publicKey := key
  bytes := view
  word := word
  status := fun t => (t.cpu.regs.get? .x10).getD 1
  frame := memoryFrame
  abi := fun l s t => t.cpu.regs.get? .PC = some (key l s).resume ∧ ControlsAgree s.cpu t.cpu ∧
    Equal.RISCV64.sameAux s.cpu t.cpu ∧ samePlatform s t
  disclosure := visibleMemory
  transferred := fun l s trace t => transfer (nativeKey l s) s.mapping s.physical s.footprint s.cpu trace t.cpu
  observed := observes
  interactions := fun trace => trace.filterMap fun e => if 0 < e.fetch then none else some .os
  bound := fun n => 9*n + 18

def LinuxEqual : Prop := Equal (Registered.requirements registered)

end Quic.BytesIs.RISCV64
