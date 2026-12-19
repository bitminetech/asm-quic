import Models.RISCV64Resident
import Expected.QuicLookupRISCV64
import Requirements.QuicCheckAddrRISCV64Equal
import Expected.QuicCheckEventBaseline
import Models.QuicCheckEventRISCV64

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.StreamLoss.RVBody (executeBody)
open Quic.Lookup (atByte)
def scratch (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x1,.x2,.x28,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x31]

structure Guest where
  d : Data .linuxRV
  s : RAMMachine
  physical : Address → Address
  footprint : Nat → Prop

def mapping (g : Guest) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead g.physical s,g.d.loan.executable,g.d.loan.readable⟩

structure stable (g : Guest) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ scratch r → g.s.regs.get? r = s.regs.get? r
  ram : ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?
  retains : RetainsRAM g.s s

def canRead (g : Guest) := CanRead .linuxRV g.d.a
def canWrite (g : Guest) (v : Address) := CanWrite g.d.a v 8

structure Platform (g : Guest) : Prop where
  pc : g.s.regs.get? .PC = some g.d.a.entry
  link : g.s.regs.get? .x1 = some g.d.a.ret
  sp : g.s.regs.get? .x2 = some g.d.a.sp
  event : g.s.regs.get? .x10 = some g.d.a.event
  room : g.s.regs.get? .x11 = some g.d.a.room
  output : g.s.regs.get? .x12 = some g.d.a.output
  image : Loaded g.d (mapping g g.s).byteAt (fun v => mappedBytes (mapping g g.s) v 8)
  controls : ∀ s, stable g s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, stable g s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  code : ∀ r ∈ [g.d.a.bytes,g.d.a.header,g.d.a.code .linuxRV,g.d.a.callee .linuxRV,g.d.a.source .linuxRV g.d.e], ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  scope : ∀ s, stable g s → ∀ (scope : Address → Nat → MemoryAccessType mem_payload → Prop),
    (∀ v n access, scope v n access →
      (∃ i ∈ CheckAddr.RISCV64.offsets,
        let pc := atByte (g.d.a.entry-48) i
        access = .InstructionFetch () ∧ ((v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc+2 ∧ n = 2))) ∨
      (n = 8 ∧ (∃ i, i % 8 = 0 ∧ i + 8 ≤ g.d.a.count ∧ v = atByte g.d.a.event i) ∧
        access = .Load .Data)) →
    StableOrdinaryRAM s (mapping g g.s) g.footprint scope
  wordPlatform : ∀ s, stable g s → StableWordRAM s g.footprint
  nestedAligned : (g.d.a.entry-48).toNat % 4 = 0
  nestedFetch : ∀ s, stable g s → ∀ off ∈ CheckAddr.RISCV64.offsets,
    InitialFetchGranules (mapping g g.s) s (atByte (g.d.a.entry-48) off)
      (CheckAddr.RISCV64.imageHalf off) (CheckAddr.RISCV64.highHalf off)
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Linked.offsets .linuxRV,
    InitialFetchGranules (mapping g s) s (atByte g.d.a.entry off) (halfword off) (halfword (off+2))
  writeInjective : ∀ v, canWrite g v → ∀ q i, i < 8 →
    g.physical (atByte v i) = g.physical q → atByte v i = q
  writeLinear : ∀ v, canWrite g v → ∀ i, i < 8 →
    g.physical (atByte v i) = atByte (g.physical v) i
  writesApart : ∀ v, canWrite g v → ∀ i, i < 8 →
    ¬ g.footprint (g.physical (atByte v i)).toNat
  loads : ∀ s, stable g s → ∀ v, canRead g v 8 →
    OrdinaryRead (mapping g s) s v 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v 8).run s = .ok (8, 0) s
  stores : ∀ s, stable g s → ∀ v, canWrite g v → OrdinaryWordWrite s v (g.physical v)

structure Call where
  g : Guest
  grants : Platform g

def advance (base : Address) (s : RAMMachine) : Option RAMMachine :=
  if s.regs.get? .PC = some (base - 48) then
    match (CheckAddr.RISCV64.retireSteps 10).run s with
    | .ok true t => some t
    | _ => none
  else match (retireFetched executeBody).run s with
  | .ok true t => some t
  | _ => none

def observe (pc : Address) (i : Nat) (s : RAMMachine) : Obs :=
  match i with
  | 2 => (pc,none,some (reg s .x2+8,8))
  | 4 => (pc,some (reg s .x11,8),none)
  | 14 => (pc,some (reg s .x10,8),none)
  | 34 => (pc,some (reg s .x10+8,8),none)
  | 90 => (pc,some (reg s .x10+56,8),none)
  | 126 => (pc,some (reg s .x10+64,8),none)
  | 168 | 198 => (pc,some (reg s .x10+24,8),none)
  | 216 => (pc,none,some (reg s .x12,8))
  | 222 => (pc,some (reg s .x2+8,8),none)
  | _ => (pc,none,none)

inductive Route (c : Call) : RAMMachine → List Obs → RAMMachine → Prop where
  | done (s) : Route c s [] s
  | one {s t : RAMMachine} {i : Nat}
      (off : i ∈ Linked.offsets .linuxRV)
      (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry i))
      (ran : (retireFetched executeBody).run s = .ok true t)
      (rd : ∀ a n, (observe (atByte c.g.d.a.entry i) i s).2.1 = some (a,n) → CanRead .linuxRV c.g.d.a a n)
      (wr : ∀ a n, (observe (atByte c.g.d.a.entry i) i s).2.2 = some (a,n) → CanWrite c.g.d.a a n) :
      Route c s [observe (atByte c.g.d.a.entry i) i s] t
  | nested {s t : CheckAddr.RISCV64.State} {l : Quic.Put24.Contract.Load .linuxRV} {es : List Obs}
      (site : l = c.g.d.datagram.nested ∨ l = c.g.d.dial.nested)
      (entry : CheckAddr.RISCV64.LoadedEntry l s)
      (map : s.context.mapping = mapping c.g c.g.s)
      (physical : s.context.p.physical = c.g.physical c.g.d.a.output)
      (steps : CheckAddr.RISCV64.registered.fetched l s es t)
      (inside : ∀ e ∈ es, (c.g.d.a.callee .linuxRV).Contains e.1) :
      Route c s.machine es t.machine
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call) (t : RAMMachine) :=
  t.regs.get? .PC = some c.g.d.a.ret ∧ t.regs.get? .x2 = some c.g.d.a.sp ∧
    ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, c.g.d.a.result.Contains v → i ≠ (c.g.physical v).toNat) →
    (∀ v, c.g.d.a.frame.Contains v → i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def model : Model .linuxRV where
  State := RAMMachine
  Call := Call
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun c => advance c.g.d.a.entry
  stop := fun c t => t.regs.get? .PC = some c.g.d.a.ret
  status := fun t => t.regs.get? .x10
  word := fun c t v => mappedBytes (mapping c.g t) v 8
  abi := ABI
  frame := Frame
  route := Route

end Quic.CheckEvent.RVBody
