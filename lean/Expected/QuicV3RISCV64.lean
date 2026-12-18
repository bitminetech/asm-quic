import Expected.QuicLookupRISCV64
import Models.RISCV64Resident
import Expected.QuicV3Baseline
import Models.QuicV3RISCV64

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.StreamLoss.RVBody (executeBody)
open Quic.Lookup (atByte)
def scratch (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x31]

structure Guest where
  d : Data .linuxRV
  s : RAMMachine
  physical : Address → Address
  footprint : Nat → Prop

def mapping (g : Guest) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead g.physical s,g.d.loan.executable,g.d.loan.readable⟩

def stable (g : Guest) (s : RAMMachine) :=
  (∀ r, ¬ scratch r → g.s.regs.get? r = s.regs.get? r) ∧
  ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?

def canRead (g : Guest) := CanRead .linuxRV g.d.a
def canWrite (g : Guest) (v : Address) := CanWrite g.d.a v 8

structure Platform (g : Guest) : Prop where
  pc : g.s.regs.get? .PC = some g.d.a.entry
  link : g.s.regs.get? .x1 = some g.d.a.ret
  sp : g.s.regs.get? .x2 = some g.d.a.sp
  packet : g.s.regs.get? .x10 = some g.d.a.packet
  bounds : g.s.regs.get? .x11 = some g.d.a.bounds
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
  code : ∀ r ∈ [g.d.a.bytes,g.d.a.header,g.d.a.code .linuxRV,g.d.a.source .linuxRV g.d.e], ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Linked.offsets .linuxRV,
    InitialFetchGranules (mapping g s) s (atByte g.d.a.entry off) (halfword off) (halfword (off+2))
  writeInjective : ∀ v, canWrite g v → ∀ q i, i < 8 →
    g.physical (atByte v i) = g.physical q → atByte v i = q
  writeLinear : ∀ v, canWrite g v → ∀ i, i < 8 →
    g.physical (atByte v i) = atByte (g.physical v) i
  writesApart : ∀ v, canWrite g v → ∀ i, i < 8 →
    ¬ g.footprint (g.physical (atByte v i)).toNat
  loads : ∀ s, stable g s → ∀ v n, canRead g v n →
    OrdinaryRead (mapping g s) s v n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, stable g s → ∀ v, canWrite g v → OrdinaryWordWrite s v (g.physical v)

structure Call where
  g : Guest
  grants : Platform g

def advance (s : RAMMachine) : Option RAMMachine :=
  match (retireFetched executeBody).run s with
  | .ok true t => some t
  | _ => none

def observe (pc : Address) (i : Nat) (s : RAMMachine) : Obs :=
  match i with
  | 0 => (pc,some (reg s .x11,8),none)
  | 4 => (pc,some (reg s .x11+8,8),none)
  | 16 | 54 => (pc,some (reg s .x17,1),none)
  | 68 | 78 => (pc,none,some (reg s .x12,8))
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
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call) (t : RAMMachine) :=
  t.regs.get? .PC = some c.g.d.a.ret ∧ RetainsRAM c.g.s t ∧
  ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, c.g.d.a.result.Contains v → i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def model : Model .linuxRV where
  State := RAMMachine
  Call := Call
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun _ => advance
  stop := fun c t => t.regs.get? .PC = some c.g.d.a.ret
  status := fun t => t.regs.get? .x10
  read := fun c t => (mapping c.g t).byteAt
  word := fun c t v => mappedBytes (mapping c.g t) v 8
  abi := ABI
  frame := Frame
  route := Route

end Quic.V3.RVBody
