import Models.RISCV64Resident
import Expected.QuicLookupRISCV64
import Expected.QuicStreamCloseBaseline
import Models.QuicStreamCloseRISCV64

noncomputable section
namespace Quic.StreamClose.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.StreamLoss.RVBody (executeBody)
open Quic.Lookup (atByte)
open Quic.Lookup.RVBody (scratch)

abbrev Child := Lookup.RVBody.Call .stream
abbrev lookup := Lookup.RVBody.model .stream

structure Guest where
  d : Data .linuxRV
  s : RAMMachine
  physical : Address → Address
  footprint : Nat → Prop

def frozen (g : Guest) (i : Nat) :=
  g.footprint i ∨ ∃ v, g.d.d.b.ram.Contains v ∧ i = (g.physical v).toNat

def resident (g : Guest) : Lookup.RVBody.Guest .stream :=
  ⟨g.d.d,g.s,g.physical,frozen g⟩

def mapping (g : Guest) (s : RAMMachine) := Lookup.RVBody.mapping (resident g) s
def slotArgs (g : Guest) := Lookup.RVBody.args (resident g)
def adjusted (g : Guest) (s : RAMMachine) : Lookup.RVBody.Guest .stream :=
  ⟨g.d.adjusted (Slot.RISCV64.project (mapping g s) (slotArgs g)),s,g.physical,frozen g⟩

structure stable (g : Guest) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ ScratchRegister r → r ≠ .x1 → r ≠ .x2 → g.s.regs.get? r = s.regs.get? r
  ram : ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?
  retains : RetainsRAM g.s s

def canRead (g : Guest) (v : Address) (n : Nat) :=
  Lookup.RVBody.canRead g.d.d.b v n ∨
  (n = 8 ∧ v.toNat % 8 = 0 ∧ inside g.d.stack v 8)
def canWrite (g : Guest) (v : Address) :=
  v.toNat % 8 = 0 ∧ (inside g.d.frame v 8 ∨ (g.d.d.v.answer ≠ 0 ∧ v = g.d.flagAddr))

structure Platform (g : Guest) : Prop where
  loans : Loans g.d
  pc : g.s.regs.get? .PC = some g.d.entry
  link : g.s.regs.get? .x1 = some g.d.ret
  sp : g.s.regs.get? .x2 = some (g.d.base+32)
  event : g.s.regs.get? .x10 = some g.d.event
  state : g.s.regs.get? .x11 = some g.d.d.b.state
  image : Loaded g.d (mapping g g.s).byteAt
  flags : g.d.flags = fun off => mappedBytes (mapping g g.s) (g.d.d.b.state + off + 48) 8
  table : mappedBytes (mapping g g.s) (g.d.d.b.table .stream) 8 = g.d.d.v.table
  count : mappedBytes (mapping g g.s) (g.d.d.b.count .stream) 8 = g.d.d.v.count
  handle : mappedBytes (mapping g g.s) g.d.d.b.handle 8 = g.d.d.v.handle
  headers : g.d.d.v.header = Slot.RISCV64.project (mapping g g.s) (slotArgs g)
  controls : ∀ s, stable g s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, stable g s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  code : ∀ r ∈ g.d.input :: g.d.texts, ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Linked.offsets .linuxRV,
    InitialFetchGranules (mapping g s) s (atByte g.d.entry off) (halfword off) (halfword (off+2))
  lookupFetch : ∀ s, stable g s → ∀ off ∈ Lookup.Linked.offsets .linuxRV .stream,
    InitialFetchGranules (mapping g s) s (atByte g.d.d.b.entry off)
      (Lookup.RVBody.halfword .stream off) (Lookup.RVBody.halfword .stream (off+2))
  childFetch : ∀ s, stable g s → ∀ off ∈ (Slot.Registered.retireSites .linuxRV).map Prod.fst,
    InitialFetchGranules (mapping g s) s (atByte g.d.d.b.target off)
      (Slot.RISCV64.imageHalf off) (Slot.RISCV64.imageHalf (off+2))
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
  ordinary : ∀ s, stable g s → StableOrdinaryRAM s (mapping g s) (Lookup.RVBody.childFootprint (resident g)) (Lookup.RVBody.scope g.d.d.b)
  protectedWrite : ∀ s, stable g s → StableWordRAM s (Lookup.RVBody.childFootprint (resident g))


structure Call where
  g : Guest
  grants : Platform g

def advance (d : Data .linuxRV) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  if d.entry.toNat ≤ pc.toNat ∧ pc.toNat < d.entry.toNat+42 then
    match (retireFetched executeBody).run s with
    | .ok true t => some t
    | _ => none
  else Lookup.RVBody.advance .stream d.d.b s

def event (pc : Address) (i : Nat) (sp a : Address) : Obs :=
  match i with
  | 2 => (pc,none,some (sp+24,8))
  | 8 => (pc,none,some (sp+8,8))
  | 20 => (pc,some (sp,8),none)
  | 24 => (pc,some (sp+8,8),none)
  | 28 => (pc,some (a+48,8),none)
  | 34 => (pc,none,some (a+48,8))
  | 36 => (pc,some (sp+24,8),none)
  | _ => (pc,none,none)

def observe (pc : Address) (i : Nat) (s : RAMMachine) := event pc i (reg s .x2) (reg s .x12)
def access (d : Data .linuxRV) (a : Address) (w : Nat) :=
  inside d.frame a w ∨ (d.d.v.answer ≠ 0 ∧ a = d.flagAddr ∧ w = 8)

inductive Route (c : Call) : RAMMachine → List Obs → RAMMachine → Prop where
  | done (s) : Route c s [] s
  | one {s t : RAMMachine} {i : Nat}
      (off : i ∈ Linked.offsets .linuxRV)
      (pc : s.regs.get? .PC = some (atByte c.g.d.entry i))
      (ran : (retireFetched executeBody).run s = .ok true t)
      (rd : ∀ a n, (observe (atByte c.g.d.entry i) i s).2.1 = some (a,n) → access c.g.d a n)
      (wr : ∀ a n, (observe (atByte c.g.d.entry i) i s).2.2 = some (a,n) → access c.g.d a n) :
      Route c s [observe (atByte c.g.d.entry i) i s] t
  | stream {child : Child} {es t}
      (same : Lookup.Public c.g.d.d child.g.d)
      (linked : c.g.d.d.l = child.g.d.l)
      (run : Lookup.Witness lookup child t es) : Route c child.g.s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call) (t : RAMMachine) :=
  t.regs.get? .PC = some c.g.d.ret ∧ ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, c.g.d.writable v → i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def trace (entry base state off : Address) (xs : List Obs) :=
  let tick := fun i => event (atByte entry i) i base (state + off)
  [0,2,4,6,8,10,14,16].map tick ++ xs ++ [20,22].map tick ++
    (if off = 0 then [] else [24,26,28,30,34].map tick) ++ [36,38,40].map tick

def model : Model .linuxRV where
  State := RAMMachine
  Call := Call
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun c => advance c.g.d
  stop := fun c t => t.regs.get? .PC = some c.g.d.ret
  status := fun t => t.regs.get? .x10
  read := fun c t a => t.mem[(c.g.physical a).toNat]?
  abi := ABI
  frame := Frame
  child := lookup
  trace := trace
  checked := fun c t es => Route c c.g.s es t

end Quic.StreamClose.RVBody
