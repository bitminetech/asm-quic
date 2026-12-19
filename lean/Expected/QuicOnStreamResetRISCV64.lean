import Models.RISCV64Resident
import Expected.QuicOnStreamResetRISCV64Services
import Expected.QuicLookupRISCV64
import Expected.QuicOnStreamResetBaseline
import Models.QuicOnStreamResetRISCV64

noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.StreamLoss.RVBody (executeBody)
open Quic.Lookup (atByte)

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
  regs : ∀ r, ¬ StreamResetLocal.RISCV64.LocalScratch r → r ≠ .x1 → r ≠ .x2 → g.s.regs.get? r = s.regs.get? r
  ram : ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?
  retains : RetainsRAM g.s s

def canRead (g : Guest) (v : Address) (n : Nat) :=
  Lookup.RVBody.canRead g.d.d.b v n ∨
  (n = 8 ∧ v.toNat % 8 = 0 ∧ inside g.d.stack v 8)
def canWrite (g : Guest) (v : Address) :=
  v.toNat % 8 = 0 ∧ (inside g.d.frame v 8 ∨ inside g.d.d.b.result v 8)

def resetSeal (g : Guest) (i : Nat) :=
  g.footprint i ∨ ∀ v, ¬ Reset.untouched .linuxRV g.d.buffers v → i ≠ (g.physical v).toNat

structure Platform (g : Guest) : Prop where
  loans : Loans g.d
  pc : g.s.regs.get? .PC = some g.d.entry
  link : g.s.regs.get? .x1 = some g.d.ret
  sp : g.s.regs.get? .x2 = some (g.d.base+32)
  event : g.s.regs.get? .x10 = some g.d.event
  state : g.s.regs.get? .x11 = some g.d.d.b.state
  image : Loaded g.d (mapping g g.s).byteAt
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
  resetCode : ∀ r ∈ g.d.resetTexts, ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  services : ∀ t, stable g t →
    (∀ i, frozen g i → g.s.mem[i]? = t.mem[i]?) →
    ∃ links, StreamResetLocal.RISCV64.Services g.d t g.physical (resetSeal g) links
  protectedWrite : ∀ s, stable g s → StableWordRAM s (Lookup.RVBody.childFootprint (resident g))


structure Call where
  g : Guest
  grants : Platform g
  resources : Resources g.d (HeapFree.RISCV64.mappedBytesView g.physical g.s)

def advance (d : Data .linuxRV) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  if d.entry.toNat ≤ pc.toNat ∧ pc.toNat < d.entry.toNat+44 then
    match (retireFetched executeBody).run s with
    | .ok true t => some t
    | _ => none
  else Lookup.RVBody.advance .stream d.d.b s

def event (pc : Address) (i : Nat) (sp _a : Address) : Obs :=
  match i with
  | 2 => (pc,none,some (sp+24,8))
  | 4 => (pc,none,some (sp+16,8))
  | 10 => (pc,none,some (sp+8,8))
  | 22 => (pc,some (sp,8),none)
  | 26 => (pc,some (sp+8,8),none)
  | 30 => (pc,some (sp+16,8),none)
  | 38 => (pc,some (sp+24,8),none)
  | _ => (pc,none,none)

def observe (pc : Address) (i : Nat) (s : RAMMachine) := event pc i (reg s .x2) (reg s .x12)
def access (d : Data .linuxRV) (a : Address) (w : Nat) :=
  inside d.frame a w ∨ inside d.d.b.result a w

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
  t.regs.get? .PC = some c.g.d.ret ∧ ∀ r, ¬ StreamResetLocal.RISCV64.LocalScratch r → t.regs.get? r = c.g.s.regs.get? r

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, c.g.d.writable v → i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

open Quic.HeapFree.Registered (Event)

def cleanup (c : Call) (s : RAMMachine) (es : List Event) (t : RAMMachine) :=
  let p := c.g.d.buffers
  StreamResetLocal.RISCV64.FullSteps p.entry p.dropEntry (p.receiver .linuxRV).entry p.heapEntry es s t ∧
    t.regs.get? .PC = some p.ret

def Checked (c : Call) (t : RAMMachine) (es : Trace) :=
  (Route c c.g.s es.pre t ∧ es.cleanup = [] ∧ es.post = []) ∨
  ∃ a : StreamResetLocal.RISCV64.Invocation, ∃ u,
    Route c c.g.s es.pre a.initial ∧ a.args = c.g.d.buffers ∧
    a.physical = c.g.physical ∧ a.footprint = resetSeal c.g ∧
    StreamResetLocal.RISCV64.Ready a.caller a ∧ StreamResetLocal.RISCV64.run a.caller a es.cleanup (a,u) ∧
    StreamResetLocal.RISCV64.allCalls a.caller a es.cleanup u ∧ Route c u es.post t

def trace (entry base off : Address) (xs : List Obs) (ys : List Event) : Trace :=
  let tick := fun i => event (atByte entry i) i base 0
  let head := [0,2,4,6,8,10,12,16,18].map tick ++ xs ++ [22,24].map tick
  let finish := [38,40,42].map tick
  if off = 0 then ⟨head ++ finish,ys,[]⟩
  else ⟨head ++ [26,28,30,32,34].map tick,ys,finish⟩

noncomputable def model : Model .linuxRV where
  State := RAMMachine
  Call := Call
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun c => advance c.g.d
  stop := fun c t => t.regs.get? .PC = some c.g.d.ret
  enter := fun c t => t.regs.get? .PC = some c.g.d.reset.actualEntry
  cleanup := cleanup
  status := fun t => t.regs.get? .x10
  memory := fun c t => HeapFree.RISCV64.mappedBytesView c.g.physical t
  resources := Call.resources
  resetProfile := .linuxRV
  reset := StreamResetLocal.RISCV64.registered
  abi := ABI
  frame := Frame
  child := lookup
  trace := trace
  checked := Checked

end Quic.OnStreamReset.RVBody
