import Models.RISCV64Resident
import Expected.QuicHeapAllocContract
import Expected.QuicLookupBaseline
import Expected.QuicSlotRVBaseline
import Models.QuicLookupRISCV64
import Expected.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.StreamLoss.RVBody (executeBody)
variable {k : TableKind}

def scratch (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x5,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

structure Guest (k : TableKind) where
  d : Data .linuxRV k
  s : RAMMachine
  physical : Address → Address
  footprint : Nat → Prop

def mapping (g : Guest k) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead g.physical s,fun v => g.d.w.executable v,fun v => g.d.w.readable v⟩

structure stable (g : Guest k) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ ScratchRegister r → r ≠ .x1 → r ≠ .x2 → g.s.regs.get? r = s.regs.get? r
  ram : ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?
  retains : RetainsRAM g.s s

def frame (b : Buffers) := b.frame .linuxRV
def canRead (b : Buffers) (v : Address) (n : Nat) :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.ram v n ∨ inside b.input v n ∨ inside (frame b) v n)
def canWrite (b : Buffers) (v : Address) :=
  v.toNat % 8 = 0 ∧ (inside b.result v 8 ∨ inside (frame b) v 8)
def childFootprint (g : Guest k) (i : Nat) :=
  g.footprint i ∨ ∃ a, (frame g.d.b).Contains a ∧ i = (g.physical a).toNat
def scope (b : Buffers) : Slot.RISCV64.Scope :=
  fun v n acc => match acc with
  | .Load .Data => canRead b v n
  | .InstructionFetch () => ∃ i, i < 64 ∧
      (v = atByte b.target i ∨ v = atByte b.target i + 2) ∧ (n = 2 ∨ n = 4)
  | _ => False

def args (g : Guest k) : Slot.RISCV64.Arguments :=
  let b := g.d.b
  ⟨b.target,b.table k,b.count k,b.stride .linuxRV,b.handle,b.state,b.output,
    g.physical b.output,b.resume .linuxRV k⟩

def invocation (g : Guest k) (s : RAMMachine) : Slot.RISCV64.Call :=
  ⟨mapping g s,s,args g,g.d.b.low,childFootprint g,scope g.d.b⟩

structure Platform (g : Guest k) : Prop where
  pc : g.s.regs.get? .PC = some g.d.b.entry
  link : g.s.regs.get? .x1 = some g.d.b.ret
  sp : g.s.regs.get? .x2 = some (g.d.b.low+16)
  state : g.s.regs.get? .x10 = some g.d.b.state
  input : g.s.regs.get? .x11 = some g.d.b.handle
  output : g.s.regs.get? .x12 = some g.d.b.output
  image : Loaded g.d (mapping g g.s).byteAt
  table : mappedBytes (mapping g g.s) (g.d.b.table k) 8 = g.d.v.table
  count : mappedBytes (mapping g g.s) (g.d.b.count k) 8 = g.d.v.count
  handle : mappedBytes (mapping g g.s) g.d.b.handle 8 = g.d.v.handle
  headers : g.d.v.header = Slot.RISCV64.project (mapping g g.s) (args g)
  controls : ∀ s, stable g s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, stable g s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  code : ∀ r ∈ [g.d.b.code .linuxRV k,g.d.b.callee .linuxRV,g.d.b.ram,g.d.b.input],
    ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Linked.offsets .linuxRV k,
    InitialFetchGranules (mapping g s) s (atByte g.d.b.entry off) (halfword k off) (halfword k (off+2))
  childFetch : ∀ s, stable g s → ∀ off ∈ (Slot.Registered.retireSites .linuxRV).map Prod.fst,
    InitialFetchGranules (mapping g s) s (atByte g.d.b.target off)
      (Slot.RISCV64.imageHalf off) (Slot.RISCV64.imageHalf (off+2))
  writeInjective : ∀ v, canWrite g.d.b v → ∀ q i, i < 8 →
    g.physical (atByte v i) = g.physical q → atByte v i = q
  writeLinear : ∀ v, canWrite g.d.b v → ∀ i, i < 8 →
    g.physical (atByte v i) = atByte (g.physical v) i
  writesApart : ∀ v, canWrite g.d.b v → ∀ i, i < 8 →
    ¬ g.footprint (g.physical (atByte v i)).toNat
  loads : ∀ s, stable g s → ∀ v n, canRead g.d.b v n →
    OrdinaryRead (mapping g s) s v n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, stable g s → ∀ v, canWrite g.d.b v → OrdinaryWordWrite s v (g.physical v)
  ordinary : ∀ s, stable g s → StableOrdinaryRAM s (mapping g s) (childFootprint g) (scope g.d.b)
  protectedWrite : ∀ s, stable g s → StableWordRAM s (childFootprint g)

structure Call (k : TableKind) where
  g : Guest k
  grants : Platform g

def advance (k : TableKind) (b : Buffers) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  let step := if b.entry.toNat ≤ pc.toNat ∧ pc.toNat < b.entry.toNat+(Linked.image .linuxRV k).length
    then retireFetched executeBody else
    if b.target.toNat ≤ pc.toNat ∧ pc.toNat < b.target.toNat+64
    then retireFetched Slot.RISCV64.executeSite else pure false
  match step.run s with
  | .ok true t => some t
  | _ => none

def event (k : TableKind) (pc : Address) (off : Nat) (sp : Address) : Obs :=
  if off = 2 then (pc,none,some (sp + 8,8))
  else if off = (if k = .connection then 16 else 14) then (pc,none,some (sp,8))
  else if off = (if k = .connection then 32 else 30) then (pc,some (sp + 8,8),none)
  else (pc,none,none)

def observe (k : TableKind) (pc : Address) (off : Nat) (s : RAMMachine) := event k pc off (reg s .x2)

inductive Route (c : Call k) : RAMMachine → List Obs → RAMMachine → Prop where
  | done (s) : Route c s [] s
  | one {s t : RAMMachine} {i : Nat}
      (off : i ∈ Linked.offsets .linuxRV k)
      (pc : s.regs.get? .PC = some (atByte c.g.d.b.entry i))
      (ran : (retireFetched executeBody).run s = .ok true t)
      (rd : ∀ a n, (observe k (atByte c.g.d.b.entry i) i s).2.1 = some (a,n) →
        inside (frame c.g.d.b) a n)
      (wr : ∀ a n, (observe k (atByte c.g.d.b.entry i) i s).2.2 = some (a,n) →
        inside (frame c.g.d.b) a n) :
      Route c s [observe k (atByte c.g.d.b.entry i) i s] t
  | slot {a es t}
      (entry : Slot.Registered.Entered Slot.RISCV64.registered c.g.d.ch k c.g.d.b.size (invocation c.g a))
      (values : Slot.Registered.Agrees c.g.d.v (Slot.RISCV64.values (invocation c.g a)))
      (run : Slot.RISCV64.registered.runs c.g.d.ch (invocation c.g a) es t)
      (audit : Slot.RISCV64.ReturnEffects (invocation c.g a) t)
      (fetches : ∀ o ∈ es, (c.g.d.b.callee .linuxRV).Contains o.1) : Route c a es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call k) (t : RAMMachine) :=
  t.regs.get? .PC = some c.g.d.b.ret ∧ ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r
def Frame (c : Call k) (t : RAMMachine) :=
  ∀ i, (∀ v, c.g.d.b.result.Contains v ∨ (frame c.g.d.b).Contains v →
    i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def trace (k : TableKind) (b : Buffers) (xs : List Obs) : List Obs :=
  let off := (Linked.branch .linuxRV k).off
  let tick := fun i => event k (atByte b.entry i) i b.low
  ((Linked.offsets .linuxRV k).filter (· ≤ off)).map tick ++ xs ++
    ((Linked.offsets .linuxRV k).filter (off < ·)).map tick

def model (k : TableKind) : Model .linuxRV k where
  State := RAMMachine
  Call := Call k
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun c => advance k c.g.d.b
  stop := fun c t => t.regs.get? .PC = some c.g.d.b.ret
  status := fun t => t.regs.get? .x10
  output := fun c t i => t.mem[(c.g.physical (atByte c.g.d.b.output i)).toNat]?
  abi := ABI
  frame := Frame
  child := Slot.RISCV64.registered
  trace := trace k
  checked := fun c t es => Route c c.g.s es t

end Quic.Lookup.RVBody
