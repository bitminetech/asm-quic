import Models.RISCV64Resident
import Expected.QuicHistoryReserveBaseline
import Models.QuicHistoryReserveRISCV64
import Expected.QuicHeapAllocRISCV64
import Expected.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg StoreGrant)

def scratch (r : Register) : Prop :=
  r ∈ [.PC,.nextPC,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31]

def saved : List Register :=
  [.x1,.x2,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Guest where
  d : Data .linuxRV
  s : RAMMachine
  physical : Address → Address
  footprint : Nat → Prop

def mapping (g : Guest) (s : RAMMachine) : LinuxMapping := ⟨mappedRead g.physical s,fun _ => True,fun _ => True⟩
def frame (b : Buffers) : Region := ⟨b.sp-144,144⟩
structure stable (g : Guest) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ scratch r → r ∉ saved → g.s.regs.get? r = s.regs.get? r
  ram : ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?
  retains : RetainsRAM g.s s

def canRead (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.ram v n ∨ inside b.input v n ∨ inside (frame b) v n)

def canWrite (b : Buffers) (v : Address) (n : Nat) : Prop :=
  (n = 4 ∨ n = 8) ∧ v.toNat % n = 0 ∧ (inside b.ram v n ∨ inside (frame b) v n)

structure Loaded (g : Guest) : Prop where
  pc : g.s.regs.get? .PC = some g.d.b.entry
  link : g.s.regs.get? .x1 = some g.d.b.ret
  sp : g.s.regs.get? .x2 = some g.d.b.sp
  state : g.s.regs.get? .x10 = some g.d.b.state
  input : g.s.regs.get? .x11 = some g.d.b.request
  registers : ∀ r ∈ saved, (g.s.regs.get? r).isSome
  entry : EntryBytes g.d (mappedRead g.physical g.s) (mappedBytesView g.physical g.s)
  allocator : ∀ i < HeapAlloc.RISCV64.imageBytes.length,
    mappedRead g.physical g.s (Offset g.d.b.allocator i) = HeapAlloc.RISCV64.imageBytes[i]!
  release : ∀ i < HeapFree.RISCV64.imageBytes.length,
    mappedRead g.physical g.s (Offset g.d.b.release i) = HeapFree.RISCV64.imageBytes[i]!
  code : ∀ r ∈ g.d.b.images .linuxRV, ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  live : ∀ s, stable g s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zmmul).run s = .ok true s
  translation : ∀ s, stable g s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Linked.rvOffsets,
    InitialFetchGranules (mapping g s) s (Offset g.d.b.entry off) (halfword off) (halfword (off+2))
  allocatorFetch : ∀ s, stable g s → ∀ off ∈ HeapAlloc.RISCV64.sites,
    InitialFetchGranules (mapping g s) s (Offset g.d.b.allocator off)
      (HeapAlloc.RISCV64.halfword off) (HeapAlloc.RISCV64.halfword (off+2))
  releaseFetch : ∀ s, stable g s → ∀ off ∈ HeapFree.RISCV64.sites,
    InitialFetchGranules (mapping g s) s (Offset g.d.b.release off)
      (HeapFree.RISCV64.halfword off) (HeapFree.RISCV64.halfword (off+2))
  writeInjective : ∀ v q n, canWrite g.d.b v n →
    ∀ i < n, g.physical (v + BitVec.ofNat 64 i) = g.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, canWrite g.d.b v n →
    ∀ i < n, g.physical (v + BitVec.ofNat 64 i) = g.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, canWrite g.d.b v n →
    ∀ i < n, ¬ g.footprint (g.physical (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, stable g s → ∀ v n, canRead g.d.b v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (g.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (g.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping g s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, stable g s → ∀ v n, canWrite g.d.b v n → StoreGrant s v (g.physical v) n

structure Call where
  g : Guest
  loaded : Loaded g

def retire : SailM Bool := retireFetched executeBody

def member (base : Address) (size : Nat) (x : Address) : Bool :=
  decide (base.toNat ≤ x.toNat ∧ x.toNat < base.toNat+size)

def selectRetire (b : Buffers) (pc : Address) : SailM Bool :=
  if member b.entry 348 pc then retire
  else if member b.allocator 232 pc then HeapAlloc.RISCV64.retire
  else if member b.release 196 pc then HeapFree.RISCV64.retire
  else pure false

def advance (b : Buffers) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  match (selectRetire b pc).run s with
  | .ok true t => some t
  | _ => none

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : HeapFree.Registered.Event :=
  ⟨pc,fetchWidth pc off,match off with
    | 2 => [(.write, reg s .x2, 8)]
    | 4 => [(.write, reg s .x2 + 8, 8)]
    | 6 => [(.write, reg s .x2 + 16, 8)]
    | 8 => [(.write, reg s .x2 + 24, 8)]
    | 10 => [(.write, reg s .x2 + 32, 8)]
    | 12 => [(.write, reg s .x2 + 40, 8)]
    | 14 => [(.write, reg s .x2 + 48, 8)]
    | 16 => [(.write, reg s .x2 + 56, 8)]
    | 18 => [(.write, reg s .x2 + 64, 8)]
    | 20 => [(.write, reg s .x2 + 72, 8)]
    | 22 => [(.write, reg s .x2 + 80, 8)]
    | 24 => [(.write, reg s .x2 + 88, 8)]
    | 26 => [(.write, reg s .x2 + 96, 8)]
    | 30 => [(.read, reg s .x11 + 8, 8)]
    | 36 => [(.read, reg s .x25 + 952, 8)]
    | 44 => [(.read, reg s .x11, 8)]
    | 54 => [(.read, reg s .x31 + 145, 8)]
    | 64 => [(.read, reg s .x31 + 153, 8)]
    | 74 => [(.read, reg s .x19, 8)]
    | 78 => [(.read, reg s .x19 + 8, 8)]
    | 82 => [(.read, reg s .x19 + 16, 8)]
    | 98 => [(.read, reg s .x31 + 161, 8)]
    | 106 => [(.read, reg s .x31 + 169, 8)]
    | 122 => [(.read, reg s .x28 + 16, 8)]
    | 140 => [(.read, reg s .x28 + 8, 8)]
    | 168 => [(.read, reg s .x23 + 8, 8)]
    | 198 => [(.write, reg s .x2 + 112, 8)]
    | 210 => [(.read, reg s .x2 + 120, 8)]
    | 220 => [(.read, reg s .x5 - 16, 4)]
    | 252 => [(.read, reg s .x23, 8)]
    | 256 => [(.read, reg s .x23 + 8, 8)]
    | 260 => [(.read, reg s .x23 + 16, 8)]
    | 264 => [(.write, reg s .x5, 8)]
    | 268 => [(.write, reg s .x5 + 8, 8)]
    | 272 => [(.write, reg s .x5 + 16, 8)]
    | 284 => [(.write, reg s .x19, 8)]
    | 288 => [(.write, reg s .x19 + 8, 8)]
    | 292 => [(.write, reg s .x19 + 16, 8)]
    | 302 => [(.write, reg s .x2 + 128, 8)]
    | 318 => [(.read, reg s .x2, 8)]
    | 320 => [(.read, reg s .x2 + 8, 8)]
    | 322 => [(.read, reg s .x2 + 16, 8)]
    | 324 => [(.read, reg s .x2 + 24, 8)]
    | 326 => [(.read, reg s .x2 + 32, 8)]
    | 328 => [(.read, reg s .x2 + 40, 8)]
    | 330 => [(.read, reg s .x2 + 48, 8)]
    | 332 => [(.read, reg s .x2 + 56, 8)]
    | 334 => [(.read, reg s .x2 + 64, 8)]
    | 336 => [(.read, reg s .x2 + 72, 8)]
    | 338 => [(.read, reg s .x2 + 80, 8)]
    | 340 => [(.read, reg s .x2 + 88, 8)]
    | 342 => [(.read, reg s .x2 + 96, 8)]
    | _ => []⟩

def Safe (b : Buffers) (e : HeapFree.Registered.Event) :=
  ∀ op ∈ e.data, match op with
  | (.read,x,w) => canRead b x w
  | (.write,x,w) => canWrite b x w

inductive Event where
  | caller (e : HeapFree.Registered.Event)
  | allocate (e : HeapAlloc.Registered.Event)
  | release (e : HeapFree.Registered.Event)

inductive Route (c : Call) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Route c s [] s
  | one {s t : RAMMachine} {off : Nat}
      (site : off ∈ Linked.rvOffsets)
      (pc : s.regs.get? .PC = some (Offset c.g.d.b.entry off))
      (execute : retire.run s = .ok true t)
      (scope : Safe c.g.d.b (observe (Offset c.g.d.b.entry off) off s)) :
      Route c s [.caller (observe (Offset c.g.d.b.entry off) off s)] t
  | allocate {a : HeapAlloc.RISCV64.Invocation} {es t}
      (extent : a.extent = c.g.d.b.extent) (physical : a.physical = c.g.physical)
      (entry : HeapAlloc.RISCV64.LoadedEntry c.g.d.allocLoad a)
      (steps : HeapAlloc.RISCV64.Steps c.g.d.b.allocator es a.initial t)
      (scope : ∀ e ∈ es, HeapAlloc.Registered.permitted
        (HeapAlloc.RISCV64.buffers c.g.d.b.allocator a) HeapAlloc.RISCV64.imageBytes.length 0 e)
      (done : t.regs.get? .PC = some (HeapAlloc.Registered.returnPC c.g.d.allocLoad)) :
      Route c a.initial (es.map Event.allocate) t
  | release {a : HeapFree.RISCV64.Invocation} {es t}
      (extent : a.extent = c.g.d.b.extent) (physical : a.physical = c.g.physical)
      (entry : HeapFree.RISCV64.LoadedEntry c.g.d.freeLoad a)
      (steps : HeapFree.RISCV64.Steps c.g.d.b.release es a.initial t)
      (scope : ∀ e ∈ es, HeapFree.Registered.permitted
        (HeapFree.RISCV64.buffers c.g.d.b.release a) HeapFree.RISCV64.imageBytes.length 0 e)
      (done : t.regs.get? .PC = some (HeapFree.Registered.returnPC c.g.d.freeLoad)) :
      Route c a.initial (es.map Event.release) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call) (t : RAMMachine) :=
  t.regs.get? .PC = some c.g.d.b.ret ∧ ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, (c.g.d.b.ram.Contains v ∨ (frame c.g.d.b).Contains v) →
    i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def model : Model .linuxRV where
  State := RAMMachine
  Call := Call
  Event := Event
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun c => advance c.g.d.b
  stop := fun c s => s.regs.get? .PC = some c.g.d.b.ret
  bytes := fun c => mappedBytesView c.g.physical
  status := fun t => t.regs.get? .x10
  abi := ABI
  frame := Frame
  children := HeapAlloc.RISCV64.LinuxExpected ∧ HeapFree.RISCV64.LinuxExpected
  checked := fun c t es => Route c c.g.s es t

def LinuxExpected := Quic.Baseline.Equal (requirements model)

end Quic.HistoryReserve.RVBody
