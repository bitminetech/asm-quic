import Models.RISCV64Resident
import Expected.QuicStreamLostBaseline
import Expected.QuicRangesAddRISCV64
import Models.QuicStreamLostRISCV64
import Expected.QuicHeapAllocRISCV64
import Expected.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.CrxTouches.Registered (Obs)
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
  (n = 1 ∨ n = 8) ∧ v.toNat % n = 0 ∧
  (inside b.ram v n ∨ inside b.input v n ∨ inside (frame b) v n)

def canWrite (b : Buffers) (v : Address) (n : Nat) : Prop :=
  n = 8 ∧ v.toNat % n = 0 ∧ (inside b.ram v n ∨ inside (frame b) v n)

structure Loaded (g : Guest) : Prop where
  pc : g.s.regs.get? .PC = some g.d.b.entry
  link : g.s.regs.get? .x1 = some g.d.b.ret
  sp : g.s.regs.get? .x2 = some g.d.b.sp
  state : g.s.regs.get? .x10 = some g.d.b.state
  input : g.s.regs.get? .x11 = some g.d.b.request
  registers : ∀ r ∈ saved, (g.s.regs.get? r).isSome
  entry : mappedBytesView g.physical g.s = g.d.m
  code : ∀ r ∈ [g.d.b.code .linuxRV,g.d.b.callee .linuxRV], ∀ v, r.Contains v →
    g.footprint (g.physical v).toNat
  live : ∀ s, stable g s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, stable g s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Quic.StreamLost.Linked.rvOffsets,
    InitialFetchGranules (mapping g s) s (Offset g.d.b.entry off) (halfword off) (halfword (off+2))
  childFetch : ∀ s, stable g s → ∀ off ∈ RangesAdd.RISCV64.offsets,
    InitialFetchGranules (mapping g s) s (Offset g.d.b.target off)
      (RangesAdd.RISCV64.halfword off) (RangesAdd.RISCV64.halfword (off+2))
  listValid : (Region.mk (g.physical (g.d.b.state+128)) 72).Valid
  listLinear : ∀ i < 72, g.physical (g.d.b.state+128 + BitVec.ofNat 64 i) =
    g.physical (g.d.b.state+128) + BitVec.ofNat 64 i
  listCount : ∀ s, stable g s →
    OrdinaryByteWrite s (g.d.b.state+128) (g.physical (g.d.b.state+128))
  listWords : ∀ s, stable g s → ∀ i, i+8 ≤ 72 → i % 8 = 0 →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s (g.d.b.state+128 + BitVec.ofNat 64 i)
      (g.physical (g.d.b.state+128) + BitVec.ofNat 64 i)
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
  if member b.entry 134 pc then retire
  else if member b.target 248 pc then retireFetched RangesAdd.RISCV64.execute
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
    | 30 => [(.read, reg s .x11, 8)]
    | 34 => [(.read, reg s .x11 + 8, 8)]
    | 38 => [(.read, reg s .x11 + 16, 8)]
    | 42 => [(.read, reg s .x18 + 48, 8)]
    | 56 => [(.read, reg s .x18 + 200, 8)]
    | 68 => [(.write, reg s .x18 + 48, 8)]
    | 72 => [(.read, reg s .x18 + 112, 8)]
    | 90 => [(.write, reg s .x2 + 112, 8)]
    | 92 => [(.write, reg s .x2 + 120, 8)]
    | 96 => [(.write, reg s .x2 + 128, 8)]
    | 104 => [(.read, reg s .x2, 8)]
    | 106 => [(.read, reg s .x2 + 8, 8)]
    | 108 => [(.read, reg s .x2 + 16, 8)]
    | 110 => [(.read, reg s .x2 + 24, 8)]
    | 112 => [(.read, reg s .x2 + 32, 8)]
    | 114 => [(.read, reg s .x2 + 40, 8)]
    | 116 => [(.read, reg s .x2 + 48, 8)]
    | 118 => [(.read, reg s .x2 + 56, 8)]
    | 120 => [(.read, reg s .x2 + 64, 8)]
    | 122 => [(.read, reg s .x2 + 72, 8)]
    | 124 => [(.read, reg s .x2 + 80, 8)]
    | 126 => [(.read, reg s .x2 + 88, 8)]
    | 128 => [(.read, reg s .x2 + 96, 8)]
    | _ => []⟩

def Safe (b : Buffers) (e : HeapFree.Registered.Event) :=
  ∀ op ∈ e.data, match op with
  | (.read,x,w) => canRead b x w
  | (.write,x,w) => canWrite b x w

inductive Event where
  | caller (e : HeapFree.Registered.Event)
  | add (e : Obs)

inductive Route (c : Call) : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Route c s [] s
  | one {s t : RAMMachine} {off : Nat}
      (site : off ∈ Quic.StreamLost.Linked.rvOffsets)
      (pc : s.regs.get? .PC = some (Offset c.g.d.b.entry off))
      (execute : retire.run s = .ok true t)
      (scope : Safe c.g.d.b (observe (Offset c.g.d.b.entry off) off s)) :
      Route c s [.caller (observe (Offset c.g.d.b.entry off) off s)] t
  | add {a : RangesAdd.RISCV64.Invocation} {es t}
      (entry : RangesAdd.Registered.Entered (RangesAdd.RISCV64.registered) c.g.d.childLoad a)
      (layout : (RangesAdd.RISCV64.registered).layout c.g.d.childLoad a = c.g.d.b.child .linuxRV)
      (run : RangesAdd.Registered.Runs (RangesAdd.RISCV64.registered) c.g.d.childLoad a es t)
      (fetches : ∀ o ∈ es, (c.g.d.b.callee .linuxRV).Contains o.fetch.address)
      (done : (RangesAdd.RISCV64.registered).complete c.g.d.childLoad a t) :
      Route c a.state (es.map Event.add) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

structure ABI (c : Call) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some c.g.d.b.ret
  regs : ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r
  retains : RetainsRAM c.g.s t

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, (c.g.d.b.ram.Contains v ∨ (frame c.g.d.b).Contains v) →
    i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def cpu (k : Public) (off : Nat) (ops : List (HeapFree.Registered.Access × Address × Nat)) :=
  let pc := Offset k.b.entry off
  Event.caller ⟨pc,fetchWidth pc off,ops⟩

def pushedEvents (k : Public) :=
  [cpu k 0 [],
   cpu k 2 [(.write,(frame k.b).base,8)],
   cpu k 4 [(.write,(Offset (frame k.b).base 8),8)],
   cpu k 6 [(.write,(Offset (frame k.b).base 16),8)],
   cpu k 8 [(.write,(Offset (frame k.b).base 24),8)],
   cpu k 10 [(.write,(Offset (frame k.b).base 32),8)],
   cpu k 12 [(.write,(Offset (frame k.b).base 40),8)],
   cpu k 14 [(.write,(Offset (frame k.b).base 48),8)],
   cpu k 16 [(.write,(Offset (frame k.b).base 56),8)],
   cpu k 18 [(.write,(Offset (frame k.b).base 64),8)],
   cpu k 20 [(.write,(Offset (frame k.b).base 72),8)],
   cpu k 22 [(.write,(Offset (frame k.b).base 80),8)],
   cpu k 24 [(.write,(Offset (frame k.b).base 88),8)],
   cpu k 26 [(.write,(Offset (frame k.b).base 96),8)]]

def resetEvents (k : Public) :=
  [cpu k 28 [],
   cpu k 30 [(.read,k.b.request,8)],
   cpu k 34 [(.read,(Offset k.b.request 8),8)],
   cpu k 38 [(.read,(Offset k.b.request 16),8)],
   cpu k 40 [],
   cpu k 42 [(.read,(Offset k.b.state 48),8)],
   cpu k 46 [],
   cpu k 50 []]

def finEvents (k : Public) :=
  [cpu k 54 []]

def ackEvents (k : Public) :=
  [cpu k 56 [(.read,(Offset k.b.state 200),8)],
   cpu k 60 []]

def markEvents (k : Public) :=
  [cpu k 64 [],
   cpu k 68 [(.write,(Offset k.b.state 48),8)]]

def clipEvents (k : Public) :=
  [cpu k 72 [(.read,(Offset k.b.state 112),8)], cpu k 76 []] ++
  (if k.q.first < k.acknowledged then [cpu k 80 []] else []) ++ [cpu k 82 []]

def invokeEvents (k : Public) :=
  [cpu k 86 [],
   cpu k 90 [(.write,(Offset (frame k.b).base 112),8)],
   cpu k 92 [(.write,(Offset (frame k.b).base 120),8)],
   cpu k 94 [],
   cpu k 96 [(.write,(Offset (frame k.b).base 128),8)],
   cpu k 98 [],
   cpu k 100 []]

def exitEvents (k : Public) :=
  [cpu k 104 [(.read,(frame k.b).base,8)],
   cpu k 106 [(.read,(Offset (frame k.b).base 8),8)],
   cpu k 108 [(.read,(Offset (frame k.b).base 16),8)],
   cpu k 110 [(.read,(Offset (frame k.b).base 24),8)],
   cpu k 112 [(.read,(Offset (frame k.b).base 32),8)],
   cpu k 114 [(.read,(Offset (frame k.b).base 40),8)],
   cpu k 116 [(.read,(Offset (frame k.b).base 48),8)],
   cpu k 118 [(.read,(Offset (frame k.b).base 56),8)],
   cpu k 120 [(.read,(Offset (frame k.b).base 64),8)],
   cpu k 122 [(.read,(Offset (frame k.b).base 72),8)],
   cpu k 124 [(.read,(Offset (frame k.b).base 80),8)],
   cpu k 126 [(.read,(Offset (frame k.b).base 88),8)],
   cpu k 128 [(.read,(Offset (frame k.b).base 96),8)],
   cpu k 130 [],
   cpu k 132 []]

def retryEvents (k : Public) :=
  finEvents k ++ (if k.q.fin = 0 then [] else
    ackEvents k ++ (if k.finAcked then [] else markEvents k))

def trace (k : Public) (child : List Obs) :=
  pushedEvents k ++ resetEvents k ++
    (if k.reset then [] else retryEvents k ++ clipEvents k ++
      (if k.needed then invokeEvents k ++ child.map Event.add else [])) ++ exitEvents k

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
  child := RangesAdd.RISCV64.registered
  trace := trace
  checked := fun c t es => Route c c.g.s es t

def LinuxExpected := Quic.Baseline.Equal (requirements model)

end Quic.StreamLoss.RVBody
