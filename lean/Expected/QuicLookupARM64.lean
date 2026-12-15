import Expected.QuicLookupBaseline
import Expected.QuicSlotARM64Baseline
import Models.QuicLookupARM64
import Expected.QuicHeapAllocContract

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
abbrev OS := Slot.ARM64.OS

def reg (s : State) (i : BitVec 5) := s.readReg64 (.gpr i)
def header (m : Memory) (base off : Address) : Slot.Header :=
  ⟨m.read32 (base + off),m.read32 (base + off + 4)⟩

structure Call (os : OS) (k : TableKind) where
  d : Data os.profile k
  s : State
  loaded : Loaded d s.mem.read8
  code : HasImage k d.b.entry s.mem
  child : Slot.ARM64.HasImage d.b.target s.mem
  exec : s.mem.canExec d.b.entry 52 = true
  pc : s.pc = d.b.entry
  live : s.status = .Running
  sp : s.sp = d.b.low + 32
  state : reg s 0 = d.b.state
  input : reg s 1 = d.b.handle
  output : reg s 2 = d.b.output
  link : reg s 30 = d.b.ret
  table : s.mem.read64 (d.b.table k) = d.v.table
  count : s.mem.read64 (d.b.count k) = d.v.count
  handle : s.mem.read64 d.b.handle = d.v.handle
  headers : d.v.header = header s.mem d.b.state
  read : ∀ r ∈ [d.b.ram,d.b.input,d.b.frame os.profile], ∀ a w, inside r a w →
    s.mem.canRead a w = true
  write : ∀ r ∈ [d.b.result,d.b.frame os.profile], ∀ a w, inside r a w →
    s.mem.canWrite a w = true

def observe (s : State) (i : Instr) : Obs := (s.pc,
    match i with
    | .ldp .W64 _ _ _ (.PostIndex .sp _) => some (s.sp,16)
    | _ => none,
    match i with
    | .str .X64 _ (.Offset .sp off) => some (s.sp+off,8)
    | .stp .W64 _ _ (.PreIndex .sp off) => some (s.sp+off,16)
    | _ => none)

def advance (s : State) : Option State :=
  if s.status = .Running then
    ((program .connection 0).fetchMem s.mem s.pc).map ((program .connection 0).evalInst · s)
  else none

variable {os : OS} {k : TableKind}

inductive Route (c : Call os k) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : (c.d.b.code os.profile k).Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program k c.d.b.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → inside (c.d.b.frame os.profile) a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → inside (c.d.b.frame os.profile) a w) :
      Route c s [observe s i] ((program k c.d.b.entry).evalInst i s)
  | slot {a : State} {es t}
      (entry : Slot.Registered.Entered (Slot.ARM64.registered os) c.d.ch k c.d.b.size a)
      (ptr : Slot.ARM64.ptrs a = c.d.b.ptrs os.profile k)
      (values : Slot.Registered.Agrees c.d.v (Slot.ARM64.values a))
      (run : Slot.ARM64.Complete c.d.ch.actualEntry a es t)
      (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.1) : Route c a es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os k) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.b.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = c.s.regs.read i

def Frame (c : Call os k) (t : State) :=
  (∀ x, ¬ c.d.b.result.Contains x → ¬ (c.d.b.frame os.profile).Contains x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ ∀ x, t.mem.perm x = c.s.mem.perm x

def trace (b : Buffers) (xs : List Obs) : List Obs :=
  let idle := fun (i : Address) => (b.entry + i,none,none)
  [(b.entry,none,some (b.low,16)),idle 4,idle 8,idle 12,idle 16,idle 20,
   (b.entry+24,none,some (b.low+16,8)),idle 28,idle 32,idle 36,idle 40] ++ xs ++
   [(b.entry+44,some (b.low,16),none),idle 48]

def model (os : OS) (k : TableKind) : Model os.profile k where
  State := State
  Call := Call os k
  data := Call.d
  initial := Call.s
  advance := fun _ => advance
  stop := fun c t => t.pc = c.d.b.ret
  status := fun t => some (reg t 0)
  output := fun c t i => some (t.mem.read8 (atByte c.d.b.output i))
  abi := ABI
  frame := Frame
  child := Slot.ARM64.registered os
  trace := trace
  checked := fun c t es => Route c c.s es t

end Quic.Lookup.ARM64
