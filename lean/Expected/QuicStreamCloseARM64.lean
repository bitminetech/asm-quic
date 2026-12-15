import Expected.QuicStreamCloseBaseline
import Expected.QuicLookupARM64
import Models.QuicStreamCloseARM64

namespace Quic.StreamClose.ARM64
open Arm64
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.ARM64 (header reg)
abbrev OS := Lookup.ARM64.OS
abbrev Child (os : OS) := Lookup.ARM64.Call os .stream
abbrev lookup (os : OS) := Lookup.ARM64.model os .stream

structure Call (os : OS) where
  d : Data os.profile
  s : State
  loans : Loans d
  loaded : Loaded d s.mem.read8
  code : HasImage d.entry s.mem
  lookupImage : Lookup.ARM64.HasImage .stream d.d.b.entry s.mem
  child : Slot.ARM64.HasImage d.d.b.target s.mem
  exec : s.mem.canExec d.d.b.entry 52 = true
  pc : s.pc = d.entry
  live : s.status = .Running
  sp : s.sp = d.base + 32
  event : reg s 0 = d.event
  state : reg s 1 = d.d.b.state
  link : reg s 30 = d.ret
  flags : d.flags = fun off => s.mem.read64 (d.d.b.state + off + 48)
  read : ∀ r ∈ [d.d.b.ram,d.d.b.input,d.stack], ∀ a w, inside r a w →
    s.mem.canRead a w = true
  write : ∀ r ∈ [d.d.b.ram,d.frame], ∀ a w, inside r a w →
    s.mem.canWrite a w = true
  table : s.mem.read64 (d.d.b.table .stream) = d.d.v.table
  count : s.mem.read64 (d.d.b.count .stream) = d.d.v.count
  handle : s.mem.read64 d.d.b.handle = d.d.v.handle
  headers : d.d.v.header = header s.mem d.d.b.state

def observe (s : State) (i : Instr) : Obs := (s.pc,
    match i with
    | .ldr _ .X64 _ _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .ldp .W64 _ _ _ (.Offset r off) => some (s.readReg64 r+off,16)
    | .ldp .W64 _ _ _ (.PostIndex .sp _) => some (s.sp,16)
    | _ => none,
    match i with
    | .str .X64 _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .stp .W64 _ _ (.PreIndex .sp off) => some (s.sp+off,16)
    | _ => none)

abbrev advance := Lookup.ARM64.advance

variable {os : OS}

def access (d : Data p) (r : Region) (a : Address) (w : Nat) :=
  inside r a w ∨ (d.d.v.answer ≠ 0 ∧ a = d.flagAddr ∧ w = 8)

inductive Route (c : Call os) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : c.d.code.Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program c.d.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → access c.d c.d.stack a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → access c.d c.d.frame a w) :
      Route c s [observe s i] ((program c.d.entry).evalInst i s)
  | stream {child : Child os} {es t}
      (same : Lookup.Public c.d.d child.d)
      (linked : c.d.d.l = child.d.l)
      (run : Lookup.Witness (lookup os) child t es) : Route c child.s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.writable x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ ∀ x, t.mem.perm x = c.s.mem.perm x

def trace (entry base state off : Address) (xs : List Obs) : List Obs :=
  let idle := fun (i : Address) => (entry+i,none,none)
  let flags := state + off + 48
  [(entry,none,some (base,16)),idle 4,idle 8,idle 12,(entry+16,none,some (base+24,8)),idle 20,
    idle 24,idle 28] ++ xs ++ [(entry+32,some (base+16,16),none),idle 36] ++
    (if off = 0 then [] else [idle 40,(entry+44,some (flags,8),none),idle 48,
      (entry+52,none,some (flags,8))]) ++ [(entry+56,some (base,16),none),idle 60]

def model (os : OS) : Model os.profile where
  State := State
  Call := Call os
  data := Call.d
  initial := Call.s
  advance := fun _ => advance
  stop := fun c t => t.pc = c.d.ret
  status := fun t => some (reg t 0)
  read := fun _ t a => some (t.mem.read8 a)
  abi := ABI
  frame := Frame
  child := lookup os
  trace := trace
  checked := fun c t es => Route c c.s es t

end Quic.StreamClose.ARM64
