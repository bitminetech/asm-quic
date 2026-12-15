import Expected.QuicOnCloseLayout
import Expected.QuicLookupARM64
import Models.QuicOnCloseARM64

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.ARM64 (header reg)
abbrev OS := Lookup.ARM64.OS
abbrev Child (os : OS) := Lookup.ARM64.Call os .connection
abbrev lookup (os : OS) := Lookup.ARM64.model os .connection

structure Call (os : OS) where
  d : Data os.profile
  s : State
  loans : Loans d
  loaded : Loaded d s.mem.read8
  code : HasImage d.entry s.mem
  lookupImage : Lookup.ARM64.HasImage .connection d.d.b.entry s.mem
  child : Slot.ARM64.HasImage d.d.b.target s.mem
  exec : s.mem.canExec d.d.b.entry 52 = true
  pc : s.pc = d.entry
  live : s.status = .Running
  sp : s.sp = d.base + 48
  event : reg s 0 = d.event
  state : reg s 1 = d.d.b.state
  link : reg s 30 = d.ret
  values : Projection d s.mem.read64
  read : ∀ r ∈ [d.d.b.ram,d.d.b.input,d.stack], ∀ a w, inside r a w →
    s.mem.canRead a w = true
  write : ∀ r ∈ [d.d.b.ram,d.frame], ∀ a w, inside r a w →
    s.mem.canWrite a w = true
  table : s.mem.read64 (d.d.b.table .connection) = d.d.v.table
  count : s.mem.read64 (d.d.b.count .connection) = d.d.v.count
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
  inside r a w ∨ (d.d.v.answer ≠ 0 ∧ (a = d.flagAddr ∨ a = d.conn+8) ∧ w = 8)

inductive Route (c : Call os) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : c.d.code.Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program c.d.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → access c.d c.d.stack a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → access c.d c.d.frame a w) :
      Route c s [observe s i] ((program c.d.entry).evalInst i s)
  | connection {child : Child os} {es t}
      (same : Lookup.Public c.d.d child.d)
      (linked : c.d.d.l = child.d.l)
      (run : Lookup.Witness (lookup os) child t es) : Route c child.s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 31 → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.touched x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ ∀ x, t.mem.perm x = c.s.mem.perm x

end Quic.OnClose.ARM64
