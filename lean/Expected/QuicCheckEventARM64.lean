import Requirements.QuicCheckAddrARM64Equal
import Expected.QuicCheckEventBaseline
import Expected.QuicLookupARM64
import Models.QuicCheckEventARM64

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.ARM64 (header reg)
abbrev OS := CheckAddr.ARM64.OS

structure Call (os : OS) where
  d : Data os.profile
  s : State
  loaded : Loaded d s.mem.read8 s.mem.read64
  code : HasImage d.a.entry s.mem
  nestedCode : CheckAddr.ARM64.HasImage (d.a.entry-48) s.mem
  pc : s.pc = d.a.entry
  live : s.status = .Running
  sp : s.sp = d.a.sp
  event : reg s 0 = d.a.event
  room : reg s 1 = d.a.room
  output : reg s 2 = d.a.output
  link : reg s 30 = d.a.ret
  read : ∀ v n, CanRead os.profile d.a v n → s.mem.canRead v n = true
  write : ∀ v n, CanWrite d.a v n → s.mem.canWrite v n = true

def observe (s : State) (i : Instr) : Obs := (s.pc,
    match i with
    | .ldr _ .X64 _ _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .ldp .W64 false _ _ (.PostIndex .sp _) => some (s.sp,16)
    | _ => none,
    match i with
    | .stp .W64 _ _ (.PreIndex .sp off) => some (s.sp+off,16)
    | .str .X64 _ (.Offset r off) => some (s.readReg64 r+off,8)
    | _ => none)

def runAddress (pc : Address) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => do
    if s.status ≠ .Running then none else
      let i ← (CheckAddr.ARM64.program pc).fetchMem s.mem s.pc
      runAddress pc n ((CheckAddr.ARM64.program pc).evalInst i s)

def advance (base : Address) (s : State) : Option State :=
  if s.pc = base - 48 then runAddress (base-48) 10 s else
  if s.status = .Running then
    ((program base).fetchMem s.mem s.pc).map ((program base).evalInst · s)
  else none

variable {os : OS}

inductive Route (c : Call os) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : (c.d.a.code os.profile).Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program c.d.a.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → CanRead os.profile c.d.a a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → CanWrite c.d.a a w) :
      Route c s [observe s i] ((program c.d.a.entry).evalInst i s)
  | nested {s t : State} {l : Quic.Put24.Contract.Load os.profile} {es : List Obs}
      (site : l = c.d.datagram.nested ∨ l = c.d.dial.nested)
      (entry : Quic.CheckAddr.ARM64.Entry os l s)
      (returned : t.status = .Running)
      (steps : (Quic.CheckAddr.ARM64.registered os).fetched l s es t)
      (inside : ∀ e ∈ es, (c.d.a.callee os.profile).Contains e.1) :
      Route c s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.a.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 31 → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.a.result.Contains x → ¬ c.d.a.frame.Contains x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ ∀ x, t.mem.perm x = c.s.mem.perm x

def model (os : OS) : Model os.profile where
  State := State
  Call := Call os
  data := fun c => c.d
  initial := fun c => c.s
  advance := fun c => advance c.d.a.entry
  stop := fun c t => t.pc = c.d.a.ret
  status := fun t => some (reg t 0)
  word := fun _ t => t.mem.read64
  abi := ABI
  frame := Frame
  route := Route

end Quic.CheckEvent.ARM64
