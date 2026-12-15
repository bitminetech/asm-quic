import Expected.QuicStreamLostBaseline
import Expected.QuicRangesAddARM64
import Models.QuicStreamLostARM64
import Expected.QuicHeapAllocARM64
import Expected.QuicHeapFreeARM64

namespace Quic.StreamLoss.ARM64

open Arm64 Registered
open Quic.CrxTouches.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside)

abbrev reg := HeapAlloc.ARM64.reg
abbrev bytes := HeapAlloc.ARM64.bytes
abbrev OS := RangesAdd.ARM64.OS
abbrev Site := Fin words.length

def frame (b : Buffers) : Region := ⟨b.sp-128,128⟩
def fp (b : Buffers) := b.sp-128

structure Permission (b : Buffers) (m : Memory) : Prop where
  caller : HasImage b.entry m
  callee : RangesAdd.ARM64.HasImage b.target m
  ramRead : ∀ a n, inside b.ram a n → m.canRead a n = true
  ramWrite : ∀ a n, inside b.ram a n → m.canWrite a n = true
  input : ∀ a n, inside b.input a n → m.canRead a n = true
  stackRead : ∀ a n, inside (frame b) a n → m.canRead a n = true
  stackWrite : ∀ a n, inside (frame b) a n → m.canWrite a n = true

structure Call (os : OS) where
  d : Data os.profile
  s : State
  data : bytes s.mem = d.m
  grants : Permission d.b s.mem
  pc : s.pc = d.b.entry
  live : s.status = .Running
  sp : s.sp = d.b.sp
  state : reg s 0 = d.b.state
  input : reg s 1 = d.b.request
  link : reg s 30 = d.b.ret

inductive Event where
  | caller (pc : Address) (op : Option (HeapAlloc.Registered.Access × Address × Nat))
  | add (e : Obs)

def observe (s : State) (i : Instr) : Event :=
  .caller s.pc (match i with
    | .ldr _ width _ _ (.Offset r off) | .ldr _ width _ _ (.UnscaledOffset r off) =>
      some (.read,s.readReg64 r + off,width.bytes)
    | .ldp .W64 _ _ _ (.Offset r off) => some (.read,s.readReg64 r + off,16)
    | .ldp .W64 _ _ _ (.PostIndex r _) => some (.read,s.readReg64 r,16)
    | .str width _ (.Offset r off) => some (.write,s.readReg64 r + off,width.bytes)
    | .stp .W64 _ _ (.Offset r off) | .stp .W64 _ _ (.PreIndex r off) =>
      some (.write,s.readReg64 r + off,16)
    | _ => none)

def Safe (b : Buffers) : Event → Prop
  | .caller _ none => True
  | .caller _ (some (.read,x,n)) => inside b.ram x n ∨ inside b.input x n ∨ inside (frame b) x n
  | .caller _ (some (.write,x,n)) => inside b.ram x n ∨ inside (frame b) x n
  | _ => False

def advance (s : State) : Option State :=
  if s.status = .Running then
    match (program 0).fetchMem s.mem s.pc with
    | some i => some ((program 0).evalInst i s)
    | none => some { s with status := .Halted }
  else none

variable {os : OS}

inductive Route (c : Call os) : State → List Event → State → Prop where
  | done (s : State) : Route c s [] s
  | one {s : State} {i : Site}
      (pc : s.pc = address c.d.b.entry i.val) (live : s.status = .Running)
      (loaded : (program c.d.b.entry).fetchMem s.mem s.pc = some (instruction i.val))
      (scope : Safe c.d.b (observe s (instruction i.val))) :
      Route c s [observe s (instruction i.val)] ((program c.d.b.entry).evalInst (instruction i.val) s)
  | add {a : State} {es t}
      (entry : RangesAdd.Registered.Entered (RangesAdd.ARM64.registered os) c.d.childLoad a)
      (layout : (RangesAdd.ARM64.registered os).layout c.d.childLoad a = c.d.b.child os.profile)
      (run : RangesAdd.Registered.Runs (RangesAdd.ARM64.registered os) c.d.childLoad a es t)
      (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.fetch.address)
      (done : (RangesAdd.ARM64.registered os).complete c.d.childLoad a t) :
      Route c a (es.map Event.add) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.b.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.b.ram.Contains x → ¬ (frame c.d.b).Contains x →
    t.mem.read8 x = c.s.mem.read8 x) ∧
  (∀ x, t.mem.perm x = c.s.mem.perm x) ∧
  ∀ x w, c.s.mem.canRead x w = true → t.mem.canRead x w = true

def cpu (k : Public) (j : Nat) (op : Option (HeapAlloc.Registered.Access × Address × Nat)) :=
  Event.caller (address k.b.entry j) op

def pushedEvents (k : Public) :=
  [cpu k 0 (some (.write,(fp k.b),16)),
   cpu k 1 none,
   cpu k 2 (some (.write,(Offset (fp k.b) 16),16)),
   cpu k 3 (some (.write,(Offset (fp k.b) 32),16)),
   cpu k 4 (some (.write,(Offset (fp k.b) 48),16)),
   cpu k 5 (some (.write,(Offset (fp k.b) 64),16)),
   cpu k 6 (some (.write,(Offset (fp k.b) 80),16))]

def resetEvents (k : Public) :=
  [cpu k 7 none,
   cpu k 8 (some (.read,k.b.request,16)),
   cpu k 9 (some (.read,(Offset k.b.request 16),8)),
   cpu k 10 (some (.read,(Offset k.b.state 48),8)),
   cpu k 11 none,
   cpu k 12 none]

def finEvents (k : Public) :=
  [cpu k 13 none]

def ackEvents (k : Public) :=
  [cpu k 14 (some (.read,(Offset k.b.state 200),8)),
   cpu k 15 none]

def markEvents (k : Public) :=
  [cpu k 16 none,
   cpu k 17 (some (.write,(Offset k.b.state 48),8))]

def clipEvents (k : Public) :=
  [cpu k 18 (some (.read,(Offset k.b.state 112),8)),
   cpu k 19 none,
   cpu k 20 none,
   cpu k 21 none,
   cpu k 22 none]

def invokeEvents (k : Public) :=
  [cpu k 23 none,
   cpu k 24 (some (.write,(Offset (fp k.b) 96),16)),
   cpu k 25 none,
   cpu k 26 (some (.write,(Offset (fp k.b) 112),8)),
   cpu k 27 none,
   cpu k 28 none]

def exitEvents (k : Public) :=
  [cpu k 29 (some (.read,(Offset (fp k.b) 80),16)),
   cpu k 30 (some (.read,(Offset (fp k.b) 64),16)),
   cpu k 31 (some (.read,(Offset (fp k.b) 48),16)),
   cpu k 32 (some (.read,(Offset (fp k.b) 32),16)),
   cpu k 33 (some (.read,(Offset (fp k.b) 16),16)),
   cpu k 34 (some (.read,(fp k.b),16)),
   cpu k 35 none]

def retryEvents (k : Public) :=
  finEvents k ++ (if k.q.fin = 0 then [] else
    ackEvents k ++ (if k.finAcked then [] else markEvents k))

def trace (k : Public) (child : List Obs) :=
  pushedEvents k ++ resetEvents k ++
    (if k.reset then [] else retryEvents k ++ clipEvents k ++
      (if k.needed then invokeEvents k ++ child.map Event.add else [])) ++ exitEvents k

def model (os : OS) : Model os.profile where
  State := State
  Call := Call os
  Event := Event
  data := Call.d
  initial := Call.s
  advance := fun _ => advance
  stop := fun c s => s.pc = c.d.b.ret
  bytes := fun _ s => bytes s.mem
  status := fun t => some (reg t 0)
  abi := ABI
  frame := Frame
  child := RangesAdd.ARM64.registered os
  trace := trace
  checked := fun c t es => Route c c.s es t

def LinuxExpected := Quic.Baseline.Equal (requirements (model .linux))
def MacosExpected := Quic.Baseline.Equal (requirements (model .macos))
def WindowsExpected := Quic.Baseline.Equal (requirements (model .windows))

end Quic.StreamLoss.ARM64
