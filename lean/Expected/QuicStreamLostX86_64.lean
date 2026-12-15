import Expected.QuicStreamLostBaseline
import Expected.QuicRangesAddX86_64
import Models.QuicStreamLostX86_64
import Expected.QuicHeapAllocX86
import Expected.QuicHeapFreeX86

namespace Quic.StreamLoss.X86_64

open X86 Registered
open Quic.CrxTouches.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside)

abbrev bytes := HeapAlloc.X86_64.bytes
abbrev OS := RangesAdd.X86_64.OS
abbrev Site := Fin encodings.length

def frame (b : Buffers) : Region := ⟨b.sp-128,128⟩
def stack (b : Buffers) : Region := ⟨b.sp-128,136⟩
def fp (b : Buffers) := b.sp-120

structure Code (b : Buffers) (m : Mem) : Prop where
  caller : Image b.entry m
  callee : RangesAdd.X86_64.HasImage b.target m

structure Call (os : OS) where
  d : Data os.profile
  s : Cpu
  data : bytes s.mem = d.m
  code : Code d.b s.mem
  pc : s.rip = d.b.entry
  live : s.ms = none
  sp : s.regs.rsp = d.b.sp
  state : s.regs.rdi = d.b.state
  input : s.regs.rsi = d.b.request
  link : s.mem.readSize .q d.b.sp = d.b.ret
  direction : s.flags.df = false
  canonicalAddress : ∀ r ∈ [d.b.ram,d.b.input,stack d.b,d.b.entryText os.profile d.e,
    d.b.code os.profile,d.b.callee os.profile], ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.b.ret = true

inductive Event where
  | caller (op : Access)
  | add (e : Obs)

def Safe (b : Buffers) (op : Access) :=
  (∀ r ∈ op.2.2.1, inside b.ram r.1 r.2 ∨ inside b.input r.1 r.2 ∨ inside (stack b) r.1 r.2) ∧
  (∀ w ∈ op.2.2.2, inside b.ram w.1 w.2 ∨ inside (frame b) w.1 w.2)

def member (base : Val) (size : Nat) (x : Val) : Bool :=
  decide (base.toNat ≤ x.toNat ∧ x.toNat < base.toNat+size)

def advance (b : Buffers) (s : Cpu) : Option Cpu :=
  if s.ms.isSome then none else
    (if member b.entry 127 s.rip then fetchBody b.entry s
     else if member b.target 298 s.rip then RangesAdd.X86_64.fetch b.target s
     else none).map fun i => step i s

variable {os : OS}

inductive Route (c : Call os) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : member c.d.b.entry 127 s.rip = true) (live : s.ms = none)
      (loaded : fetchBody c.d.b.entry s = some i)
      (scope : Safe c.d.b (observe s i)) :
      Route c s [.caller (observe s i)] (step i s)
  | add {a : Cpu} {es t}
      (entry : RangesAdd.Registered.Entered (RangesAdd.X86_64.registered os) c.d.childLoad a)
      (layout : (RangesAdd.X86_64.registered os).layout c.d.childLoad a = c.d.b.child os.profile)
      (run : RangesAdd.Registered.Runs (RangesAdd.X86_64.registered os) c.d.childLoad a es t)
      (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.fetch.address)
      (done : (RangesAdd.X86_64.registered os).complete c.d.childLoad a t) :
      Route c a (es.map Event.add) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.b.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os) (t : Cpu) :=
  ∀ x, ¬ c.d.b.ram.Contains x → ¬ (frame c.d.b).Contains x →
    t.mem.read x = c.s.mem.read x

def cpu (k : Public) (pc len : Nat) (rd wr : Option (Val × Nat)) :=
  Event.caller (Offset k.b.entry pc,len,rd,wr)

def pushedEvents (k : Public) :=
  [cpu k 0 1 none (some ((Offset (frame k.b).base 120),8)),
   cpu k 1 1 none (some ((Offset (frame k.b).base 112),8)),
   cpu k 2 2 none (some ((Offset (frame k.b).base 104),8)),
   cpu k 4 2 none (some ((Offset (frame k.b).base 96),8)),
   cpu k 6 2 none (some ((Offset (frame k.b).base 88),8)),
   cpu k 8 2 none (some ((Offset (frame k.b).base 80),8)),
   cpu k 10 4 none none]

def resetEvents (k : Public) :=
  [cpu k 14 3 none none,
   cpu k 17 3 (some (k.b.request,8)) none,
   cpu k 20 4 (some ((Offset k.b.request 8),8)) none,
   cpu k 24 2 none none,
   cpu k 26 7 (some ((Offset k.b.state 48),4)) none,
   cpu k 33 2 none none]

def finEvents (k : Public) :=
  [cpu k 35 5 (some ((Offset k.b.request 16),8)) none,
   cpu k 40 2 none none]

def ackEvents (k : Public) :=
  [cpu k 42 8 (some ((Offset k.b.state 200),8)) none,
   cpu k 50 2 none none]

def markEvents (k : Public) :=
  [cpu k 52 8 (some ((Offset k.b.state 48),8)) (some ((Offset k.b.state 48),8))]

def clipEvents (k : Public) :=
  [cpu k 60 4 (some ((Offset k.b.state 112),8)) none,
   cpu k 64 3 none none,
   cpu k 67 4 none none,
   cpu k 71 3 none none,
   cpu k 74 2 none none]

def invokeEvents (k : Public) :=
  [cpu k 76 7 none none,
   cpu k 83 5 none (some ((Offset (frame k.b).base 40),8)),
   cpu k 88 5 none (some ((Offset (frame k.b).base 48),8)),
   cpu k 93 9 none (some ((Offset (frame k.b).base 56),8)),
   cpu k 102 5 none none,
   cpu k 107 5 none (some ((frame k.b).base,8))]

def exitEvents (k : Public) :=
  [cpu k 112 4 none none,
   cpu k 116 2 (some ((Offset (frame k.b).base 80),8)) none,
   cpu k 118 2 (some ((Offset (frame k.b).base 88),8)) none,
   cpu k 120 2 (some ((Offset (frame k.b).base 96),8)) none,
   cpu k 122 2 (some ((Offset (frame k.b).base 104),8)) none,
   cpu k 124 1 (some ((Offset (frame k.b).base 112),8)) none,
   cpu k 125 1 (some ((Offset (frame k.b).base 120),8)) none,
   cpu k 126 1 (some ((Offset (frame k.b).base 128),8)) none]

def retryEvents (k : Public) :=
  finEvents k ++ (if k.q.fin = 0 then [] else
    ackEvents k ++ (if k.finAcked then [] else markEvents k))

def trace (k : Public) (child : List Obs) :=
  pushedEvents k ++ resetEvents k ++
    (if k.reset then [] else retryEvents k ++ clipEvents k ++
      (if k.needed then invokeEvents k ++ child.map Event.add else [])) ++ exitEvents k

def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Call os
  Event := Event
  data := Call.d
  initial := Call.s
  advance := fun c => advance c.d.b
  stop := fun c s => s.rip = c.d.b.ret
  bytes := fun _ s => bytes s.mem
  status := fun t => some t.regs.rax
  abi := ABI
  frame := Frame
  child := RangesAdd.X86_64.registered os
  trace := trace
  checked := fun c t es => Route c c.s es t

def LinuxExpected := Quic.Baseline.Equal (requirements (model .linux))
def MacosExpected := Quic.Baseline.Equal (requirements (model .macos))
def WindowsExpected := Quic.Baseline.Equal (requirements (model .windows))

end Quic.StreamLoss.X86_64
