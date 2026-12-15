import Expected.QuicWakeAtX86
import Expected.QuicConnDeadlineBaseline
import Expected.QuicLookupX86_64
import Models.QuicConnDeadlineX86_64

namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
abbrev OS := WakeAt.X86_64.OS
abbrev wake (os : OS) := WakeAt.X86_64.registered os

structure Call (os : OS) where
  d : Data os.profile
  s : Cpu
  loans : Loans d
  loaded : Loaded d s.mem.read
  pc : s.rip = d.entry
  live : s.ms = none
  sp : s.regs.rsp = d.base + 48
  conn : s.regs.rdi = d.conn
  node : s.regs.rsi = d.node
  wakePtr : s.regs.rdx = d.wake
  link : s.mem.readSize .q (d.base + 48) = d.ret
  timers : d.t = d.project (s.mem.readSize .q)
  prior : s.mem.readSize .q d.wake = d.prior
  direction : s.flags.df = false
  canon : ∀ r ∈ (d.output :: d.inputs) ++ d.texts, ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.ret = true

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret | .pop .q _ => (s.rip,some (s.regs.rsp,8),none)
  | .push .q _ | .call _ => (s.rip,none,some (s.regs.rsp-8,8))
  | .mov .q _ (.mem ea) => (s.rip,some (ea.addr s next,8),none)
  | .bin _ .q _ (.mem ea) | .bin _ .q (.mem ea) _ => (s.rip,some (ea.addr s next,8),none)
  | .mov .q (.mem ea) _ => (s.rip,none,some (ea.addr s next,8))
  | _ => (s.rip,none,none)

def advance (d : Data p) (s : Cpu) : Option Cpu :=
  if d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < d.entry.toNat+187 then
    if s.ms.isSome then none else (fetchBody d.entry s).map fun i => step i s
  else if s.ms.isSome then none else (WakeAt.X86_64.fetch d.target s).map fun i => step i s

variable {os : OS}

inductive Route (c : Call os) : Cpu → List Obs → Cpu → Prop where
  | done (s) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : c.d.code.Contains s.rip)
      (live : s.ms = none)
      (loaded : fetchBody c.d.entry s = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → c.d.readable a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → inside c.d.frame a w) :
      Route c s [observe s i] (step i s)
  | child {j : Fin 8} {time prior : Address} {s t : Cpu}
      (run : Invocation (wake os) c.d j time prior s t) :
      Route c s (c.d.events os.profile j time prior) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os) (t : Cpu) :=
  ∀ x, ¬ c.d.writable x →
    t.mem.read x = c.s.mem.read x

def block (a : Args) : Nat → List Obs
  | 0 => [(a.entry+24,none,none),
          (a.entry+31,none,none),
          (a.entry+34,none,some (a.base,8))]
  | 1 => [(a.entry+44,none,none),
          (a.entry+51,none,none),
          (a.entry+54,none,some (a.base,8))]
  | 2 => [(a.entry+59,none,none),
          (a.entry+66,none,none),
          (a.entry+69,none,some (a.base,8))]
  | 3 => [(a.entry+74,none,none),
          (a.entry+81,none,none),
          (a.entry+84,none,some (a.base,8))]
  | 4 => [(a.entry+89,none,none),
          (a.entry+96,none,none),
          (a.entry+99,none,some (a.base,8))]
  | 5 => [(a.entry+104,none,none),
          (a.entry+111,none,none),
          (a.entry+114,none,some (a.base,8))]
  | 6 => [(a.entry+119,none,none),
          (a.entry+126,none,none),
          (a.entry+129,none,some (a.base,8))]
  | 7 => [(a.entry+144,some (a.node+104,8),none),
          (a.entry+148,none,none),
          (a.entry+155,some (a.conn+2328,8),none),
          (a.entry+162,none,some (a.base+8,8)),
          (a.entry+166,none,none),
          (a.entry+170,none,none),
          (a.entry+173,none,some (a.base,8))]
  | 8 => [(a.entry+0,none,some (a.base+40,8)),
          (a.entry+1,none,some (a.base+32,8)),
          (a.entry+2,none,some (a.base+24,8)),
          (a.entry+4,none,none),
          (a.entry+8,none,none),
          (a.entry+11,none,none),
          (a.entry+14,none,none),
          (a.entry+17,some (a.conn+8,8),none),
          (a.entry+22,none,none)]
  | 9 => [(a.entry+39,none,none)]
  | 10 => [(a.entry+134,some (a.conn+72,8),none),
          (a.entry+142,none,none)]
  | 11 => [(a.entry+178,none,none),
          (a.entry+182,some (a.base+24,8),none),
          (a.entry+184,some (a.base+32,8),none),
          (a.entry+185,some (a.base+40,8),none),
          (a.entry+186,some (a.base+48,8),none)]
  | _ => []

def trace (os : OS) (a : Args) (times : List Word) : List Obs :=
  let call := fun (i : Fin 8) time prior =>
    block a i.val ++ a.events os.profile i time prior
  block a 8 ++ (match times with
    | [now] => call 0 now a.prior ++ block a 9
    | loss::idle::close::ping::prev::ack::rest =>
      let b := WakeAt.deadline loss a.prior
      let c := WakeAt.deadline idle b
      let d := WakeAt.deadline close c
      let e := WakeAt.deadline ping d
      let f := WakeAt.deadline prev e
      call 1 loss a.prior ++ call 2 idle b ++ call 3 close c ++ call 4 ping d ++
        call 5 prev e ++ call 6 ack f ++ block a 10 ++
        (match rest with
         | [hs] => call 7 hs (WakeAt.deadline ack f)
         | _ => [])
    | _ => []) ++ block a 11

def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Call os
  data := Call.d
  initial := Call.s
  advance := fun c => advance c.d
  stop := fun c t => t.rip = c.d.ret
  status := fun t => some t.regs.rax
  read := fun c t => t.mem.readSize .q c.d.wake
  abi := ABI
  frame := Frame
  child := wake os
  trace := trace os
  checked := fun c t es => Route c c.s es t

end Quic.ConnDeadline.X86_64
