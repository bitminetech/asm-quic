import Requirements.QuicCheckAddrX86_64Equal
import Expected.QuicCheckEventBaseline
import Expected.QuicLookupX86_64
import Models.QuicCheckEventX86_64

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.X86_64 (header)
abbrev OS := CheckAddr.X86_64.OS

structure Call (os : OS) where
  d : Data os.profile
  s : Cpu
  loaded : Loaded d s.mem.read (s.mem.readSize .q)
  pc : s.rip = d.a.entry
  live : s.ms = none
  sp : s.regs.rsp = d.a.sp
  event : s.regs.rdi = d.a.event
  room : s.regs.rsi = d.a.room
  output : s.regs.rdx = d.a.output
  link : s.mem.readSize .q d.a.sp = d.a.ret
  direction : s.flags.df = false
  canon : ∀ r ∈ [d.a.bytes,d.a.header,d.a.result,d.a.stack os.profile,d.a.code os.profile,
      d.a.callee os.profile,
      d.a.source os.profile d.e], ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.a.ret = true

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret => (s.rip,some (s.regs.rsp,8),none)
  | .mov .q _ (.mem ea) => (s.rip,some (ea.addr s next,8),none)
  | .mov .q (.mem ea) _ => (s.rip,none,some (ea.addr s next,8))
  | .call _ => (s.rip,none,some (s.regs.rsp-8,8))
  | _ => (s.rip,none,none)

def advance (base : Address) (s : Cpu) : Option Cpu :=
  if s.rip = base - 48 then CheckAddr.X86_64.runFetched (base-48) s 11 else
  if s.ms.isSome then none else (fetchBody base s).map fun i => step i s

variable {os : OS}

inductive Route (c : Call os) : Cpu → List Obs → Cpu → Prop where
  | done (s) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : (c.d.a.code os.profile).Contains s.rip)
      (live : s.ms = none)
      (loaded : fetchBody c.d.a.entry s = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → CanRead os.profile c.d.a a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → CanWrite c.d.a a w) :
      Route c s [observe s i] (step i s)
  | nested {s t : Cpu} {l : Quic.Put24.Contract.Load os.profile} {es : List Obs}
      (site : l = c.d.datagram.nested ∨ l = c.d.dial.nested)
      (entry : Quic.CheckAddr.X86_64.Entry os l s)
      (rd : entry.readable = c.d.loan.readable)
      (wr : entry.writable = c.d.loan.exclusive)
      (ex : entry.executable = c.d.loan.executable)
      (steps : (Quic.CheckAddr.X86_64.registered os).fetched l s es t)
      (inside : ∀ e ∈ es, (c.d.a.callee os.profile).Contains e.1) :
      Route c s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.a.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os) (t : Cpu) :=
  ∀ x, ¬ c.d.a.result.Contains x → ¬ c.d.a.frame.Contains x →
    t.mem.read x = c.s.mem.read x

def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Call os
  data := fun c => c.d
  initial := fun c => c.s
  advance := fun c => advance c.d.a.entry
  stop := fun c t => t.rip = c.d.a.ret
  status := fun t => some t.regs.rax
  word := fun _ t => t.mem.readSize .q
  abi := ABI
  frame := Frame
  route := Route

end Quic.CheckEvent.X86_64
