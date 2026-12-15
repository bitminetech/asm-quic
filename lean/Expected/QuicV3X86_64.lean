import Expected.QuicV3Baseline
import Expected.QuicLookupX86_64
import Models.QuicV3X86_64

namespace Quic.V3.X86_64
open X86
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.X86_64 (header)
abbrev OS := Lookup.X86_64.OS

structure Call (os : OS) where
  d : Data os.profile
  s : Cpu
  loaded : Loaded d s.mem.read (s.mem.readSize .q)
  pc : s.rip = d.a.entry
  live : s.ms = none
  sp : s.regs.rsp = d.a.sp
  packet : s.regs.rdi = d.a.packet
  bounds : s.regs.rsi = d.a.bounds
  output : s.regs.rdx = d.a.output
  link : s.mem.readSize .q d.a.sp = d.a.ret
  direction : s.flags.df = false
  canon : ∀ r ∈ [d.a.bytes,d.a.header,d.a.result,d.a.stack os.profile,d.a.code os.profile,
      d.a.source os.profile d.e], ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.a.ret = true

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret => (s.rip,some (s.regs.rsp,8),none)
  | .mov .q _ (.mem ea) => (s.rip,some (ea.addr s next,8),none)
  | .mov .q (.mem ea) _ => (s.rip,none,some (ea.addr s next,8))
  | .movx .zero .d .b _ (.mem ea) => (s.rip,some (ea.addr s next,1),none)
  | _ => (s.rip,none,none)

def advance (base : Address) (s : Cpu) : Option Cpu :=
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
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.a.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os) (t : Cpu) :=
  ∀ x, ¬ c.d.a.result.Contains x →
    t.mem.read x = c.s.mem.read x

def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Call os
  data := fun c => c.d
  initial := fun c => c.s
  advance := fun c => advance c.d.a.entry
  stop := fun c t => t.rip = c.d.a.ret
  status := fun t => some t.regs.rax
  read := fun _ t => t.mem.read
  word := fun _ t => t.mem.readSize .q
  abi := ABI
  frame := Frame
  route := Route

end Quic.V3.X86_64
