import Expected.QuicOnCloseLayout
import Expected.QuicLookupX86_64
import Models.QuicOnCloseX86_64

namespace Quic.OnClose.X86_64
open X86
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.X86_64 (header)
abbrev OS := Lookup.X86_64.OS
abbrev Child (os : OS) := Lookup.X86_64.Call os .connection
abbrev lookup (os : OS) := Lookup.X86_64.model os .connection

structure Call (os : OS) where
  d : Data os.profile
  s : Cpu
  loans : Loans d
  loaded : Loaded d s.mem.read
  pc : s.rip = d.entry
  live : s.ms = none
  sp : s.regs.rsp = d.base + 24
  event : s.regs.rdi = d.event
  state : s.regs.rsi = d.d.b.state
  link : s.mem.readSize .q (d.base + 24) = d.ret
  values : Projection d (s.mem.readSize .q)
  direction : s.flags.df = false
  canon : ∀ r ∈ [d.d.b.ram,d.input,d.stack] ++ d.texts, ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.ret = true
  table : s.mem.readSize .q (d.d.b.table .connection) = d.d.v.table
  count : s.mem.readSize .q (d.d.b.count .connection) = d.d.v.count
  handle : s.mem.readSize .q d.d.b.handle = d.d.v.handle
  headers : d.d.v.header = header s.mem d.d.b.state

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret | .pop .q _ => (s.rip,some (s.regs.rsp,8),none)
  | .push .q _ | .call _ => (s.rip,none,some (s.regs.rsp-8,8))
  | .mov .q _ (.mem ea) => (s.rip,some (ea.addr s next,8),none)
  | .mov .q (.mem ea) _ => (s.rip,none,some (ea.addr s next,8))
  | .bin .cmp .q (.mem ea) _ => (s.rip,some (ea.addr s next,8),none)
  | .bin .or .q (.mem ea) _ => (s.rip,some (ea.addr s next,8),some (ea.addr s next,8))
  | _ => (s.rip,none,none)

def advance (d : Data p) (s : Cpu) : Option Cpu :=
  if d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < d.entry.toNat+94 then
    if s.ms.isSome then none else (fetchBody d.entry s).map fun i => step i s
  else Lookup.X86_64.advance .connection d.d.b s

variable {os : OS}

def access (d : Data p) (r : Region) (a : Address) (w : Nat) :=
  inside r a w ∨ (d.d.v.answer ≠ 0 ∧ (a = d.flagAddr ∨ a = d.conn+8) ∧ w = 8)

inductive Route (c : Call os) : Cpu → List Obs → Cpu → Prop where
  | done (s) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : c.d.code.Contains s.rip)
      (live : s.ms = none)
      (loaded : fetchBody c.d.entry s = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → access c.d c.d.stack a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → access c.d c.d.frame a w) :
      Route c s [observe s i] (step i s)
  | connection {child : Child os} {es t}
      (same : Lookup.Public c.d.d child.d)
      (linked : c.d.d.l = child.d.l)
      (run : Lookup.Witness (lookup os) child t es) : Route c child.s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os) (t : Cpu) :=
  ∀ x, ¬ c.d.writable x →
    t.mem.read x = c.s.mem.read x

end Quic.OnClose.X86_64
