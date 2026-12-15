import Expected.QuicStreamCloseBaseline
import Expected.QuicLookupX86_64
import Models.QuicStreamCloseX86_64

namespace Quic.StreamClose.X86_64
open X86
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.X86_64 (header)
abbrev OS := Lookup.X86_64.OS
abbrev Child (os : OS) := Lookup.X86_64.Call os .stream
abbrev lookup (os : OS) := Lookup.X86_64.model os .stream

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
  flags : d.flags = fun off => s.mem.readSize .q (d.d.b.state + off + 48)
  direction : s.flags.df = false
  canon : ∀ r ∈ [d.d.b.ram,d.input,d.stack] ++ d.texts, ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.ret = true
  table : s.mem.readSize .q (d.d.b.table .stream) = d.d.v.table
  count : s.mem.readSize .q (d.d.b.count .stream) = d.d.v.count
  handle : s.mem.readSize .q d.d.b.handle = d.d.v.handle
  headers : d.d.v.header = header s.mem d.d.b.state

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret | .pop .q _ => (s.rip,some (s.regs.rsp,8),none)
  | .push .q _ | .call _ => (s.rip,none,some (s.regs.rsp-8,8))
  | .mov .q _ (.mem ea) => (s.rip,some (ea.addr s next,8),none)
  | .bin .or .q (.mem ea) _ => (s.rip,some (ea.addr s next,8),some (ea.addr s next,8))
  | _ => (s.rip,none,none)

def advance (d : Data p) (s : Cpu) : Option Cpu :=
  if d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < d.entry.toNat+44 then
    if s.ms.isSome then none else (fetchBody d.entry s).map fun i => step i s
  else Lookup.X86_64.advance .stream d.d.b s

variable {os : OS}

def access (d : Data p) (r : Region) (a : Address) (w : Nat) :=
  inside r a w ∨ (d.d.v.answer ≠ 0 ∧ a = d.flagAddr ∧ w = 8)

inductive Route (c : Call os) : Cpu → List Obs → Cpu → Prop where
  | done (s) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : c.d.code.Contains s.rip)
      (live : s.ms = none)
      (loaded : fetchBody c.d.entry s = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → access c.d c.d.stack a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → access c.d c.d.frame a w) :
      Route c s [observe s i] (step i s)
  | stream {child : Child os} {es t}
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

def trace (entry base state off : Address) (xs : List Obs) : List Obs :=
  let idle := fun (i : Address) => (entry+i,none,none)
  let flags := state + off + 48
  [(entry,none,some (base+16,8)),idle 1,idle 5,idle 8,idle 12,idle 15,
    (entry+18,none,some (base-8,8))] ++ xs ++ [(entry+23,some (base,8),none),idle 27,idle 30] ++
    (if off = 0 then [] else [(entry+32,some (flags,8),some (flags,8))]) ++
    [idle 38,(entry+42,some (base+16,8),none),(entry+43,some (base+24,8),none)]

def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Call os
  data := Call.d
  initial := Call.s
  advance := fun c => advance c.d
  stop := fun c t => t.rip = c.d.ret
  status := fun t => some t.regs.rax
  read := fun _ t a => some (t.mem.read a)
  abi := ABI
  frame := Frame
  child := lookup os
  trace := trace
  checked := fun c t es => Route c c.s es t

end Quic.StreamClose.X86_64
