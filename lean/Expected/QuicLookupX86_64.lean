import Expected.QuicLookupBaseline
import Expected.QuicSlotX86Baseline
import Models.QuicLookupX86_64
import Expected.QuicHeapAllocX86
import Expected.QuicHeapFreeX86

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
abbrev OS := Slot.X86_64.OS

def header (m : Mem) (base off : Address) : Slot.Header :=
  ⟨(m.readSize .d (base+off)).setWidth 32,(m.readSize .d (base+off+4)).setWidth 32⟩

structure Call (os : OS) (k : TableKind) where
  d : Data os.profile k
  s : Cpu
  loaded : Loaded d s.mem.read
  pc : s.rip = d.b.entry
  live : s.ms = none
  sp : s.regs.rsp = d.b.low + 16
  state : s.regs.rdi = d.b.state
  input : s.regs.rsi = d.b.handle
  output : s.regs.rdx = d.b.output
  link : s.mem.readSize .q (d.b.low + 16) = d.b.ret
  table : s.mem.readSize .q (d.b.table k) = d.v.table
  count : s.mem.readSize .q (d.b.count k) = d.v.count
  handle : s.mem.readSize .q d.b.handle = d.v.handle
  headers : d.v.header = header s.mem d.b.state
  direction : s.flags.df = false
  canon : ∀ r ∈ [d.b.ram,d.b.input,d.b.result,d.b.stack os.profile,
    d.b.incoming os.profile d.e,d.b.code os.profile k,d.b.callee os.profile],
    ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.b.ret = true

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret => (s.rip,some (s.regs.rsp,8),none)
  | .call _ => (s.rip,none,some (s.regs.rsp-8,8))
  | .mov .q (.mem ea) _ => (s.rip,none,some (ea.addr s next,8))
  | _ => (s.rip,none,none)

def advance (k : TableKind) (b : Buffers) (s : Cpu) : Option Cpu :=
  if s.ms.isSome then none else
    (if b.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < b.entry.toNat+48 then fetchBody k b.entry s
     else if b.target.toNat ≤ s.rip.toNat ∧ s.rip.toNat < b.target.toNat+45 then
       Slot.X86_64.fetch b.target s
     else none).map fun i => step i s

variable {os : OS} {k : TableKind}

inductive Route (c : Call os k) : Cpu → List Obs → Cpu → Prop where
  | done (s) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : (c.d.b.code os.profile k).Contains s.rip)
      (live : s.ms = none)
      (loaded : fetchBody k c.d.b.entry s = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → inside (c.d.b.stack os.profile) a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → inside (c.d.b.frame os.profile) a w) :
      Route c s [observe s i] (step i s)
  | slot {a : Cpu} {es t}
      (entry : Slot.Registered.Entered (Slot.X86_64.registered os) c.d.ch k c.d.b.size a)
      (ptr : Slot.X86_64.ptrs a = c.d.b.ptrs os.profile k)
      (values : Slot.Registered.Agrees c.d.v (Slot.X86_64.values a))
      (run : Slot.X86_64.Complete c.d.ch.actualEntry a es t)
      (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.1) : Route c a es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os k) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.b.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os k) (t : Cpu) :=
  ∀ x, ¬ c.d.b.result.Contains x → ¬ (c.d.b.frame os.profile).Contains x →
    t.mem.read x = c.s.mem.read x

def trace (b : Buffers) (xs : List Obs) : List Obs :=
  let idle := fun (i : Address) => (b.entry + i,none,none)
  [idle 0,idle 4,idle 7,idle 10,(b.entry+13,none,some (b.low+8,8)),
   idle 21,idle 24,idle 31,(b.entry+38,none,some (b.low,8))] ++ xs ++
   [idle 43,(b.entry+47,some (b.low+16,8),none)]

def model (os : OS) (k : TableKind) : Model os.profile k where
  State := Cpu
  Call := Call os k
  data := Call.d
  initial := Call.s
  advance := fun c => advance k c.d.b
  stop := fun c t => t.rip = c.d.b.ret
  status := fun t => some t.regs.rax
  output := fun c t i => some (t.mem.read (atByte c.d.b.output i))
  abi := ABI
  frame := Frame
  child := Slot.X86_64.registered os
  trace := trace
  checked := fun c t es => Route c c.s es t

end Quic.Lookup.X86_64
