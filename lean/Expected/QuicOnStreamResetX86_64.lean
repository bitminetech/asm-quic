import Expected.QuicOnStreamResetX86_64Services
import Expected.QuicOnStreamResetBaseline
import Expected.QuicLookupX86_64
import Models.QuicOnStreamResetX86_64

namespace Quic.OnStreamReset.X86_64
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
  direction : s.flags.df = false
  canon : ∀ r ∈ [d.d.b.ram,d.input,d.stack] ++ d.texts, ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.ret = true
  table : s.mem.readSize .q (d.d.b.table .stream) = d.d.v.table
  count : s.mem.readSize .q (d.d.b.count .stream) = d.d.v.count
  handle : s.mem.readSize .q d.d.b.handle = d.d.v.handle
  headers : d.d.v.header = header s.mem d.d.b.state

  resources : Resources d (StreamResetLocal.X86_64.bytes s.mem)
  services : ∀ t : Cpu, (∀ v, ¬ d.frame.Contains v → t.mem.read v = s.mem.read v) →
    ∃ links, StreamResetLocal.X86_64.Services d t links

def observe (s : Cpu) (i : Instr) : Obs :=
  let next := addr s.rip i.len
  match i.op with
  | .ret | .pop .q _ => (s.rip,some (s.regs.rsp,8),none)
  | .push .q _ | .call _ => (s.rip,none,some (s.regs.rsp-8,8))
  | .mov .q _ (.mem ea) => (s.rip,some (ea.addr s next,8),none)
  | .mov .q (.mem ea) _ => (s.rip,none,some (ea.addr s next,8))
  | _ => (s.rip,none,none)

def advance (d : Data p) (s : Cpu) : Option Cpu :=
  if d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < d.entry.toNat+63 then
    if s.ms.isSome then none else (fetchBody d.entry s).map fun i => step i s
  else Lookup.X86_64.advance .stream d.d.b s

variable {os : OS}

def access (d : Data p) (r : Region) (a : Address) (w : Nat) :=
  inside r a w ∨ inside d.d.b.result a w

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

open Quic.HeapFree.Registered (Event)

def station : OS → StreamResetLocal.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def cleanup (c : Call os) (s : Cpu) (es : List Event) (t : Cpu) :=
  let p := c.d.buffers
  StreamResetLocal.X86_64.FullSteps p.entry p.dropEntry (p.receiver os.profile).entry p.heapEntry es s t ∧
    t.rip = p.ret

def Checked (c : Call os) (t : Cpu) (es : Trace) :=
  (Route c c.s es.pre t ∧ es.cleanup = [] ∧ es.post = []) ∨
  ∃ a : StreamResetLocal.X86_64.Invocation (station os), ∃ u,
    Route c c.s es.pre a.initial ∧ a.args = c.d.buffers ∧
    StreamResetLocal.X86_64.Ready a.caller a ∧ StreamResetLocal.X86_64.run a.caller a es.cleanup u ∧
    StreamResetLocal.X86_64.allCalls a.caller a es.cleanup u ∧ Route c u es.post t

def trace (entry base off : Address) (xs : List Obs) (ys : List Event) : Trace :=
  let idle := fun (i : Address) => (entry+i,none,none)
  let head := [(entry,none,some (base+16,8)),idle 1,(entry+5,none,some (base+8,8)),
    idle 10,idle 13,idle 17,idle 20,(entry+23,none,some (base-8,8))] ++ xs ++
    [(entry+28,some (base,8),none),idle 32,idle 35]
  let finish := [idle 57,(entry+61,some (base+16,8),none),(entry+62,some (base+24,8),none)]
  if off = 0 then ⟨head ++ finish,ys,[]⟩
  else ⟨head ++ [idle 37,idle 40,(entry+43,some (base+8,8),none),idle 48,
    (entry+52,none,some (base-8,8))],ys,finish⟩

noncomputable def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Call os
  data := Call.d
  initial := Call.s
  advance := fun c => advance c.d
  stop := fun c t => t.rip = c.d.ret
  enter := fun c t => t.rip = c.d.reset.actualEntry
  cleanup := cleanup
  status := fun t => some t.regs.rax
  memory := fun _ t => StreamResetLocal.X86_64.bytes t.mem
  resources := Call.resources
  resetProfile := (station os).profile
  reset := StreamResetLocal.X86_64.registered (station os)
  abi := ABI
  frame := Frame
  child := lookup os
  trace := trace
  checked := Checked

end Quic.OnStreamReset.X86_64
