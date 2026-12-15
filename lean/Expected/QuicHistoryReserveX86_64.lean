import Expected.QuicHistoryReserveBaseline
import Models.QuicHistoryReserveX86_64
import Expected.QuicHeapAllocX86
import Expected.QuicHeapFreeX86

namespace Quic.HistoryReserve.X86_64

open X86 Registered
open Quic.Baseline (Region Address)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside)

abbrev bytes := HeapAlloc.X86_64.bytes
abbrev OS := HeapAlloc.X86_64.OS
abbrev Site := Fin encodings.length

def freeOS : OS → HeapFree.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def frame (b : Buffers) : Region := ⟨b.sp-128,128⟩
def stack (b : Buffers) : Region := ⟨b.sp-128,136⟩
def fp (b : Buffers) := b.sp-120

structure Code (b : Buffers) (m : Mem) : Prop where
  caller : Image b.entry m
  allocator : HeapAlloc.X86_64.HasImage b.allocator m
  release : HeapFree.X86_64.HasImage b.release m

structure Call (os : OS) where
  d : Data os.profile
  s : Cpu
  data : EntryBytes d s.mem.read (bytes s.mem)
  code : Code d.b s.mem
  pc : s.rip = d.b.entry
  live : s.ms = none
  sp : s.regs.rsp = d.b.sp
  state : s.regs.rdi = d.b.state
  input : s.regs.rsi = d.b.request
  link : s.mem.readSize .q d.b.sp = d.b.ret
  direction : s.flags.df = false
  canonicalAddress : ∀ r ∈ [d.b.ram,d.b.input,stack d.b,d.b.entryText os.profile] ++
    d.b.images os.profile, ∀ v, r.Contains v → canonical v = true
  canonicalReturn : canonical d.b.ret = true

inductive Event where
  | caller (op : Access)
  | allocate (e : HeapAlloc.Registered.Event)
  | release (e : HeapFree.Registered.Event)

def Safe (b : Buffers) (op : Access) :=
  (∀ r ∈ op.2.2.1, inside b.ram r.1 r.2 ∨ inside b.input r.1 r.2 ∨ inside (stack b) r.1 r.2) ∧
  (∀ w ∈ op.2.2.2, inside b.ram w.1 w.2 ∨ inside (frame b) w.1 w.2)

def member (base : Val) (size : Nat) (x : Val) : Bool :=
  decide (base.toNat ≤ x.toNat ∧ x.toNat < base.toNat+size)

def advance (b : Buffers) (s : Cpu) : Option Cpu :=
  if s.ms.isSome then none else
    (if member b.entry 468 s.rip then fetchBody b.entry s
     else if member b.allocator 226 s.rip then HeapAlloc.X86_64.fetch b.allocator s
     else if member b.release 208 s.rip then HeapFree.X86_64.fetch b.release s
     else none).map fun i => step i s

variable {os : OS}

inductive Route (c : Call os) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Route c s [] s
  | one {s : Cpu} {i : Instr}
      (pc : member c.d.b.entry 468 s.rip = true) (live : s.ms = none)
      (loaded : fetchBody c.d.b.entry s = some i)
      (scope : Safe c.d.b (observe s i)) :
      Route c s [.caller (observe s i)] (step i s)
  | allocate {a : HeapAlloc.X86_64.Invocation} {es t}
      (extent : a.extent = c.d.b.extent)
      (entry : HeapAlloc.X86_64.LoadedEntry c.d.allocLoad a)
      (steps : HeapAlloc.X86_64.Steps c.d.b.allocator es a.initial t)
      (scope : ∀ e ∈ es, HeapAlloc.Registered.permitted
        (HeapAlloc.X86_64.buffers c.d.b.allocator a) HeapAlloc.X86_64.image.length 8 e)
      (done : t.rip = HeapAlloc.Registered.returnPC c.d.allocLoad) :
      Route c a.initial (es.map Event.allocate) t
  | release {a : HeapFree.X86_64.Invocation} {es t}
      (extent : a.extent = c.d.b.extent)
      (entry : HeapFree.X86_64.LoadedEntry c.d.freeLoad a)
      (steps : HeapFree.X86_64.Steps c.d.b.release es a.initial t)
      (scope : ∀ e ∈ es, HeapFree.Registered.permitted
        (HeapFree.X86_64.buffers c.d.b.release a) HeapFree.X86_64.image.length 8 e)
      (done : t.rip = HeapFree.Registered.returnPC c.d.freeLoad) :
      Route c a.initial (es.map Event.release) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def Children : OS → Prop
  | .linux => HeapAlloc.X86_64.LinuxExpected ∧ HeapFree.X86_64.LinuxExpected
  | .macos => HeapAlloc.X86_64.MacosExpected ∧ HeapFree.X86_64.MacosExpected
  | .windows => HeapAlloc.X86_64.WindowsExpected ∧ HeapFree.X86_64.WindowsExpected

def ABI (c : Call os) (t : Cpu) :=
  t.ms = none ∧ t.rip = c.d.b.ret ∧ t.regs.rsp = c.s.regs.rsp + 8 ∧
  HeapFree.X86_64.ambient t = HeapFree.X86_64.ambient c.s ∧
  ∀ r, HeapAlloc.X86_64.preserved r → t.regs.get r = c.s.regs.get r

def Frame (c : Call os) (t : Cpu) :=
  ∀ x, ¬ c.d.b.ram.Contains x → ¬ (frame c.d.b).Contains x →
    t.mem.read x = c.s.mem.read x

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
  children := Children os
  checked := fun c t es => Route c c.s es t

def LinuxExpected := Quic.Baseline.Equal (requirements (model .linux))
def MacosExpected := Quic.Baseline.Equal (requirements (model .macos))
def WindowsExpected := Quic.Baseline.Equal (requirements (model .windows))

end Quic.HistoryReserve.X86_64
