import Expected.QuicHistoryReserveBaseline
import Models.QuicHistoryReserveARM64
import Expected.QuicHeapAllocARM64
import Expected.QuicHeapFreeARM64

namespace Quic.HistoryReserve.ARM64

open Arm64 Registered
open Quic.Baseline (Region Address)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside)

abbrev reg := HeapAlloc.ARM64.reg
abbrev bytes := HeapAlloc.ARM64.bytes
abbrev OS := HeapAlloc.ARM64.OS
abbrev Site := Fin words.length

def freeOS : OS → HeapFree.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def frame (b : Buffers) : Region := ⟨b.sp-128,128⟩
def fp (b : Buffers) := b.sp-128

structure Permission (b : Buffers) (m : Memory) : Prop where
  caller : HasImage b.entry m
  allocator : HeapAlloc.ARM64.HasImage b.allocator m
  release : HeapFree.ARM64.HasImage b.release m
  ramRead : ∀ a n, inside b.ram a n → m.canRead a n = true
  ramWrite : ∀ a n, inside b.ram a n → m.canWrite a n = true
  input : ∀ a n, inside b.input a n → m.canRead a n = true
  stackRead : ∀ a n, inside (frame b) a n → m.canRead a n = true
  stackWrite : ∀ a n, inside (frame b) a n → m.canWrite a n = true

structure Call (os : OS) where
  d : Data os.profile
  s : State
  data : EntryBytes d s.mem.read8 (bytes s.mem)
  grants : Permission d.b s.mem
  pc : s.pc = d.b.entry
  live : s.status = .Running
  sp : s.sp = d.b.sp
  state : reg s 0 = d.b.state
  input : reg s 1 = d.b.request
  link : reg s 30 = d.b.ret

inductive Event where
  | caller (pc : Address) (op : Option (HeapAlloc.Registered.Access × Address × Nat))
  | allocate (e : HeapAlloc.Registered.Event)
  | release (e : HeapFree.Registered.Event)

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
  | allocate {a : HeapAlloc.ARM64.Invocation} {es t}
      (extent : a.extent = c.d.b.extent)
      (entry : HeapAlloc.ARM64.LoadedEntry c.d.allocLoad a)
      (steps : HeapAlloc.ARM64.Steps c.d.b.allocator es a.initial t)
      (scope : ∀ e ∈ es, HeapAlloc.Registered.permitted
        (HeapAlloc.ARM64.buffers c.d.b.allocator a) HeapAlloc.ARM64.image.length 0 e)
      (done : t.pc = HeapAlloc.Registered.returnPC c.d.allocLoad) :
      Route c a.initial (es.map Event.allocate) t
  | release {a : HeapFree.ARM64.Invocation} {es t}
      (extent : a.extent = c.d.b.extent)
      (entry : HeapFree.ARM64.LoadedEntry c.d.freeLoad a)
      (steps : HeapFree.ARM64.Steps c.d.b.release es a.initial t)
      (scope : ∀ e ∈ es, HeapFree.Registered.permitted
        (HeapFree.ARM64.buffers c.d.b.release a) HeapFree.ARM64.image.length 0 e)
      (done : t.pc = HeapFree.Registered.returnPC c.d.freeLoad) :
      Route c a.initial (es.map Event.release) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def Children : OS → Prop
  | .linux => HeapAlloc.ARM64.LinuxExpected ∧ HeapFree.ARM64.LinuxExpected
  | .macos => HeapAlloc.ARM64.MacosExpected ∧ HeapFree.ARM64.MacosExpected
  | .windows => HeapAlloc.ARM64.WindowsExpected ∧ HeapFree.ARM64.WindowsExpected

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.b.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.b.ram.Contains x → ¬ (frame c.d.b).Contains x →
    t.mem.read8 x = c.s.mem.read8 x) ∧
  (∀ x, t.mem.perm x = c.s.mem.perm x) ∧
  ∀ x w, c.s.mem.canRead x w = true → t.mem.canRead x w = true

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
  children := Children os
  checked := fun c t es => Route c c.s es t

def LinuxExpected := Quic.Baseline.Equal (requirements (model .linux))
def MacosExpected := Quic.Baseline.Equal (requirements (model .macos))
def WindowsExpected := Quic.Baseline.Equal (requirements (model .windows))

end Quic.HistoryReserve.ARM64
