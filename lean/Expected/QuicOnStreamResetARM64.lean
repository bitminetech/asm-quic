import Expected.QuicOnStreamResetARM64Services
import Expected.QuicOnStreamResetBaseline
import Expected.QuicLookupARM64
import Models.QuicOnStreamResetARM64

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.ARM64 (header reg)
abbrev OS := Lookup.ARM64.OS
abbrev Child (os : OS) := Lookup.ARM64.Call os .stream
abbrev lookup (os : OS) := Lookup.ARM64.model os .stream

structure Call (os : OS) where
  d : Data os.profile
  s : State
  loans : Loans d
  loaded : Loaded d s.mem.read8
  code : HasImage d.entry s.mem
  lookupImage : Lookup.ARM64.HasImage .stream d.d.b.entry s.mem
  child : Slot.ARM64.HasImage d.d.b.target s.mem
  exec : s.mem.canExec d.d.b.entry 52 = true
  pc : s.pc = d.entry
  live : s.status = .Running
  sp : s.sp = d.base + 48
  event : reg s 0 = d.event
  state : reg s 1 = d.d.b.state
  link : reg s 30 = d.ret
  read : ∀ r ∈ [d.d.b.ram,d.d.b.input,d.stack], ∀ a w, inside r a w →
    s.mem.canRead a w = true
  write : ∀ r ∈ [d.d.b.ram,d.frame], ∀ a w, inside r a w →
    s.mem.canWrite a w = true
  table : s.mem.read64 (d.d.b.table .stream) = d.d.v.table
  count : s.mem.read64 (d.d.b.count .stream) = d.d.v.count
  handle : s.mem.read64 d.d.b.handle = d.d.v.handle
  headers : d.d.v.header = header s.mem d.d.b.state

  resources : Resources d (StreamResetLocal.ARM64.bytes s.mem)
  services : ∀ t : State, (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ v, ¬ d.frame.Contains v → t.mem.read8 v = s.mem.read8 v) →
    ∃ links, StreamResetLocal.ARM64.Services d t links

def observe (s : State) (i : Instr) : Obs := (s.pc,
    match i with
    | .ldr _ .X64 _ _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .ldp .W64 _ _ _ (.Offset r off) => some (s.readReg64 r+off,16)
    | .ldp .W64 _ _ _ (.PostIndex .sp _) => some (s.sp,16)
    | _ => none,
    match i with
    | .str .X64 _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .stp .W64 _ _ (.PreIndex .sp off) => some (s.sp+off,16)
    | _ => none)

abbrev advance := Lookup.ARM64.advance

variable {os : OS}

def access (d : Data p) (r : Region) (a : Address) (w : Nat) :=
  inside r a w ∨ inside d.d.b.result a w

inductive Route (c : Call os) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : c.d.code.Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program c.d.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → access c.d c.d.stack a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → access c.d c.d.frame a w) :
      Route c s [observe s i] ((program c.d.entry).evalInst i s)
  | stream {child : Child os} {es t}
      (same : Lookup.Public c.d.d child.d)
      (linked : c.d.d.l = child.d.l)
      (run : Lookup.Witness (lookup os) child t es) : Route c child.s es t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.writable x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ ∀ x, t.mem.perm x = c.s.mem.perm x

open Quic.HeapFree.Registered (Event)

def station : OS → StreamResetLocal.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def cleanup (c : Call os) (s : State) (es : List Event) (t : State) :=
  let p := c.d.buffers
  StreamResetLocal.ARM64.FullSteps p.entry p.dropEntry (p.receiver os.profile).entry p.heapEntry es s t ∧
    t.pc = p.ret

def Checked (c : Call os) (t : State) (es : Trace) :=
  (Route c c.s es.pre t ∧ es.cleanup = [] ∧ es.post = []) ∨
  ∃ a : StreamResetLocal.ARM64.Invocation (station os), ∃ u,
    Route c c.s es.pre a.initial ∧ a.args = c.d.buffers ∧
    StreamResetLocal.ARM64.Ready a.caller a ∧ StreamResetLocal.ARM64.run a.caller a es.cleanup u ∧
    StreamResetLocal.ARM64.allCalls a.caller a es.cleanup u ∧ Route c u es.post t

def trace (entry base off : Address) (xs : List Obs) (ys : List Event) : Trace :=
  let idle := fun (i : Address) => (entry+i,none,none)
  let head := [(entry,none,some (base,16)),idle 4,(entry+8,none,some (base+32,8)),
    idle 12,idle 16,(entry+20,none,some (base+24,8)),idle 24,idle 28,idle 32] ++ xs ++
    [(entry+36,some (base+16,8),none),idle 40]
  let finish := [(entry+64,some (base,16),none),idle 68]
  if off = 0 then ⟨head ++ finish,ys,[]⟩
  else ⟨head ++ [(entry+44,some (base+24,8),none),idle 48,(entry+52,some (base+32,8),none),
    idle 56,idle 60],ys,finish⟩

noncomputable def model (os : OS) : Model os.profile where
  State := State
  Call := Call os
  data := Call.d
  initial := Call.s
  advance := fun _ => advance
  stop := fun c t => t.pc = c.d.ret
  enter := fun c t => t.pc = c.d.reset.actualEntry
  cleanup := cleanup
  status := fun t => some (reg t 0)
  memory := fun _ t => StreamResetLocal.ARM64.bytes t.mem
  resources := Call.resources
  resetProfile := (station os).profile
  reset := StreamResetLocal.ARM64.registered (station os)
  abi := ABI
  frame := Frame
  child := lookup os
  trace := trace
  checked := Checked

end Quic.OnStreamReset.ARM64
