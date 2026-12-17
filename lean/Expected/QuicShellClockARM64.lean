import Expected.QuicShellTimeARM64Engine
import Expected.QuicShellClockNative
import Expected.QuicShellTimeCounter
import Expected.QuicShellNowARM64

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Arm64

def Preserved (s t : State) :=
  (∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → reg t j = reg s j) ∧
  (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)) ∧
  t.tpidrEl0 = s.tpidrEl0

def ABI (s t : State) :=
  t.status = .Running ∧ t.pc = reg s 30 ∧ t.sp = s.sp ∧ t.mem.perm = s.mem.perm ∧ Preserved s t

def Executable (m : Memory) (base : Address) (bs : List UInt8) :=
  ∀ i : Fin (words bs).length, let pc := plus base (4*i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words bs)[i.val]


def profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def binding (p : Key) (index : Nat) := p.api index

structure CounterSetup (r : Routine) (p : Key) (s : State) : Prop where
  loaded : ∃ l : Load .windowsArm, CounterImage .arm r p l s.mem.read8
  binding : ∀ q, s.mem.read64 ((p.child r .arm).slot q) = (p.child r .arm).api q
  retAligned : (p.child r .arm).ret.toNat % 4 = 0
  apiAligned : ∀ q, ((p.child r .arm).api q).toNat % 4 = 0
  program : Executable s.mem (p.child r .arm).entry (ShellNow.image .arm).code
  stub : ∀ q, Executable s.mem ((p.child r .arm).stub q) ((ShellNow.image .arm).native q).stub
  slot : ∀ q, s.mem.canRead ((p.child r .arm).slot q) 8 = true

structure Loaded (r : Routine) (os : OS) (l : Load (profile os)) (p : Key) (s : State) : Prop where
  geometry : Geometry r (profile os) p
  linked : Linked r l p s.mem.read8
  sp : s.sp = p.sp
  live : s.status = .Running
  pc : s.pc = p.entry
  ret : reg s 30 = p.ret
  retAligned : p.ret.toNat % 4 = 0
  arg : reg s 0 = p.arg
  program : Executable s.mem p.entry (image r (profile os)).code
  stubs : ∀ t ∈ (image r (profile os)).imports, Executable s.mem (t.thunk+p.slide) t.code
  slots : ∀ j (h : j < (image r (profile os)).imports.length),
    let t := (image r (profile os)).imports[j]
    s.mem.canRead (t.slot+p.slide) 8 = true ∧
    s.mem.read64 (t.slot+p.slide) = binding p j ∧ (binding p j).toNat % 4 = 0
  contextRead : ∀ v n, inside (p.buffer r) v n → s.mem.canRead v n = true
  contextWrite : r = .clock → ∀ v n, inside (p.buffer r) v n → s.mem.canWrite v n = true
  stackRead : ∀ v n, inside (p.stack r (profile os)) v n → s.mem.canRead v n = true
  stackWrite : ∀ v n, inside (p.stack r (profile os)) v n → s.mem.canWrite v n = true
  counter : os = .windows → CounterSetup r p s
  deadline : r = .wait → reg s 1 = p.deadline ∧ s.mem.canRead p.deadline 8 = true

def args (s : State) : Clock.Args := ⟨reg s 8,reg s 0,reg s 1,reg s 2,reg s 3⟩

namespace ClockProof

def destination (os : OS) (s : State) (port : Port) :=
  Clock.destination (profile os) port (args s)

def Ready (os : OS) (p : Key) (s : State) (port : Port) (q : Query) :=
  if port = .counter then
    os = .windows ∧ q = .monotonic ∧
    ∃ l, ShellNow.ARM64.Loaded l (p.child .clock .arm) s
  else
    let a := profile os
    let f := p.frame .clock a
    let dst := destination os s port
    s.status = .Running ∧ s.sp = f ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.pc+4 = plus p.entry (Clock.resume a q)
     else reg s 30 = plus p.entry (Clock.resume a q)) ∧
    (dst.size ≠ 0 → dst.Valid ∧ s.mem.canWrite dst.base dst.size = true) ∧
    Clock.Arguments a p port (args s) q

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ ((p.stack .clock (profile os)).Contains v ∧ v.toNat < (p.frame .clock (profile os)).toNat)

structure Reply (os : OS) (p : Key) (s : State) (port : Port) (ans : Answer) (t : State) : Prop where
  pc : t.pc = (if os = .linux then s.pc+4 else reg s 30)
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  result : Clock.returned os (reg t 0) ans
  written : Clock.Written os (destination os s port) (t.mem.read64) t.mem.read8 ans
  outside : ∀ x, ¬ area os p x → ¬ Clock.touched (destination os s port) ans x → t.mem.read8 x = s.mem.read8 x
  perm : t.mem.perm = s.mem.perm
  readable : ∀ x n, s.mem.canRead x n = true → t.mem.canRead x n = true

def engine (os : OS) (p : Key) : Engine State where
  pc := fun s => some s.pc
  step := advance .clock (profile os) p
  ready := Ready os p
  reply := fun s port ans t =>
    if port = .counter then CounterRun ShellNow.ARM64.model (p.child .clock .arm) s ans t
    else Reply os p s port ans t

def model (os : OS) : Model .clock (profile os) where
  CPU := State
  engine := engine os
  loaded := Loaded .clock os
  abi := ABI
  status := fun s => some (reg s 0)
  wordAt := fun s v => some (s.mem.read64 v)
  byteAt := fun s v => some (s.mem.read8 v)
  frame := fun p s t => ∀ x, ¬ p.changed .clock (profile os) x →
    t.mem.read8 x = s.mem.read8 x
  plan := Clock.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end ClockProof
end Quic.ShellTime.ARM64
