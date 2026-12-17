import Expected.QuicShellClockARM64
import Expected.QuicShellWaitNative

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Arm64

def args (s : State) : Wait.Args := ⟨reg s 8,reg s 0,reg s 1,reg s 2,reg s 3,reg s 4⟩


def array (os : OS) (s : State) (port : Port) :=
  Wait.array (profile os) port (args s)

def interval (os : OS) (s : State) := Wait.interval (profile os) (args s)

def Ready (os : OS) (p : Key) (s : State) (port : Port) (q : Query) :=
  if port = .counter then
    os = .windows ∧ q = .monotonic ∧
    ∃ l, ShellNow.ARM64.Loaded l (p.child .wait .arm) s
  else
    let a := profile os
    let f := p.frame .wait a
    s.status = .Running ∧ s.sp = f ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.pc+4 = plus p.entry (Wait.resume a q)
     else reg s 30 = plus p.entry (Wait.resume a q)) ∧
    (∀ dst ∈ [array os s port,interval os s], dst.size ≠ 0 →
      dst.Valid ∧ s.mem.canWrite dst.base dst.size = true ∧ s.mem.canRead dst.base dst.size = true) ∧
    Wait.Arguments a p port (args s) s.mem.read64 s.mem.read32 q

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ ((p.stack .wait (profile os)).Contains v ∧ v.toNat < (p.frame .wait (profile os)).toNat)

structure Reply (os : OS) (p : Key) (s : State) (port : Port) (ans : Answer) (t : State) : Prop where
  pc : t.pc = (if os = .linux then s.pc+4 else reg s 30)
  live : t.status = .Running
  sp : t.sp = s.sp
  keep : Preserved s t
  result : Wait.returned os (reg t 0) ans
  written : Wait.Written (args s) (t.mem.read64) ans
  outside : ∀ x, ¬ area os p x → ¬ Wait.touched (profile os) port (args s) x → t.mem.read8 x = s.mem.read8 x
  perm : t.mem.perm = s.mem.perm
  readable : ∀ x n, s.mem.canRead x n = true → t.mem.canRead x n = true

def engine (os : OS) (p : Key) : Engine State where
  pc := fun s => some s.pc
  step := advance .wait (profile os) p
  ready := Ready os p
  reply := fun s port ans t =>
    if port = .counter then CounterRun ShellNow.ARM64.model (p.child .wait .arm) s ans t
    else Reply os p s port ans t

def model (os : OS) : Model .wait (profile os) where
  CPU := State
  engine := engine os
  loaded := Loaded .wait os
  abi := ABI
  status := fun s => some (reg s 0)
  wordAt := fun s v => some (s.mem.read64 v)
  byteAt := fun s v => some (s.mem.read8 v)
  frame := fun p s t => ∀ x, ¬ p.changed .wait (profile os) x →
    t.mem.read8 x = s.mem.read8 x
  plan := Wait.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end Quic.ShellTime.ARM64.WaitProof
