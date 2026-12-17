import Expected.QuicShellClockX86
import Expected.QuicShellWaitNative

namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open X86

def args (os : OS) (s : Cpu) : Wait.Args :=
  if os = .windows then ⟨s.regs.rax,s.regs.rcx,s.regs.rdx,s.regs.r8,s.regs.r9,0⟩
  else ⟨s.regs.rax,s.regs.rdi,s.regs.rsi,s.regs.rdx,s.regs.r10,s.regs.r8⟩


def array (os : OS) (s : Cpu) (port : Port) :=
  Wait.array (profile os) port (args os s)

def interval (os : OS) (s : Cpu) := Wait.interval (profile os) (args os s)

def Ready (os : OS) (p : Key) (s : Cpu) (port : Port) (q : Query) :=
  if port = .counter then
    os = .windows ∧ q = .monotonic ∧
    ∃ l, ShellNow.X86_64.Loaded l (p.child .wait .x86) s
  else
    let a := profile os
    let f := p.frame .wait a
    s.ms = none ∧ s.flags.df = false ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.rip+2 = plus p.entry (Wait.resume a q) ∧ s.regs.rsp = f
     else s.regs.rsp = f-8 ∧ s.mem.readSize .q (f-8) = plus p.entry (Wait.resume a q)) ∧
    (os = .windows → inside (p.stack .wait a) f 32) ∧
    (∀ dst ∈ [array os s port,interval os s], dst.Valid ∧
      ∀ v, dst.Contains v → canonical v = true) ∧
    Wait.Arguments a p port (args os s) (s.mem.readSize .q) (fun v => (s.mem.readSize .d v).setWidth 32) q

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ (p.stack .wait (profile os)).Contains v ∧
    v.toNat < (p.frame .wait (profile os)).toNat + (if os = .windows then 32 else 0)

structure Reply (os : OS) (p : Key) (s : Cpu) (port : Port) (ans : Answer) (t : Cpu) : Prop where
  pc : t.rip = (if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp)
  live : t.ms = none
  sp : t.regs.rsp = (if os = .linux then s.regs.rsp else s.regs.rsp+8)
  keep : CoreKeep s t
  windows : os = .windows → t.regs.rsi = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi ∧
    ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  result : Wait.returned os t.regs.rax ans
  written : Wait.Written (args os s) (t.mem.readSize .q) ans
  outside : ∀ x, ¬ area os p x → ¬ Wait.touched (profile os) port (args os s) x → t.mem.read x = s.mem.read x

def engine (os : OS) (p : Key) : Engine Cpu where
  pc := fun s => some s.rip
  step := advance .wait (profile os) p
  ready := Ready os p
  reply := fun s port ans t =>
    if port = .counter then CounterRun ShellNow.X86_64.model (p.child .wait .x86) s ans t
    else Reply os p s port ans t

def model (os : OS) : Model .wait (profile os) where
  CPU := Cpu
  engine := engine os
  loaded := Loaded .wait os
  abi := ABI
  status := fun s => some (s.regs.rax)
  wordAt := fun s v => some (s.mem.readSize .q v)
  byteAt := fun s v => some (s.mem.read v)
  frame := fun p s t => ∀ x, ¬ p.changed .wait (profile os) x →
    t.mem.read x = s.mem.read x
  plan := Wait.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end Quic.ShellTime.X86_64.WaitProof
