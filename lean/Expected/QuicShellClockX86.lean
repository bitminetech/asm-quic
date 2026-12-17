import Expected.QuicShellTimeX86Engine
import Expected.QuicShellClockNative
import Expected.QuicShellTimeCounter
import Expected.QuicShellNowX86

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open X86

def CoreKeep (s t : Cpu) :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.flags.df = false ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

def ABI (s t : Cpu) :=
  t.ms = none ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
  t.regs.rsp = s.regs.rsp+8 ∧ CoreKeep s t


def profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def binding (p : Key) (index : Nat) := p.api index

structure CounterSetup (r : Routine) (p : Key) (s : Cpu) : Prop where
  loaded : ∃ l : Load .windowsX86, CounterImage .x86 r p l s.mem.read
  binding : ∀ q, s.mem.readSize .q ((p.child r .x86).slot q) = (p.child r .x86).api q
  canonicalReturn : canonical (p.child r .x86).ret = true
  canonicalApi : ∀ q, canonical ((p.child r .x86).api q) = true
  canonicalCode : ∀ v, (p.child r .x86).localCode .x86 v → canonical v = true
  canonicalSlot : ∀ q v, ((p.child r .x86).slotRegion q).Contains v → canonical v = true

structure Loaded (r : Routine) (os : OS) (l : Load (profile os)) (p : Key) (s : Cpu) : Prop where
  geometry : Geometry r (profile os) p
  linked : Linked r l p s.mem.read
  sp : s.regs.rsp = p.sp
  live : s.ms = none
  pc : s.rip = p.entry
  df : s.flags.df = false
  ret : s.mem.readSize .q p.sp = p.ret
  arg : s.regs.rdi = p.arg
  slots : ∀ j (h : j < (image r (profile os)).imports.length),
    let t := (image r (profile os)).imports[j]
    s.mem.readSize .q (t.slot+p.slide) = binding p j ∧ canonical (binding p j) = true
  canonicalReturn : canonical p.ret = true
  canonicalExit : canonical (p.sp+8) = true
  exitRoom : p.sp.toNat+8 < 2^64
  canonicalCode : ∀ v, p.localCode r (profile os) v → canonical v = true
  canonicalData : ∀ v, (p.stack r (profile os)).Contains v ∨ (p.saved (profile os)).Contains v ∨
    p.loader r (profile os) v ∨ (p.buffer r).Contains v → canonical v = true
  counter : os = .windows → CounterSetup r p s
  deadline : r = .wait → s.regs.rsi = p.deadline ∧
    ∀ v, p.untilSlot.Contains v → canonical v = true

def args (os : OS) (s : Cpu) : Clock.Args :=
  if os = .windows then ⟨s.regs.rax,s.regs.rcx,s.regs.rdx,s.regs.r8,s.regs.r9⟩
  else ⟨s.regs.rax,s.regs.rdi,s.regs.rsi,s.regs.rdx,s.regs.rcx⟩

namespace ClockProof

def destination (os : OS) (s : Cpu) (port : Port) :=
  Clock.destination (profile os) port (args os s)

def Ready (os : OS) (p : Key) (s : Cpu) (port : Port) (q : Query) :=
  if port = .counter then
    os = .windows ∧ q = .monotonic ∧
    ∃ l, ShellNow.X86_64.Loaded l (p.child .clock .x86) s
  else
    let a := profile os
    let f := p.frame .clock a
    let dst := destination os s port
    s.ms = none ∧ s.flags.df = false ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.rip+2 = plus p.entry (Clock.resume a q) ∧ s.regs.rsp = f
     else s.regs.rsp = f-8 ∧ s.mem.readSize .q (f-8) = plus p.entry (Clock.resume a q)) ∧
    (os = .windows → inside (p.stack .clock a) f 32) ∧
    dst.Valid ∧ (∀ v, dst.Contains v → canonical v = true) ∧
    Clock.Arguments a p port (args os s) q

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ (p.stack .clock (profile os)).Contains v ∧
    v.toNat < (p.frame .clock (profile os)).toNat + (if os = .windows then 32 else 0)

structure Reply (os : OS) (p : Key) (s : Cpu) (port : Port) (ans : Answer) (t : Cpu) : Prop where
  pc : t.rip = (if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp)
  live : t.ms = none
  sp : t.regs.rsp = (if os = .linux then s.regs.rsp else s.regs.rsp+8)
  keep : CoreKeep s t
  windows : os = .windows → t.regs.rsi = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi ∧
    ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  result : Clock.returned os t.regs.rax ans
  written : Clock.Written os (destination os s port) (t.mem.readSize .q) t.mem.read ans
  outside : ∀ x, ¬ area os p x → ¬ Clock.touched (destination os s port) ans x → t.mem.read x = s.mem.read x

def engine (os : OS) (p : Key) : Engine Cpu where
  pc := fun s => some s.rip
  step := advance .clock (profile os) p
  ready := Ready os p
  reply := fun s port ans t =>
    if port = .counter then CounterRun ShellNow.X86_64.model (p.child .clock .x86) s ans t
    else Reply os p s port ans t

def model (os : OS) : Model .clock (profile os) where
  CPU := Cpu
  engine := engine os
  loaded := Loaded .clock os
  abi := ABI
  status := fun s => some (s.regs.rax)
  wordAt := fun s v => some (s.mem.readSize .q v)
  byteAt := fun s v => some (s.mem.read v)
  frame := fun p s t => ∀ x, ¬ p.changed .clock (profile os) x →
    t.mem.read x = s.mem.read x
  plan := Clock.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end ClockProof
end Quic.ShellTime.X86_64
