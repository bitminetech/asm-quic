import Expected.QuicShellUDPX86Engine
import Expected.QuicShellSendNative
import Expected.QuicShellSockaddrX86_64Baseline

namespace Quic.ShellUDP.X86_64
open Quic.ShellSockaddr (OS)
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


abbrev profile := Quic.ShellSockaddr.X86_64.profile

def binding (p : Key) (index : Nat) := p.api index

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
  list : s.regs.rsi = p.list
  listCanonical : ∀ v, p.part.Contains v → canonical v = true
  child : Send.Child (profile os) p (Quic.ShellSockaddr.X86_64.bytes os).length
  adapter : Quic.ShellSockaddr.X86_64.image os ((image .send (profile os)).adapter + p.slide) s.mem =
    Quic.ShellSockaddr.X86_64.bytes os
  adapterCanonical : ∀ v, (Send.childText (profile os) p (Quic.ShellSockaddr.X86_64.bytes os).length).Contains v →
    canonical v = true

def args (os : OS) (s : Cpu) : Send.Args :=
  if os = .windows then
    ⟨s.regs.rax,s.regs.rcx,s.regs.rdx,s.regs.r8,s.regs.r9,
      s.mem.readSize .q (s.regs.rsp+40),s.mem.readSize .q (s.regs.rsp+48)⟩
  else
    ⟨s.regs.rax,s.regs.rdi,s.regs.rsi,s.regs.rdx,
      if os = .linux then s.regs.r10 else s.regs.rcx,s.regs.r8,s.regs.r9⟩

namespace SendProof

def Admitted (os : OS) (p : Key) (s : Cpu) : Query → Prop
  | .encode off family =>
    Quic.ShellSockaddr.X86_64.buffers s = Send.buffers (profile os) p off ∧
    ∃ l, Send.Binding l p ∧ Quic.ShellSockaddr.X86_64.Admitted os l ⟨s,family⟩
  | _ => False

def ChildRun (os : OS) (p : Key) (s : Cpu) (q : Query) (t : Cpu) :=
  match q with
  | .encode _ family => ∃ l es, Send.Binding l p ∧
      (Quic.ShellSockaddr.X86_64.registered os).Complete l ⟨s,family⟩ es t
  | _ => False

def Ready (os : OS) (p : Key) (s : Cpu) (port : Port) (q : Query) :=
  if port = .adapter then Admitted os p s q
  else
    let a := profile os
    let f := p.frame .send a
    s.ms = none ∧ s.flags.df = false ∧ f.toNat % 16 = 0 ∧
    (if os = .linux then s.rip+2 = plus p.entry (Send.resume a) ∧ s.regs.rsp = f
     else s.regs.rsp = f-8 ∧ s.mem.readSize .q (f-8) = plus p.entry (Send.resume a)) ∧
    (os = .windows → inside (p.stack .send a) f 48) ∧
    Send.Arguments a p port (args os s) s.mem.read q

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ (p.stack .send (profile os)).Contains v ∧
    v.toNat < (p.frame .send (profile os)).toNat + (if os = .windows then 48 else 0)

structure Reply (os : OS) (p : Key) (s : Cpu) (t : Cpu) : Prop where
  pc : t.rip = (if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp)
  live : t.ms = none
  sp : t.regs.rsp = (if os = .linux then s.regs.rsp else s.regs.rsp+8)
  keep : CoreKeep s t
  windows : os = .windows → t.regs.rsi = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi ∧
    ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  outside : ∀ x, ¬ area os p x → t.mem.read x = s.mem.read x

def engine (os : OS) (p : Key) : Engine Cpu where
  pc := fun s => some s.rip
  step := advance .send (profile os) p
  ready := Ready os p
  reply := fun s port q t =>
    if port = .adapter then ChildRun os p s q t else Reply os p s t

def model (os : OS) : Send.Model (profile os) where
  CPU := Cpu
  engine := engine os
  loaded := Loaded .send os
  abi := ABI
  status := fun s => some (s.regs.rax)
  reader := fun s => ⟨fun v => some (s.mem.readSize .q v),s.mem.read⟩
  frame := fun p s t => ∀ x, ¬ p.changed .send (profile os) x →
    t.mem.read x = s.mem.read x
  plan := Send.plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end SendProof
end Quic.ShellUDP.X86_64
