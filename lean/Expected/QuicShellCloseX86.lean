import Expected.QuicShellCloseX86Engine

namespace Quic.ShellClose.X86_64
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

def binding (p : Key) (index : Nat) :=
  if index = 0 then p.closeAPI else p.cleanupAPI


structure Loaded (os : OS) (l : Load (profile os)) (p : Key) (s : Cpu) : Prop where
  geometry : Geometry (profile os) p
  linked : Linked l p s.mem.read
  sp : s.regs.rsp = p.sp
  live : s.ms = none
  pc : s.rip = p.entry
  df : s.flags.df = false
  ret : s.mem.readSize .q p.sp = p.ret
  ctx : s.regs.rdi = p.ctx
  slots : ∀ j (h : j < (image (profile os)).imports.length),
    let t := (image (profile os)).imports[j]
    s.mem.readSize .q (t.slot+p.slide) = binding p j ∧ canonical (binding p j) = true
  canonicalReturn : canonical p.ret = true
  canonicalExit : canonical (p.sp+8) = true
  exitRoom : p.sp.toNat+8 < 2^64
  canonicalCode : ∀ v, p.localCode (profile os) v → canonical v = true
  canonicalData : ∀ v, (p.stack (profile os)).Contains v ∨ (p.saved (profile os)).Contains v ∨
    p.loader (profile os) v ∨ p.context.Contains v → canonical v = true

def resumeOffset : Request → Nat
  | .close _ => 36
  | .cleanup => 44

def Ready (os : OS) (p : Key) (s : Cpu) (q : Request) :=
  let f := p.frame (profile os)
  s.ms = none ∧ s.flags.df = false ∧ f.toNat % 16 = 0 ∧
  (if os = .linux then s.rip = plus p.entry 36 ∧ s.regs.rax = 3 ∧ s.regs.rsp = f
   else s.regs.rsp = f-8 ∧ s.mem.readSize .q (f-8) = plus p.entry (resumeOffset q)) ∧
  (os = .windows → inside (p.stack (profile os)) f 32) ∧
  match q with
  | .close fd =>
    if os = .windows then s.regs.rcx = fd ∧ fd ≠ -1 else s.regs.rdi = fd ∧ fd.toNat < 2^31
  | .cleanup => os = .windows

def area (os : OS) (p : Key) (v : Address) :=
  os ≠ .linux ∧ (p.stack (profile os)).Contains v ∧
    v.toNat < (p.frame (profile os)).toNat + (if os = .windows then 32 else 0)

structure Reply (os : OS) (p : Key) (s : Cpu) (v : Word) (t : Cpu) : Prop where
  pc : t.rip = (if os = .linux then s.rip+2 else s.mem.readSize .q s.regs.rsp)
  live : t.ms = none
  sp : t.regs.rsp = (if os = .linux then s.regs.rsp else s.regs.rsp+8)
  keep : CoreKeep s t
  windows : os = .windows → t.regs.rsi = s.regs.rsi ∧ t.regs.rdi = s.regs.rdi ∧
    ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  result : t.regs.rax = v
  outside : ∀ x, ¬ area os p x → t.mem.read x = s.mem.read x

def engine (os : OS) (p : Key) : Engine Cpu where
  pc := fun s => some s.rip
  step := advance (profile os) p
  ready := Ready os p
  reply := fun s _ v t => Reply os p s v t

def model (os : OS) : Model (profile os) where
  CPU := Cpu
  engine := engine os
  loaded := Loaded os
  abi := ABI
  status := fun s => some (s.regs.rax)
  wordAt := fun p s off => some (s.mem.readSize .q (plus p.ctx off))
  frame := fun p n s t => ∀ x, ¬ p.changed (profile os) n x →
    t.mem.read x = s.mem.read x
  plan := plan (profile os)

def LinuxExpected := Equal (model .linux).requirements
def MacosExpected := Equal (model .macos).requirements
def WindowsExpected := Equal (model .windows).requirements

end Quic.ShellClose.X86_64
