import Expected.QuicShellFcntlX86Engine

namespace Quic.ShellFcntl.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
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

structure Loaded (l : Load .macosX86) (p : Key) (s : Cpu) : Prop where
  geometry : Geometry .x86 p
  linked : Linked (a := .x86) l p s.mem.read
  sp : s.regs.rsp = p.sp
  live : s.ms = none
  pc : s.rip = p.entry
  df : s.flags.df = false
  ret : s.mem.readSize .q p.sp = p.ret
  binding : s.mem.readSize .q p.slot = p.api
  canonicalReturn : canonical p.ret = true
  canonicalApi : canonical p.api = true
  canonicalCode : ∀ v, p.localCode .x86 v → canonical v = true
  canonicalData : ∀ v, (p.stack .x86).Contains v ∨ (p.saved .x86).Contains v ∨
    p.slotRegion.Contains v ∨ p.inSlot.Contains v ∨ p.outSlot.Contains v →
    canonical v = true
  inputs : s.regs.rdi = p.input ∧ s.regs.rsi = p.output

def requestAt (p : Key) (s : Cpu) : Request :=
  let read := s.mem.readSize .q
  ⟨read p.input,read (p.input+8),read (p.input+16)⟩

def args (s : Cpu) : Request := ⟨s.regs.rdi,s.regs.rsi,s.regs.rdx⟩

def Native (p : Key) (s : Cpu) : Prop :=
  let f := p.frame .x86
  s.ms = none ∧ s.flags.df = false ∧ s.regs.rsp = f-8 ∧ f.toNat % 16 = 0 ∧
  s.mem.readSize .q (f-8) = plus p.entry (image .x86).resume ∧ s.regs.rax.setWidth 8 = 0

def area (p : Key) (v : Address) :=
  ((p.stack .x86).Contains v ∧ v.toNat < (p.frame .x86).toNat) ∨
    p.slotRegion.Contains v

structure Reply (p : Key) (s : Cpu) (code : BitVec 32) (t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp+8
  keep : CoreKeep s t
  result : t.regs.rax.setWidth 32 = code
  outside : ∀ v, ¬ area p v → t.mem.read v = s.mem.read v

def model : Model .x86 where
  CPU := Cpu
  engine := engine
  loaded := Loaded
  descriptor := requestAt
  arguments := args
  ready := Native
  reply := Reply
  abi := ABI
  status := fun s => s.regs.rax
  output := fun p s => s.mem.readSize .q p.output
  read := fun s => s.mem.read
  lead := fun p => leadPlan p .x86
  tail := fun p => tailPlan p .x86

def Expected := Equal model.requirements

end Quic.ShellFcntl.X86_64
