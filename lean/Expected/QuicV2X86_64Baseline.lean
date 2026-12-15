import Expected.QuicV2X86_64Plan

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

open Quic.Put24.Contract (Load)
open Quic.Vget (AlignedExtent)

def originalKey {os : OS} (l : Load os.profile) (s : Cpu) :=
  Registered.publicKey l s.regs.rsp s.regs.rdi s.regs.rsi s.regs.rdx (s.mem.readSize .q s.regs.rsi) s.mem.read

def Canon (p : Val) (n : Nat) := ∀ j < n, canonical (relativeAddress p j) = true

structure Grants (k : Public) : Prop where
  body : Canon k.base 219
  decoder : Canon k.leaf 77
  code : (Baseline.Region.mk k.leaf 77).Valid
  stack : Canon (fp k) 152
  align : (fp k).toNat % 16 = 8
  slot : AlignedExtent (fp k) 8
  scratch : AlignedExtent (fp k+56) 16
  staged : AlignedExtent (fp k+40) 8
  length : AlignedExtent (fp k+48) 8
  wire : AlignedExtent k.wire k.extent.toNat
  size : AlignedExtent k.count 8
  wireCan : Canon k.wire k.extent.toNat
  sizeCan : Canon k.count 8
  outCan : Canon k.out 24
  resume : canonical k.resume = true
  away : Away k.base k.resume
  wireFrame : Apart k.wire k.extent.toNat (fp k) 152
  countFrame : Apart k.count 8 (fp k) 152
  frameBody : Apart (fp k) 152 k.base 219
  frameLeaf : Apart (fp k) 152 k.leaf 77
  outBody : Apart k.out 24 k.base 219
  outFrame : Apart k.out 24 (fp k) 152

structure Call (os : OS) where
  l : Load os.profile
  s : Cpu
  lease : Registered.Lease
  owned : Registered.Owned os.profile (originalKey l s) lease
  linked : Linked.loaded l s.mem.read lease.executable (Registered.frame os.profile (originalKey l s))
    ⟨s.regs.rdx,24⟩ image Quic.Vget.X86_64.bytes
  grants : Grants (originalKey l s)
  pc : s.rip = l.actualEntry
  live : s.ms = none
  direction : s.flags.df = false
  imageAt : Image l.actualEntry s
  decoder : Quic.Vget.X86_64.memoryImage (Linked.leaf l) s.mem = Quic.Vget.X86_64.bytes
  link : s.mem.readSize .q s.regs.rsp = Linked.resume l

variable {os : OS}
def Call.key (a : Call os) := originalKey a.l a.s
def Call.bytes (a : Call os) := wireBytes a.key.extent a.s.mem.read a.key.wire
def ABI (s t : Cpu) :=
  ambient t = ambient s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp+8 ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

def Frame (k : Public) (m n : Mem) (len : Nat) :=
  ∀ p, (∀ i < 144, p ≠ relativeAddress (fp k) i) →
    (∀ i < len, p ≠ relativeAddress k.out i) → n.read p = m.read p

def Published (a : Call os) (t : Cpu) (v : Output) :=
  Frame a.key a.s.mem t.mem 24 ∧
  t.mem.readSize .q a.key.out = BitVec.ofNat 64 v.2.1 ∧
  t.mem.readSize .q (a.key.out+8) = BitVec.ofNat 64 v.2.2 ∧
  t.mem.readSize .q (a.key.out+16) = BitVec.ofNat 64 v.1

def model (os : OS) : Registered.Model os.profile where
  image := image
  callee := Quic.Baseline.Equal (Quic.Vget.X86_64.requirementsFor os)
  Call := Call os
  State := Cpu
  input := Call.bytes
  key := Call.key
  lease := Call.lease
  initial := Call.s
  step := fun a => advance a.key.base
  stop := fun a t => t.rip = a.key.resume
  abi := fun a => ABI a.s
  status := fun t => some t.regs.rax
  unchanged := fun a t => Frame a.key a.s.mem t.mem 0 ∧
    ∀ i < 24, t.mem.read (relativeAddress a.key.out i) = a.s.mem.read (relativeAddress a.key.out i)
  published := Published
  execution := fun a t es => Route a.key.base a.s es (links a.key) t
  plan := plan

def LinuxExpected := Quic.Baseline.Equal (Registered.requirements (model .linux))
def MacosExpected := Quic.Baseline.Equal (Registered.requirements (model .macos))
def WindowsExpected := Quic.Baseline.Equal (Registered.requirements (model .windows))

end Quic.V2.X86_64
