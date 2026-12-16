import Expected.QuicWinsockX86Engine

namespace Quic.Winsock.X86_64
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

structure Loaded (k : Service) (l : Load .windowsX86) (p : Key) (s : Cpu) : Prop where
  geometry : Geometry .x86 k p
  linked : Linked (a := .x86) k l p s.mem.read
  sp : s.regs.rsp = p.sp
  live : s.ms = none
  pc : s.rip = p.entry
  df : s.flags.df = false
  ret : s.mem.readSize .q p.sp = p.ret
  binding : s.mem.readSize .q p.slot = p.api
  canonicalReturn : canonical p.ret = true
  canonicalApi : canonical p.api = true
  canonicalCode : ∀ v, p.localCode .x86 k v → canonical v = true
  canonicalData : ∀ v, (p.stack .x86 k).Contains v ∨ (p.saved .x86).Contains v ∨
    p.slotRegion.Contains v ∨ (k = .reset ∧ (p.inSlot.Contains v ∨ p.outSlot.Contains v)) →
    canonical v = true
  inputs : k = .reset → s.regs.rdi = p.input ∧ s.regs.rsi = p.output

def args (k : Service) (s : Cpu) : Request :=
  match k with
  | .startup => .startup (s.regs.rcx.setWidth 16)
  | .reset => .control s.regs.rcx (s.regs.rdx.setWidth 32) ((s.mem.readSize .d s.regs.r8).setWidth 32)

def Native (k : Service) (p : Key) (s : Cpu) : Prop :=
  let f := p.frame .x86 k
  s.ms = none ∧ s.flags.df = false ∧ s.regs.rsp = f-8 ∧ f.toNat % 16 = 0 ∧
  s.mem.readSize .q (f-8) = plus p.entry (image .x86 k).resume ∧
  inside (p.stack .x86 k) f 32 ∧
    match k with
    | .startup => s.regs.rdx = f+32 ∧ inside (p.stack .x86 k) (f+32) 408
    | .reset => s.regs.r8 = f+72 ∧ s.regs.r9 = 4 ∧
        s.mem.readSize .q (f+32) = 0 ∧ s.mem.readSize .q (f+40) = 0 ∧
        s.mem.readSize .q (f+48) = f+76 ∧ s.mem.readSize .q (f+56) = 0 ∧
        s.mem.readSize .q (f+64) = 0 ∧ inside (p.stack .x86 k) (f+32) 48

def area (k : Service) (p : Key) (v : Address) :=
  let f := (p.frame .x86 k).toNat
  (p.stack .x86 k).Contains v ∧
    (v.toNat < f+32 ∨ match k with
      | .startup => f+32 ≤ v.toNat ∧ v.toNat < f+440
      | .reset => f+76 ≤ v.toNat ∧ v.toNat < f+80)

structure Reply (k : Service) (p : Key) (s : Cpu) (code : BitVec 32) (t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp+8
  keep : CoreKeep s t
  rsi : t.regs.rsi = s.regs.rsi
  rdi : t.regs.rdi = s.regs.rdi
  xmm : ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  result : t.regs.rax.setWidth 32 = code
  outside : ∀ v, ¬ area k p v → t.mem.read v = s.mem.read v

def model (k : Service) : Model .x86 k where
  CPU := Cpu
  engine := engine k
  loaded := Loaded k
  descriptor := fun p s => if k = .startup then 0 else s.mem.readSize .q p.input
  arguments := args k
  ready := Native k
  reply := Reply k
  abi := ABI
  status := fun s => s.regs.rax
  output := fun p s => if k = .startup then none else some (s.mem.readSize .q p.output)
  read := fun s => s.mem.read
  lead := fun p => leadPlan p .x86 k
  tail := fun p => tailPlan p .x86 k

def StartupExpected : Prop := Equal (model .startup).requirements
def ResetExpected : Prop := Equal (model .reset).requirements

end Quic.Winsock.X86_64
