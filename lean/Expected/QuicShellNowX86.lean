import Expected.QuicShellNowX86Engine

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.Winsock (plus)
open Quic.Winsock.X86_64 (CoreKeep ABI)
open X86

structure Loaded (l : Load .windowsX86) (p : Key) (s : Cpu) : Prop where
  geometry : Geometry .x86 p
  linked : Linked (a := .x86) l p s.mem.read
  sp : s.regs.rsp = p.sp
  live : s.ms = none
  pc : s.rip = p.entry
  df : s.flags.df = false
  ret : s.mem.readSize .q p.sp = p.ret
  binding : ∀ q, s.mem.readSize .q (p.slot q) = p.api q
  canonicalReturn : canonical p.ret = true
  canonicalApi : ∀ q, canonical (p.api q) = true
  canonicalCode : ∀ v, p.localCode .x86 v → canonical v = true
  canonicalData : ∀ v, (p.stack .x86).Contains v ∨ (p.saved .x86).Contains v ∨
    (∃ q, (p.slotRegion q).Contains v) ∨ p.outSlot.Contains v →
    canonical v = true
  output : s.regs.rdi = p.output

def buffer (q : Query) (p : Key) : Address :=
  match q with
  | .counter => p.frame .x86 + 32
  | .frequency => p.frame .x86 + 40

def Native (q : Query) (p : Key) (s : Cpu) : Prop :=
  let f := p.frame .x86
  s.ms = none ∧ s.flags.df = false ∧ s.regs.rsp = f-8 ∧ f.toNat % 16 = 0 ∧
  s.mem.readSize .q (f-8) = plus p.entry ((image .x86).native q).resume ∧
  inside (p.stack .x86) f 32 ∧
  s.regs.rcx = buffer q p ∧ inside (p.stack .x86) s.regs.rcx 8

def area (q : Query) (p : Key) (v : Address) :=
  (p.stack .x86).Contains v ∧
    (v.toNat < (p.frame .x86).toNat + 32 ∨
      (Region.mk (buffer q p) 8).Contains v)

structure Reply (q : Query) (p : Key) (s : Cpu) (value : Address) (t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp+8
  keep : CoreKeep s t
  rsi : t.regs.rsi = s.regs.rsi
  rdi : t.regs.rdi = s.regs.rdi
  xmm : ∀ r : XmmReg, 6 ≤ r.index.val → t.xmm.get r = s.xmm.get r
  result : t.regs.rax.setWidth 32 ≠ 0
  written : t.mem.readSize .q s.regs.rcx = value
  outside : ∀ v, ¬ area q p v → t.mem.read v = s.mem.read v

def model : Model .x86 where
  CPU := Cpu
  engine := engine
  loaded := Loaded
  ready := Native
  reply := Reply
  abi := ABI
  status := fun s => s.regs.rax
  output := fun p s => s.mem.readSize .q p.output
  read := fun s => s.mem.read
  lead := fun p => leadPlan p .x86
  middle := fun p => middlePlan p .x86
  tail := fun p => tailPlan p .x86

def Expected : Prop := Equal model.requirements

end Quic.ShellNow.X86_64
