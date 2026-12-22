import Proofs.QuicFinishedMacX86Jump
import Proofs.QuicFinishedMacMemory

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 800000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


structure Launch (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = expandPC base
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = spot s 1432
  secret : t.regs.r12 = s.regs.rdi
  dst : t.regs.r13 = s.regs.rsi
  tls : t.regs.rbp = s.regs.rbp
  args : Quic.ExpandLabel.X86_64.pointers t = expandArgs (pointers base s)
  link : Quic.ExpandLabel.X86_64.returnPC t = base+110
  fixed : Fixed s t.mem
  headers : Headers s t.mem

def front (base : Val) (s : Cpu) := initLog base s ++
  [⟨base+74,3,[]⟩,
   ⟨base+77,7,[]⟩,
   ⟨base+84,5,[]⟩,
   ⟨base+89,2,[]⟩,
   ⟨base+91,3,[]⟩,
   ⟨base+94,6,[]⟩,
   ⟨base+100,5,[]⟩,
   ⟨base+105,5,[(.write,spot s 1440-8,8)]⟩]

structure LabelArgs (base : Val) (s t : Cpu) : Prop extends At base s t 84 where
  args : t.regs.rdi = s.regs.rdi
  literal : t.regs.rsi = base+18807
  headers : Headers s t.mem

def preLabel (base : Val) (s : Cpu) := initLog base s ++
  [⟨base+74,3,[]⟩,⟨base+77,7,[]⟩]

theorem labelArgs (e : Entry os base s) :
    ∃ t, Path base s (preLabel base s) t ∧ LabelArgs base s t := by
  obtain ⟨t,path,h,hdr⟩ := initHeaders e
  have code := h.fixed.code e
  have pc74 : t.rip = base+74 := h.pc
  have p74 := single74 (s:=t) code pc74 h.live
  let z77 := op74 t
  have pc77 : z77.rip = base+77 := by
    change t.rip+3 = _
    rw [pc74,BitVec.add_assoc];rfl
  have p77 := single77 (s:=z77) code pc77 h.live
  let z84 := op77 z77
  have pc84 : z84.rip = base+84 := by
    change z77.rip+7 = _
    rw [pc77,BitVec.add_assoc];rfl
  have state : z84 = { t with regs := { t.regs with rdi := t.regs.r12, rsi := z77.rip+7+18723 }, rip := z77.rip+7 } := rfl
  have path' := path.trans (p74.trans p77)
  refine ⟨z84,path',?_⟩
  rw [state]
  have ptr : z77.rip+7+18723 = base+18807 := by
    rw [pc77,BitVec.add_assoc,BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel : 77#64 + (7 + 18723) = 18807)
  generalize q : z77.rip+7+18723 = value at ptr ⊢
  exact ⟨⟨pc84,h.live,h.df,h.sp,h.secret,h.dst,h.tls,h.fixed⟩,h.secret,ptr,hdr⟩

def postLabel (base : Val) (s : Cpu) : List Event :=
  [⟨base+84,5,[]⟩,⟨base+89,2,[]⟩,⟨base+91,3,[]⟩,⟨base+94,6,[]⟩,⟨base+100,5,[]⟩,
   ⟨base+105,5,[(.write,spot s 1440-8,8)]⟩]

theorem startLabel (e : Entry os base s) (h : LabelArgs base s t)
    (can : canonical (expandPC base) = true) :
    ∃ u, Path base t (postLabel base s) u ∧ Launch base s u := by
  have code := h.fixed.code e
  have pc84 : t.rip = base+84 := h.pc
  have p84 := single84 (s:=t) code pc84 h.live
  let z89 := op84 t
  have pc89 : z89.rip = base+89 := by
    change t.rip+5 = _
    rw [pc84,BitVec.add_assoc];rfl
  have p89 := single89 (s:=z89) code pc89 h.live
  let z91 := op89 z89
  have pc91 : z91.rip = base+91 := by
    change z89.rip+2 = _
    rw [pc89,BitVec.add_assoc];rfl
  have p91 := single91 (s:=z91) code pc91 h.live
  let z94 := op91 z91
  have pc94 : z94.rip = base+94 := by
    change z91.rip+3 = _
    rw [pc91,BitVec.add_assoc];rfl
  have p94 := single94 (s:=z94) code pc94 h.live
  let z100 := op94 z94
  have pc100 : z100.rip = base+100 := by
    change z94.rip+6 = _
    rw [pc94,BitVec.add_assoc];rfl
  have p100 := single100 (s:=z100) code pc100 h.live
  let z105 := op100 z100
  have pc105 : z105.rip = base+105 := by
    change z100.rip+5 = _
    rw [pc100,BitVec.add_assoc];rfl
  have q := call105 (s:=s) (t:=z105) code pc105 h.live h.sp can
  have delta := stored t.mem s e (base+110) (i:=1432) (by decide)
  have output : z105.regs.r10 = spot s 1496 := by
    change t.regs.rsp+56 = _
    rw [h.sp];unfold spot atByte;rw [BitVec.add_assoc];rfl
  refine ⟨invoke s z105 (expandPC base) (base+110),
    p84.trans (p89.trans (p91.trans (p94.trans (p100.trans q)))),
    rfl,h.live,h.df,rfl,h.secret,h.dst,h.tls,?_,read_write_word t.mem (spot s 1432) (base+110),
    h.fixed.next e delta (by decide),h.headers.keep e delta (by decide) (by decide) (by decide)⟩
  change Quic.ExpandLabel.Args.mk t.regs.rdi t.regs.rsi 8 0 0 32 z105.regs.r10 = _
  rw [output,h.args,h.literal]
  rfl

theorem launch (e : Entry os base s) (can : canonical (expandPC base) = true) :
    ∃ t, Path base s (front base s) t ∧ Launch base s t := by
  obtain ⟨t,pre,h⟩ := labelArgs e
  obtain ⟨u,post,j⟩ := startLabel e h can
  exact ⟨u,pre.trans post,j⟩

end Quic.FinishedMac.X86_64
