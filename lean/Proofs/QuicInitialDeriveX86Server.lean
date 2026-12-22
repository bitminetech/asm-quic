import Proofs.QuicInitialDeriveX86Issued

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}

def serverHeadLog (base : Val) : List Event :=
  [⟨base+350,8,[]⟩,⟨base+358,7,[]⟩,⟨base+365,5,[]⟩,⟨base+370,2,[]⟩]

theorem serverHead (e : Entry os base s)
    (h : Phase base s t 350 done) :
    ∃ u, Path base t (serverHeadLog base) u ∧ Phase base s u 372 done ∧
      u.regs.rdi = spot s 1664 ∧ u.regs.rsi = atByte (base+3952) 29 ∧
      u.regs.rdx = 9 ∧ u.regs.rcx = 0 := by
  have code := h.stable.code e
  let z350 := t
  have pc350 : z350.rip = base+350 := h.pc
  have p350 := single350 (s:=z350) code pc350 h.live
  let z358 := op350 z350
  have pc358 : z358.rip = base+358 := by
    change z350.rip+8 = _
    rw [pc350,BitVec.add_assoc];rfl
  have p358 := single358 (s:=z358) code pc358 h.live
  let z365 := op358 z358
  have pc365 : z365.rip = base+365 := by
    change z358.rip+7 = _
    rw [pc358,BitVec.add_assoc];rfl
  have p365 := single365 (s:=z365) code pc365 h.live
  let z370 := op365 z365
  have pc370 : z370.rip = base+370 := by
    change z365.rip+5 = _
    rw [pc365,BitVec.add_assoc];rfl
  have p370 := single370 (s:=z370) code pc370 h.live
  let z372 := op370 z370
  have pc372 : z372.rip = base+372 := by
    change z370.rip+2 = _
    rw [pc370,BitVec.add_assoc];rfl
  refine ⟨z372,p350.trans (p358.trans (p365.trans p370)),
    ⟨pc372,h.live,h.df,h.sp,h.dst,h.stable,h.progress,h.seed⟩,?_,?_,rfl,rfl⟩
  · change t.regs.rsp+128 = _
    rw [h.sp];exact plus _ 1536 128
  · change z358.rip+7+3616 = _
    rw [pc358];unfold atByte;bv_omega

def serverTailLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+372,3,[]⟩,⟨base+375,6,[]⟩,⟨base+381,8,[]⟩,⟨base+389,5,[(.write,spot s 1536-8,8)]⟩]

theorem serverTail (e : Entry os base s) (g : Grants os base s) (le : done.length ≤ 96)
    (h : Phase base s t 372 done)
    (arg : t.regs.rdi = spot s 1664) (lab : t.regs.rsi = atByte (base+3952) 29)
    (len : t.regs.rdx = 9) (ctx : t.regs.rcx = 0) :
    ∃ u, Path base t (serverTailLog base s) u ∧ ForExpand base s u .server 394 done := by
  have code := h.stable.code e
  let z372 := t
  have pc372 : z372.rip = base+372 := h.pc
  have p372 := single372 (s:=z372) code pc372 h.live
  let z375 := op372 z372
  have pc375 : z375.rip = base+375 := by
    change z372.rip+3 = _
    rw [pc372,BitVec.add_assoc];rfl
  have p375 := single375 (s:=z375) code pc375 h.live
  let z381 := op375 z375
  have pc381 : z381.rip = base+381 := by
    change z375.rip+6 = _
    rw [pc375,BitVec.add_assoc];rfl
  have p381 := single381 (s:=z381) code pc381 h.live
  let z389 := op381 z381
  have pc389 : z389.rip = base+389 := by
    change z381.rip+8 = _
    rw [pc381,BitVec.add_assoc];rfl
  have p389 := call389 (s:=s) (t:=z389) code pc389 h.live h.sp g.expandValid
  have state := h.invoke (u:=z389) (target:=expandPC base) (ra:=394) e le rfl h.live h.df h.dst
  refine ⟨_,p372.trans (p375.trans (p381.trans p389)),⟨state.1,rfl,?_⟩⟩
  have buf : t.regs.rsp+160 = spot s 1696 := by rw [h.sp];exact plus _ 1536 160
  change Quic.ExpandLabel.Args.mk t.regs.rdi t.regs.rsi t.regs.rdx t.regs.rcx 0 32 (t.regs.rsp+160) = _
  rw [arg,lab,len,ctx,buf];rfl

def serverExpandLog (base : Val) (s : Cpu) := serverHeadLog base ++ serverTailLog base s

theorem serverExpand (e : Entry os base s) (g : Grants os base s) (le : done.length ≤ 96)
    (h : Phase base s t 350 done) :
    ∃ u, Path base t (serverExpandLog base s) u ∧ ForExpand base s u .server 394 done := by
  obtain ⟨v,q,z,arg,lab,len,ctx⟩ := serverHead e h
  obtain ⟨u,w,p⟩ := serverTail e g le z arg lab len ctx
  exact ⟨u,q.trans w,p⟩

#print axioms serverExpand

def serverDeriveLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+394,8,[]⟩,⟨base+402,4,[]⟩,⟨base+406,5,[(.write,spot s 1536-8,8)]⟩]

theorem serverDerive (e : Entry os base s) (g : Grants os base s) (le : done.length ≤ 96)
    (h : Phase base s t 394 done) (key : keyAt base s t .server) :
    ∃ u, Path base t (serverDeriveLog base s) u ∧ ForDerive base s u .server 411 done := by
  have code := h.stable.code e
  let z394 := t
  have pc394 : z394.rip = base+394 := h.pc
  have p394 := single394 (s:=z394) code pc394 h.live
  let z402 := op394 z394
  have pc402 : z402.rip = base+402 := by
    change z394.rip+8 = _
    rw [pc394,BitVec.add_assoc];rfl
  have p402 := single402 (s:=z402) code pc402 h.live
  let z406 := op402 z402
  have pc406 : z406.rip = base+406 := by
    change z402.rip+4 = _
    rw [pc402,BitVec.add_assoc];rfl
  have can : canonical (derivePC base) = true := by simpa [atByte] using (g.childFree 0 (by decide)).2
  have p406 := call406 (s:=s) (t:=z406) code pc406 h.live h.sp can
  have state := h.invoke (u:=z406) (target:=derivePC base) (ra:=411) e le rfl h.live h.df h.dst
  refine ⟨_,p394.trans (p402.trans p406),⟨state.1,rfl,?_,state.2 _ key⟩⟩
  have first : t.regs.rsp+160 = spot s 1696 := by rw [h.sp];exact plus _ 1536 160
  change Quic.DeriveKeys.Args.mk (t.regs.rsp+160) (t.regs.rbp+48) (derivePC base+4230) = _
  have pool : derivePC base+4230 = atByte (base+3952) 38 := by unfold derivePC atByte;bv_omega
  rw [first,h.dst,pool]
  rfl

#print axioms serverDerive

end Quic.InitialDerive.X86_64
