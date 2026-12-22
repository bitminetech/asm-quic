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

def clientHeadLog (base : Val) : List Event :=
  [⟨base+289,8,[]⟩,⟨base+297,7,[]⟩,⟨base+304,5,[]⟩,⟨base+309,2,[]⟩]

theorem clientHead (e : Entry os base s)
    (h : Phase base s t 289 done) :
    ∃ u, Path base t (clientHeadLog base) u ∧ Phase base s u 311 done ∧
      u.regs.rdi = spot s 1664 ∧ u.regs.rsi = atByte (base+3952) 20 ∧
      u.regs.rdx = 9 ∧ u.regs.rcx = 0 := by
  have code := h.stable.code e
  let z289 := t
  have pc289 : z289.rip = base+289 := h.pc
  have p289 := single289 (s:=z289) code pc289 h.live
  let z297 := op289 z289
  have pc297 : z297.rip = base+297 := by
    change z289.rip+8 = _
    rw [pc289,BitVec.add_assoc];rfl
  have p297 := single297 (s:=z297) code pc297 h.live
  let z304 := op297 z297
  have pc304 : z304.rip = base+304 := by
    change z297.rip+7 = _
    rw [pc297,BitVec.add_assoc];rfl
  have p304 := single304 (s:=z304) code pc304 h.live
  let z309 := op304 z304
  have pc309 : z309.rip = base+309 := by
    change z304.rip+5 = _
    rw [pc304,BitVec.add_assoc];rfl
  have p309 := single309 (s:=z309) code pc309 h.live
  let z311 := op309 z309
  have pc311 : z311.rip = base+311 := by
    change z309.rip+2 = _
    rw [pc309,BitVec.add_assoc];rfl
  refine ⟨z311,p289.trans (p297.trans (p304.trans p309)),
    ⟨pc311,h.live,h.df,h.sp,h.dst,h.stable,h.progress,h.seed⟩,?_,?_,rfl,rfl⟩
  · change t.regs.rsp+128 = _
    rw [h.sp];exact plus _ 1536 128
  · change z297.rip+7+3668 = _
    rw [pc297];unfold atByte;bv_omega

def clientTailLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+311,3,[]⟩,⟨base+314,6,[]⟩,⟨base+320,8,[]⟩,⟨base+328,5,[(.write,spot s 1536-8,8)]⟩]

theorem clientTail (e : Entry os base s) (g : Grants os base s) (le : done.length ≤ 96)
    (h : Phase base s t 311 done)
    (arg : t.regs.rdi = spot s 1664) (lab : t.regs.rsi = atByte (base+3952) 20)
    (len : t.regs.rdx = 9) (ctx : t.regs.rcx = 0) :
    ∃ u, Path base t (clientTailLog base s) u ∧ ForExpand base s u .client 333 done := by
  have code := h.stable.code e
  let z311 := t
  have pc311 : z311.rip = base+311 := h.pc
  have p311 := single311 (s:=z311) code pc311 h.live
  let z314 := op311 z311
  have pc314 : z314.rip = base+314 := by
    change z311.rip+3 = _
    rw [pc311,BitVec.add_assoc];rfl
  have p314 := single314 (s:=z314) code pc314 h.live
  let z320 := op314 z314
  have pc320 : z320.rip = base+320 := by
    change z314.rip+6 = _
    rw [pc314,BitVec.add_assoc];rfl
  have p320 := single320 (s:=z320) code pc320 h.live
  let z328 := op320 z320
  have pc328 : z328.rip = base+328 := by
    change z320.rip+8 = _
    rw [pc320,BitVec.add_assoc];rfl
  have p328 := call328 (s:=s) (t:=z328) code pc328 h.live h.sp g.expandValid
  have state := h.invoke (u:=z328) (target:=expandPC base) (ra:=333) e le rfl h.live h.df h.dst
  refine ⟨_,p311.trans (p314.trans (p320.trans p328)),⟨state.1,rfl,?_⟩⟩
  have buf : t.regs.rsp+160 = spot s 1696 := by rw [h.sp];exact plus _ 1536 160
  change Quic.ExpandLabel.Args.mk t.regs.rdi t.regs.rsi t.regs.rdx t.regs.rcx 0 32 (t.regs.rsp+160) = _
  rw [arg,lab,len,ctx,buf];rfl

def clientExpandLog (base : Val) (s : Cpu) := clientHeadLog base ++ clientTailLog base s

theorem clientExpand (e : Entry os base s) (g : Grants os base s) (le : done.length ≤ 96)
    (h : Phase base s t 289 done) :
    ∃ u, Path base t (clientExpandLog base s) u ∧ ForExpand base s u .client 333 done := by
  obtain ⟨v,q,z,arg,lab,len,ctx⟩ := clientHead e h
  obtain ⟨u,w,p⟩ := clientTail e g le z arg lab len ctx
  exact ⟨u,q.trans w,p⟩

#print axioms clientExpand

def clientDeriveLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+333,8,[]⟩,⟨base+341,4,[]⟩,⟨base+345,5,[(.write,spot s 1536-8,8)]⟩]

theorem clientDerive (e : Entry os base s) (g : Grants os base s) (le : done.length ≤ 96)
    (h : Phase base s t 333 done) (key : keyAt base s t .client) :
    ∃ u, Path base t (clientDeriveLog base s) u ∧ ForDerive base s u .client 350 done := by
  have code := h.stable.code e
  let z333 := t
  have pc333 : z333.rip = base+333 := h.pc
  have p333 := single333 (s:=z333) code pc333 h.live
  let z341 := op333 z333
  have pc341 : z341.rip = base+341 := by
    change z333.rip+8 = _
    rw [pc333,BitVec.add_assoc];rfl
  have p341 := single341 (s:=z341) code pc341 h.live
  let z345 := op341 z341
  have pc345 : z345.rip = base+345 := by
    change z341.rip+4 = _
    rw [pc341,BitVec.add_assoc];rfl
  have can : canonical (derivePC base) = true := by simpa [atByte] using (g.childFree 0 (by decide)).2
  have p345 := call345 (s:=s) (t:=z345) code pc345 h.live h.sp can
  have state := h.invoke (u:=z345) (target:=derivePC base) (ra:=350) e le rfl h.live h.df h.dst
  refine ⟨_,p333.trans (p341.trans p345),⟨state.1,rfl,?_,state.2 _ key⟩⟩
  have first : t.regs.rsp+160 = spot s 1696 := by rw [h.sp];exact plus _ 1536 160
  change Quic.DeriveKeys.Args.mk (t.regs.rsp+160) (t.regs.rbp) (derivePC base+4230) = _
  have pool : derivePC base+4230 = atByte (base+3952) 38 := by unfold derivePC atByte;bv_omega
  rw [first,h.dst,pool]
  simp [InitialDerive.derive,pointers,Side.start,atByte]

#print axioms clientDerive

end Quic.InitialDerive.X86_64
