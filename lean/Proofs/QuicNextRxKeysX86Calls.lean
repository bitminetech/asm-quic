import Proofs.QuicNextRxKeysX86Select
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}


def rxLog (base sp : Val) : List Event :=
  [⟨base+32,7,[]⟩,⟨base+39,5,[]⟩,⟨base+44,2,[]⟩,⟨base+46,3,[]⟩,⟨base+49,6,[]⟩,⟨base+55,5,[]⟩,⟨base+60,5,[(.write,sp-168-8,8)]⟩]

structure Half (base : Val) (s t : Cpu) : Prop extends Resident base s t where
  pc : t.rip = base+46
  sp : t.regs.rsp = s.regs.rsp-168
  peer : t.regs.rdi = source (pointers base s) s.mem.read
  address : t.regs.rsi = base+18111
  size : t.regs.rdx = 7
  ctx : t.regs.rcx = 0

theorem move32 (e : Entry base s) (h : Selected base s t) :
    ∃ u, Path base t [⟨base+32,7,[]⟩] u ∧ Resident base s u ∧ u.rip = base+39 ∧
      u.regs.rsp = s.regs.rsp-168 ∧ u.regs.rdi = source (pointers base s) s.mem.read ∧
      u.regs.rsi = base+18111 := by
  have pc : t.rip+7 = base+39 := by rw [h.pc,BitVec.add_assoc];rfl
  have addr : t.rip+7+18072 = base+18111 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨op32 t,single32 (s:=t) (h.image e) h.pc h.live,
    ⟨h.live,h.df,h.stack,h.owner,h.frame⟩,pc,h.sp,h.peer,addr⟩

theorem assign (e : Entry base s) (h : Selected base s t) :
    ∃ u, Path base t [⟨base+32,7,[]⟩,⟨base+39,5,[]⟩,⟨base+44,2,[]⟩] u ∧ Half base s u := by
  obtain ⟨v39,p32,r,pc39,sp,arg,addr⟩ := move32 e h
  have code := r.image e
  have p39 := single39 (s:=v39) code pc39 r.live
  let v44 := op39 v39
  have pc44 : v44.rip = base+44 := by
    change v39.rip+5 = _
    rw [pc39,BitVec.add_assoc];rfl
  have p44 := single44 (s:=v44) code pc44 r.live
  let v46 := op44 v44
  have pc46 : v46.rip = base+46 := by
    change v44.rip+2 = _
    rw [pc44,BitVec.add_assoc];rfl
  exact ⟨v46,p32.trans (p39.trans p44),⟨r.live,r.df,r.stack,r.owner,r.frame⟩,pc46,sp,arg,addr,rfl,rfl⟩

theorem rxPath (e : Entry base s) (start : Selected base s v) :
    ∃ u, Path base v (rxLog base s.regs.rsp) u ∧ First base s u := by
  obtain ⟨t,first,h⟩ := assign e start
  have code := h.image e
  let v46 := t
  have pc46 : v46.rip = base+46 := h.pc
  have p46 := single46 (s:=v46) code pc46 h.live
  let v49 := op46 v46
  have pc49 : v49.rip = base+49 := by
    change v46.rip+3 = _
    rw [pc46,BitVec.add_assoc];rfl
  have p49 := single49 (s:=v49) code pc49 h.live
  let v55 := op49 v49
  have pc55 : v55.rip = base+55 := by
    change v49.rip+6 = _
    rw [pc49,BitVec.add_assoc];rfl
  have p55 := single55 (s:=v55) code pc55 h.live
  let w := op55 v55
  have atCall : w.rip = base+60 := by
    change v55.rip+5 = _
    rw [pc55,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-168 := h.sp
  have push : w.regs.rsp - 8 = spillAddress s 22 := by rw [stack,BitVec.sub_sub];rfl
  let out := {w with regs := {w.regs with rsp := spillAddress s 22}, rip := expandPC base, mem := w.mem.writeSize .q (spillAddress s 22) (base+65)}
  have call : step ⟨.call (.rel (-18705)),5⟩ w = out := by
    have link : w.rip+5#64 = base+65 := by rw [atCall,BitVec.add_assoc];rfl
    have target : w.rip+5#64+(-18705) = expandPC base := by
      rw [link,expandPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [call_effect w (-18705) h.live (by rw [target];exact e.firstValid),target,link]
    change {w with regs := {w.regs with rsp := w.regs.rsp - 8}, rip := expandPC base, mem := w.mem.writeSize .q (w.regs.rsp - 8) (base+65)} = _
    rw [push]
  have edge := one (s:=w) (off:=60) code (by decide +kernel) atCall h.live dec60 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,first.trans (p46.trans (p49.trans (p55.trans edge))),
    h.store (j:=22) (by decide) (by decide) e (base+65) rfl h.live h.df h.owner,
    rfl,rfl,read_write_word w.mem (spillAddress s 22) (base+65),?_⟩
  · change Quic.ExpandLabel.Args.mk t.regs.rdi t.regs.rsi t.regs.rdx t.regs.rcx 0 32 (t.regs.rsp+32) = _
    rw [h.address,h.size,h.ctx,h.peer,h.sp]
    have eq : s.regs.rsp-168+32 = tmp s := by unfold tmp;bv_omega
    rw [eq];rfl

def txLog (base sp : Val) : List Event :=
  [⟨base+65,5,[]⟩,⟨base+70,7,[]⟩,⟨base+77,5,[(.write,sp-168-8,8)]⟩]

theorem txPath (e : Entry base s) (h : Middle base s t) :
    ∃ u, Path base t (txLog base s.regs.rsp) u ∧ Second base s u := by
  have code := h.image e
  let v65 := t
  have pc65 : v65.rip = base+65 := h.pc
  have p65 := single65 (s:=v65) code pc65 h.live
  let v70 := op65 v65
  have pc70 : v70.rip = base+70 := by
    change v65.rip+5 = _
    rw [pc65,BitVec.add_assoc];rfl
  have p70 := single70 (s:=v70) code pc70 h.live
  let w := op70 v70
  have atCall : w.rip = base+77 := by
    change v70.rip+7 = _
    rw [pc70,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-168 := h.sp
  have push : w.regs.rsp - 8 = spillAddress s 22 := by rw [stack,BitVec.sub_sub];rfl
  let out := {w with regs := {w.regs with rsp := spillAddress s 22}, rip := childPC base, mem := w.mem.writeSize .q (spillAddress s 22) (base+82)}
  have call : step ⟨.call (.rel (-18178)),5⟩ w = out := by
    have link : w.rip+5#64 = base+82 := by rw [atCall,BitVec.add_assoc];rfl
    have target : w.rip+5#64+(-18178) = childPC base := by
      rw [link,childPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [call_effect w (-18178) h.live (by rw [target];exact e.expandValid),target,link]
    change {w with regs := {w.regs with rsp := w.regs.rsp - 8}, rip := childPC base, mem := w.mem.writeSize .q (w.regs.rsp - 8) (base+82)} = _
    rw [push]
  have edge := one (s:=w) (off:=77) code (by decide +kernel) atCall h.live dec77 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,p65.trans (p70.trans (edge)),
    h.store (j:=22) (by decide) (by decide) e (base+82) rfl h.live h.df h.owner,
    rfl,rfl,read_write_word w.mem (spillAddress s 22) (base+82),?_,?_⟩
  · change Quic.DeriveKeys.Args.mk (t.regs.rsp+32) (t.regs.rbx+1896) (childPC base+4230) = _
    have eq : t.regs.rsp+32 = tmp s := by rw [h.sp];unfold tmp;bv_omega
    rw [eq,h.owner];rfl
  · refine Eq.trans ?_ h.secret
    apply Quic.ExpandLabel.collect_eq
    intro i hi
    change (t.mem.writeSize .q (spillAddress s 22) (base+82)).read (atByte (tmp s) i) = _
    apply writeN_outside
    intro j hj eq
    change j < 8 at hj
    have same := congrArg BitVec.toNat eq
    have room := e.stackLower
    rw [Quic.DeriveKeys.pos (scratch e).bound hi,slotByte e (by decide) hj,tmpNat e] at same
    omega

end Quic.NextRxKeys.X86_64
