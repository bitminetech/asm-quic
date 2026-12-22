import Proofs.QuicInstallKeysX86Select
namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Direction} {done : List UInt8}


def rxLog (base sp : Val) : List Event :=
  [⟨base+50,3,[]⟩,⟨base+53,8,[]⟩,⟨base+61,5,[(.write,sp-88-8,8)]⟩]

theorem rxPath (e : Entry base s) (h : Selected base s t) :
    ∃ u, Path base t (rxLog base s.regs.rsp) u ∧ Ready base s u .rx [] := by
  have code := h.image e (by decide)
  have p := single50 (s:=t) code h.pc h.live
  let v := op50 t
  have pc : v.rip = base+53 := by
    have loc : t.rip = base+50 := h.pc
    change t.rip+3 = _
    rw [loc,BitVec.add_assoc];rfl
  have q := single53 (s:=v) code pc h.live
  let w := op53 v
  have atCall : w.rip = base+61 := by
    change v.rip+8 = _
    rw [pc,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-88 := h.sp
  have push : w.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {w with regs := {w.regs with rsp := spillAddress s 12}, rip := childPC base, mem := w.mem.writeSize .q (spillAddress s 12) (base+66)}
  have call : step ⟨.call (.rel (-18050)),5⟩ w = out := by
    have link : w.rip+5#64 = base+66 := by rw [atCall,BitVec.add_assoc];rfl
    have target : w.rip+5#64+(-18050) = childPC base := by
      rw [link,childPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [call_effect w (-18050) h.live (by rw [target];exact e.expandValid),target,link]
    change {w with regs := {w.regs with rsp := w.regs.rsp - 8}, rip := childPC base, mem := w.mem.writeSize .q (w.regs.rsp - 8) (base+66)} = _
    rw [push]
  have edge := one (s:=w) (off:=61) code (by decide +kernel) atCall h.live dec61 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,p.trans (q.trans edge),h.store (j:=12) (by decide) (by decide) e (base+66)
    (by decide) rfl h.live h.df,⟨h.space,?_⟩,rfl,rfl,read_write_word w.mem (spillAddress s 12) (base+66),?_⟩
  · exact (read_other_word (i:=11) (k:=12) e t.mem (base+66) (by decide) (by decide)
      (by decide)).trans h.tx
  · change Quic.DeriveKeys.Args.mk t.regs.r13 (t.regs.r12+272) (childPC base+4230) = _
    rw [h.rx,h.space];rfl

def txLog (base sp : Val) : List Event :=
  [⟨base+66,4,[(.read,sp-88,8)]⟩,⟨base+70,8,[]⟩,⟨base+78,5,[(.write,sp-88-8,8)]⟩]

theorem txPath (e : Entry base s) (h : Returned base s t .rx done) (len : done.length ≤ 96) :
    ∃ u, Path base t (txLog base s.regs.rsp) u ∧ Ready base s u .tx done := by
  have code := h.image e len
  have p := single66 (s:=t) code h.pc h.live
  rw [h.sp] at p
  let v := op66 t
  have pc : v.rip = base+70 := by
    have loc : t.rip = base+66 := h.pc
    change t.rip+4 = _
    rw [loc,BitVec.add_assoc];rfl
  have q := single70 (s:=v) code pc h.live
  let w := op70 v
  have atCall : w.rip = base+78 := by
    change v.rip+8 = _
    rw [pc,BitVec.add_assoc];rfl
  have stack : w.regs.rsp = s.regs.rsp-88 := h.sp
  have push : w.regs.rsp - 8 = spillAddress s 12 := by rw [stack,BitVec.sub_sub];rfl
  let out := {w with regs := {w.regs with rsp := spillAddress s 12}, rip := childPC base, mem := w.mem.writeSize .q (spillAddress s 12) (base+83)}
  have call : step ⟨.call (.rel (-18067)),5⟩ w = out := by
    have link : w.rip+5#64 = base+83 := by rw [atCall,BitVec.add_assoc];rfl
    have target : w.rip+5#64+(-18067) = childPC base := by
      rw [link,childPC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
    rw [call_effect w (-18067) h.live (by rw [target];exact e.expandValid),target,link]
    change {w with regs := {w.regs with rsp := w.regs.rsp - 8}, rip := childPC base, mem := w.mem.writeSize .q (w.regs.rsp - 8) (base+83)} = _
    rw [push]
  have edge := one (s:=w) (off:=78) code (by decide +kernel) atCall h.live dec78 call
  unfold observe at edge
  rw [atCall,stack] at edge
  refine ⟨out,p.trans (q.trans edge),h.store (j:=12) (by decide) (by decide) e (base+83)
    len rfl h.live h.df,⟨h.space,?_⟩,rfl,rfl,read_write_word w.mem (spillAddress s 12) (base+83),?_⟩
  · exact (read_other_word (i:=11) (k:=12) e t.mem (base+83) (by decide) (by decide)
      (by decide)).trans h.tx
  · change Quic.DeriveKeys.Args.mk (t.mem.readSize .q t.regs.rsp) (t.regs.r12+320) (childPC base+4230) = _
    have read : t.mem.readSize .q t.regs.rsp = (args (pointers base s) s.mem.read .tx).secret := by
      rw [h.sp];exact h.tx
    rw [read,h.space];rfl

end Quic.InstallKeys.X86_64
