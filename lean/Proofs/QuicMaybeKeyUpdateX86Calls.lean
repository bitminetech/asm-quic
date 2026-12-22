import Proofs.QuicMaybeKeyUpdateX86Stack

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


def pushed (s t : Cpu) (target link : Val) :=
  {t with regs := {t.regs with rsp := inner s}, rip := target, mem := t.mem.writeSize .q (inner s) link}

theorem call79 (e : Entry os base s) (code : readsImage t.mem.read base x86Image)
    (live : t.ms = none) (pc : t.rip = base+79) (sp : t.regs.rsp = s.regs.rsp-8) :
    Path base t [⟨base+79,5,[(.write,inner s,8)]⟩] (pushed s t (updatePC base) (base+84)) := by
  have link : t.rip+5#64 = base+84 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+(-54164) = updatePC base := by
    rw [link,updatePC,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have slot : t.regs.rsp-8 = inner s := by rw [sp,inner,BitVec.sub_sub];rfl
  have stepEq : step ⟨.call (.rel (-54164)),5⟩ t = pushed s t (updatePC base) (base+84) := by
    rw [call_effect t (-54164) live (by rw [target];exact e.updateValid),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp-8}, rip := updatePC base, mem := t.mem.writeSize .q (t.regs.rsp-8) (base+84)} = _
    rw [slot];rfl
  have p := one (s:=t) (off:=79) code (by decide +kernel) pc live dec79 stepEq
  unfold observe at p
  rw [pc,slot] at p
  exact p

theorem call94 (e : Entry os base s) (code : readsImage t.mem.read base x86Image)
    (live : t.ms = none) (pc : t.rip = base+94) (sp : t.regs.rsp = s.regs.rsp-8) :
    Path base t [⟨base+94,5,[(.write,inner s,8)]⟩] (pushed s t (timerPC base) (base+99)) := by
  have link : t.rip+5#64 = base+99 := by rw [pc,BitVec.add_assoc];rfl
  have target : t.rip+5#64+13 = timerPC base := by
    rw [link,timerPC,BitVec.add_assoc];rfl
  have slot : t.regs.rsp-8 = inner s := by rw [sp,inner,BitVec.sub_sub];rfl
  have stepEq : step ⟨.call (.rel 13),5⟩ t = pushed s t (timerPC base) (base+99) := by
    rw [call_effect t 13 live (by rw [target];exact e.timerValid),target,link]
    change {t with regs := {t.regs with rsp := t.regs.rsp-8}, rip := timerPC base, mem := t.mem.writeSize .q (t.regs.rsp-8) (base+99)} = _
    rw [slot];rfl
  have p := one (s:=t) (off:=94) code (by decide +kernel) pc live dec94 stepEq
  unfold observe at p
  rw [pc,slot] at p
  exact p

def exitLog (base sp : Val) : List Event :=
  [⟨base+99,4,[]⟩,⟨base+103,1,[(.read,sp,8)]⟩]

theorem finish (e : Start base s) (pc : t.rip = base+99) (live : t.ms = none)
    (sp : t.regs.rsp = s.regs.rsp-8) (saved : nonvolatile t = nonvolatile s)
    (h : Safe base s t) :
    ∃ u, Path base t (exitLog base s.regs.rsp) u ∧ u.ms = none ∧ u.rip = returnPC s ∧
      u.regs.rsp = s.regs.rsp+8 ∧ nonvolatile u = nonvolatile s ∧ u.mem = t.mem ∧ u.regs.rax = t.regs.rax := by
  have p := single99 (h.image e) pc live
  let v := op99 t
  have ip : v.rip = base+103 := by change t.rip+4 = _;rw [pc,BitVec.add_assoc];rfl
  have stack : v.regs.rsp = s.regs.rsp := by
    change t.regs.rsp+8 = _
    rw [sp];exact BitVec.sub_add_cancel _ _
  have ret : continuation v = returnPC s := by
    change t.mem.readSize .q v.regs.rsp = _
    rw [stack,h.ret e]
  let out := (v.setReg .q .rsp (s.regs.rsp+8#64)).setRip (returnPC s)
  have exec : step ⟨.ret,1⟩ v = out := by
    rw [return_effect v live (by rw [ret];exact e.ret),ret,stack]
  have q := one (s:=v) (off:=103) (h.image e) (by decide +kernel) ip live dec103 exec
  unfold observe at q
  rw [ip,stack] at q
  exact ⟨out,p.trans q,live,rfl,rfl,saved,rfl,rfl⟩

end Quic.MaybeKeyUpdate.X86_64
