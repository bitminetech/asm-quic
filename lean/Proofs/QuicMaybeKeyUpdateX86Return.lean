import Expected.QuicMaybeKeyUpdateX86Outcome
import Proofs.QuicMaybeKeyUpdateX86TimerPost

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
set_option maxHeartbeats 280000
attribute [local irreducible] Post
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


open Quic.PhaseStart.X86_64 (Runs runTimer)

def front (base : Val) (s : Cpu) :=
  decisionLog base s.regs.rbx s.regs.r15 (control s) ++
    [⟨base+79,5,[(.write,inner s,8)]⟩]

def shortLog (base : Val) (s : Cpu) :=
  decisionLog base s.regs.rbx s.regs.r15 (control s) ++ exitLog base s.regs.rsp

theorem bounded (base : Val) (s : Cpu) :
    (decisionLog base s.regs.rbx s.regs.r15 (control s)).length ≤ 18 := by
  unfold decisionLog configLog
  simp only [List.length_append,List.length_cons,List.length_nil]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil]
  all_goals decide

theorem skip (e : Start base s) (no : ¬due (control s)) :
    Run os base s (.skip (shortLog base s)) := by
  obtain ⟨t,p,r⟩ := decision e
  rw [if_neg no] at r
  have safe : Safe base s t := by intro a _ _ _;rw [r.memory]
  obtain ⟨u,q,live,pc,sp,saved,mem,_⟩ := finish e r.pc r.live r.stack r.saved safe
  have same := mem.trans r.memory
  have path : Path base s (shortLog base s) u := p.trans q
  change ¬due (control s) ∧ (shortLog base s).length ≤ 20 ∧
    ∃ out, Path base s (shortLog base s) out ∧ out.mem = s.mem ∧ Result base s out
  refine ⟨no,?_,u,path,same,live,pc,sp,saved,?_⟩
  · have := bounded base s
    rw [shortLog,List.length_append,show (exitLog base s.regs.rsp).length = 2 by rfl];omega
  · exact unchanged (p:=pointers base s) (st:=s.regs.r15) (m:=s.mem.read) (t:=u.mem.read)
      (lo:=bottom s) (n:=1872) (fun x _ => by rw [same]) no

theorem prepare (e : Entry os base s) (yes : due (control s)) :
    ∃ t, Path base s (front base s) t ∧ Started base s t ∧
      Quic.KeyUpdate.X86_64.Entry (updatePC base) t ∧
      Quic.KeyUpdate.X86_64.Grants os (updatePC base) t := by
  obtain ⟨a,p,r⟩ := decision e.toStart
  rw [if_pos yes] at r
  obtain ⟨t,q,h,g⟩ := enter e r
  exact ⟨t,p.trans q,h,g⟩

theorem resolve (e : Start base s) (yes : due (control s)) (r : Started base s t)
    (h : Changed base s t u) (c : Called base s u v) {l} (w : Runs (timerPC base) v x l) :
    ∃ out, Path base x (exitLog base s.regs.rsp) out ∧ out.regs.rax = 0 ∧ Result base s out := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,live,ok,saved,_,mem⟩ := w
  have stack : x.regs.rsp = s.regs.rsp-8 := by
    rw [sp,c.stack,inner,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have timer : Timer (bottom s) 1864 s.regs.rbx s.regs.r15 v.mem.read x.mem.read := by
    rw [mem];exact c.timer e
  have safe : Safe base s x := fun a f z off => (timer.frame a f off).trans (c.frame a f z)
  have regs : nonvolatile x = nonvolatile s := saved.trans c.saved
  obtain ⟨out,p,run,ip,stk,nv,same,ra⟩ := finish e (pc.trans c.link) live stack regs safe
  refine ⟨out,p,ra.trans ok,run,ip,stk,nv,?_⟩
  rw [same]
  exact applied (p:=pointers base s) e.layout yes
    (fun a f => r.frame a (fun j => f (widen (by decide) j)))
    (fun a j => widen (by decide) j) h.rotated
    (v:=v.mem.read) (fun a f => c.middle a (fun j => f (widen (by decide) j)))
    ⟨timer.first,timer.untilEq,fun a f => timer.frame a (fun j => f (widen (by decide) j))⟩

end Quic.MaybeKeyUpdate.X86_64
