import Proofs.QuicMaybeKeyUpdateARM64TimerPost
import Expected.QuicMaybeKeyUpdateARM64Outcome

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 550000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

open Quic.PhaseStart.ARM64 (stackBase prefixMemory throughCallMemory expectedMemory nextPN snapshot ptoInputs Runs)
open Quic.PTOPeriodUncapped.ARM64 (ptr)
open Quic.TPWrite.ARM64.Access (store64)
open Quic.CrxTouches.Registered (read64)

attribute [local irreducible] Post

def shortLog (base : Address) (s : State) :=
  pathLog base s ++ restoreLog base (stack s)

theorem skip (e : Entry base s) (no : ¬due (control s)) :
    Run os base s (.skip (shortLog base s)) := by
  obtain ⟨t,p,r⟩ := decision e
  rw [if_neg no] at r
  have h : Written base s t :=
    ⟨r.pc,r.sp,r.live,r.keep e,r.image e,fun i hi => by rw [r.mem]⟩
  obtain ⟨u,q,mem,sp,pc,live,_,saved⟩ := restorePath e h
  have same := mem.trans r.mem
  have path : Path base s (shortLog base s) u := p.trans q
  refine ⟨no,?_,u,path,live,pc,sp,saved,?_⟩
  · have := bound base s
    rw [shortLog,List.length_append,show (restoreLog base (stack s)).length = 7 by rfl];omega
  · rw [same]
    exact unchanged (p:=pointers base s) (st:=reg s 27) (prefixOutside e) no

theorem active (e : Entry base s) (yes : due (control s)) (p : Path base s (front base s) t)
    (r : Started base s t) {log l}
    (exec : Quic.KeyUpdate.ARM64.RunTo os (updatePC base) t u log)
    (h : Changed base s t u) (q : Path base u (timerLog base) v)
    (c : Called base s u v) (w : Runs (timerPC base) v x l) :
    Run os base s (.active (front base s) log (timerLog base) l (restoreLog base (stack s))) := by
  obtain ⟨written,ok,timer⟩ := c.written e h w
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e written
  refine ⟨yes,?_,rfl,rfl,t,u,v,x,out,p,exec,q,w,last,ret.trans ok,live,pc,sp,regs,?_⟩
  · have := bound base s
    simp only [front,List.length_append,List.length_cons,List.length_nil]
    omega
  · rw [mem]
    have old : Outside (bottom s) 1920 s.mem.read8 t.mem.read8 := by
      rw [r.mem];exact prefixOutside e
    have middle : Outside (bottom s) 1920 u.mem.read8 v.mem.read8 := by rw [c.mem];exact fun _ _ => rfl
    exact applied (p:=pointers base s) e.layout yes old
      (fun a j => by unfold within at *;omega) h.rotated middle timer

theorem timerPair {s' t' u' v' : State} {l j} (c : Called base s u v) (d : Called base s' u' v')
    (e : Entry base s) (f : Entry base s') (pub : Public s s')
    (h : Changed base s t u) (h' : Changed base s' t' u')
    (a : Runs (timerPC base) v x l) (b : Runs (timerPC base) v' y j) : l = j := by
  obtain ⟨sp,conn,st,_,_,time,_⟩ := pub
  obtain ⟨now,ws⟩ := c.public e h
  obtain ⟨now',ws'⟩ := d.public f h'
  apply a.common b
  · rw [c.conn,d.conn,conn]
  · rw [c.now,d.now,st]
  · rw [c.sp,d.sp,stack,stack,sp]
  · rw [now,now',time]
  · rw [ws,ws',time]

end Quic.MaybeKeyUpdate.ARM64
