import Proofs.QuicMaybeKeyUpdateRISCV64TimerPost
import Expected.QuicMaybeKeyUpdateRISCV64Outcome

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

attribute [local irreducible] Post
open Quic.PhaseStart.RISCV64 (Runs)

def shortLog (p : Placement) (base : Address) (s : RAMMachine) :=
  pathLog p base s ++ restoreLog base (stack s)

theorem skip (e : Entry p base s perm) (no : ¬due (control p s)) :
    Run p base s perm (.skip (shortLog p base s)) := by
  obtain ⟨t,path,r,pos⟩ := decision e
  rw [if_neg no] at pos
  obtain ⟨out,q,pc,sp,saved,_,mem,f⟩ := restorePath (t:=t) e ⟨pos,r.sp,r.slots⟩
  refine ⟨no,?_,out,path.trans q,pc,sp,saved,f,?_⟩
  · have := bound p base s
    rw [shortLog,List.length_append,show (restoreLog base (stack s)).length = 15 by rfl];omega
  · have eq : view p out = view p t := by unfold view;rw [mem]
    rw [eq]
    exact Quic.MaybeKeyUpdate.unchanged (p:=pointers base s) (st:=statePtr s) (r.outside e) no

theorem active (e : Entry p base s perm) (gr : Grants p base s perm) (yes : due (control p s))
    (path : Path base s (front p base s) t) (r : Started p base s t) {log l}
    (exec : Quic.KeyUpdate.RISCV64.RunTo p (updatePC base) t u perm log)
    (h : Changed p base s t u) (q : Path base u (timerLog base) v)
    (c : Called p base s u v) (w : Runs (placement p) (timer base s v) x l) :
    Run p base s perm (.active (front p base s) log (timerLog base) l (restoreLog base (stack s))) := by
  obtain ⟨written,ok,post⟩ := c.written e gr h w
  obtain ⟨out,last,pc,sp,regs,ret,mem,f⟩ := restorePath e written
  refine ⟨yes,?_,rfl,rfl,t,u,v,x,out,path,exec,q,w,last,ret 0 ok,pc,sp,regs,f,?_⟩
  · have := bound p base s
    simp only [front,List.length_append,List.length_cons,List.length_nil]
    omega
  · have eq : view p out = view p x := by unfold view;rw [mem]
    rw [eq]
    have middle : Outside (bottom s) 2096 (view p u).byteAt (view p v).byteAt := by
      intro a _;unfold view;rw [c.mem]
    exact applied (p:=pointers base s) e.layout yes (r.toReady.outside e)
      (fun a j => by unfold within at *;omega) h.rotated middle post

theorem timerPair {s' t' u' v' : RAMMachine} {l j perm'}
    (c : Called p base s u v) (d : Called p base s' u' v')
    (e : Entry p base s perm) (f : Entry p base s' perm') (pub : Public p s s')
    (r : Started p base s t) (r' : Started p base s' t')
    (h : Changed p base s t u) (h' : Changed p base s' t' u')
    (a : Runs (placement p) (timer base s v) x l)
    (b : Runs (placement p) (timer base s' v') y j) : l = j := by
  obtain ⟨sp,connEq,st,_,_,time,_⟩ := pub
  obtain ⟨now,ws⟩ := c.public e r h
  obtain ⟨now',ws'⟩ := d.public f r' h'
  apply a.common b rfl connEq (congrArg (fun w : Address => w+208) st)
  · change stack s = stack s'
    rw [stack,stack,sp]
  · rw [now,now',time]
  · rw [ws,ws',time]

end Quic.MaybeKeyUpdate.RISCV64
