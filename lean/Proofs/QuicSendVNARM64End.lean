import Expected.QuicSendVNARM64Log
import Proofs.QuicSendVNARM64Finish
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


open Quic.Copy.ARM64 (expectedTrace loopTrace coreTrace chunkWidth)

theorem loopBytes (base dst src : Address) (n : Nat) :
    (loopTrace base dst src n false).length = 5*n+3 := by
  induction n generalizing dst src with
  | zero => rw [loopTrace];rfl
  | succ n ih =>
    rw [loopTrace,if_pos (by change 1 ≤ n+1;omega)]
    simp only [List.length_append,show chunkWidth false = 1 by rfl,Nat.add_sub_cancel,ih]
    simp [coreTrace];omega

theorem loopWords (base dst src : Address) (n : Nat) :
    (loopTrace base dst src n true).length = 6*(n/8)+5*(n%8)+5 := by
  induction n using Nat.strongRecOn generalizing dst src with
  | ind n ih =>
    rw [loopTrace]
    by_cases h : 8 ≤ n
    · rw [if_pos (show chunkWidth true ≤ n from h)]
      simp only [List.length_append,show chunkWidth true = 8 by rfl,ih (n-8) (by omega)]
      simp [coreTrace];omega
    · rw [if_neg (show ¬chunkWidth true ≤ n from h)]
      simp [loopBytes];omega

theorem copyLength (base : Address) (s : State) (src : Address) (k n : Nat) :
    (copyLog base s src k n).length = 6*(n/8)+5*(n%8)+6 := by
  simp [copyLog,expectedTrace,loopWords]

def tailLog (base : Address) (s : State) : TailLog :=
  if alignedDest (data s) then
    .callCopy (beforeLog base (stack s) (reg s 0) (data s))
      (copyLog base s (data s).dcid (71+(data s).s) (data s).d)
      (afterLog base (stack s) (data s))
  else .inlineCopy (directLog base (stack s) (reg s 0) (data s))

theorem ended (e : Entry os base s) (h : Drawn base s t) :
    Ended base s t (tailLog base s) := by
  have d := e.geometry.dBound
  have c := e.geometry.sBound
  unfold tailLog
  split
  · rename_i al
    obtain ⟨a,b,u,p,copy,q,out⟩ := indirect e h al
    refine ⟨u,out,a,b,p,?_,copy,?_,q,?_⟩
    · simp [beforeLog,firstLog,localLog,testLog,leadLog,sizeLog,saveLog,enterLog];omega
    · rw [copyLength];omega
    · simp [afterLog,resumeLog,finalLog,endLog,restoreLog]
  · rename_i al
    obtain ⟨u,p,out⟩ := direct e h al
    refine ⟨u,out,p,?_⟩
    simp [directLog,firstLog,localLog,testLog,leadLog,sizeLog,saveLog,finalLog,endLog,restoreLog];omega

def setupLog (base : Address) (s : State) :=
  checkLog base ++ (socketLog base (stack s) (pointers s) (data s) ++
    routeLog base (stack s))

def addressLog (base : Address) (s : State) := copyLog base s ((pointers s).event+24) 24 32

def randomLog (base : Address) (s : State) :=
  resumeLog base (stack s) 39 ++ drawLog base (data s).slot

def successLog (base : Address) (s : State) (pre : List Event) (rounds : List Quic.Random.ARM64.Round)
    (post : List Event) : SuccessLog :=
  ⟨setupLog base s,addressLog base s,randomLog base s,pre,rounds,post,tailLog base s⟩

theorem sameSuccess (p : Public s t) (base : Address) (pre rounds post) :
    successLog base s pre rounds post = successLog base t pre rounds post := by
  have hdr : (reg s 0) = (reg t 0) := congrArg Pointers.header p.2.1
  simp only [successLog,setupLog,addressLog,randomLog,tailLog,copyLog,stack,
    hdr,p.1,p.2.1,p.2.2.1]

def Approached (base : Address) (s u v : State) :=
  ∃ a b, Path base u (setupLog base s) a ∧
    Quic.Copy.ARM64.Executes (copyPC base) (addressLog base s) a b ∧
    Path base b (randomLog base s) v ∧ Drawing base s v

theorem approach (e : Entry os base s) (h : Prepared base s t) (r : Returned base s u)
    (done : Quic.Action.Registered.Completed (keyAt base s) 1 t.mem.read8 u.mem.read8)
    (fit : (keyAt base s).fits) :
    ∃ v, Approached base s u v := by
  obtain ⟨w,q,at88,amount⟩ := proceed e h r done fit
  obtain ⟨y,z,at112,ptr,sock⟩ := socket e at88 amount
  obtain ⟨a,b,c,f,copy,j,at212,slot,bytes⟩ := route e at112 ptr sock
  obtain ⟨v,g,entry⟩ := draw e at212 slot bytes
  exact ⟨v,a,b,q.trans (z.trans f),copy,j.trans g,entry⟩

theorem Approached.drawing (h : Approached base s t u) : Drawing base s u := by
  obtain ⟨_,_,_,_,_,a⟩ := h
  exact a

theorem Approached.sent {v : State} {pre rounds post}
    (h : Approached base s t u) (e : Entry os base s)
    (call : Quic.Random.ARM64.CallRun (randomPC base) (disp os) u pre rounds post v)
    (out : Drawn base s v) : Sent os base s t (successLog base s pre rounds post) := by
  obtain ⟨a,b,p,q,r,entry⟩ := h
  refine ⟨a,b,u,v,p,?_,q,?_,r,?_,call,?_,ended e out⟩
  · simp [successLog,setupLog,checkLog,socketLog,routeLog,testLog,saveLog,enterLog]
  · simp [successLog,addressLog,copyLength]
  · simp [successLog,randomLog,resumeLog,drawLog]
  · obtain ⟨_,_,_,_,_,len,_⟩ := call
    change rounds.length = 1
    rw [len,entry.countNat]

#print axioms Approached.sent
end Quic.SendVN.ARM64
