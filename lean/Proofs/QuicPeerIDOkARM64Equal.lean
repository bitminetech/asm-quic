import Proofs.QuicPeerIDOkARM64Finish
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

set_option linter.unusedSimpArgs false

def recordLog (base : Address) (s : State) (q : Bool) (body : List Crypto.ARM64.Imported.InstructionObservation) (f : State) : Log :=
  ⟨startLog base s q, copyLog base s q,
    if q then backShortLog base s else backLongLog base s ++ enterLog base s, body,
    if q then argsLog base s else ⟨base+320,4,[]⟩ :: argsLog base s,
    comparison base f, finishLog base s⟩

theorem record_eq {s' t' : State} {xs ys : List Crypto.ARM64.Imported.InstructionObservation} (pub : Public s s')
    (h : Args base s t) (g : Args base s' t') (sha : xs = ys) (q : Bool) :
    recordLog base s q xs t = recordLog base s' q ys t' := by
  have same := comparison_eq pub h g
  obtain ⟨sp,ptr,len,_,_⟩ := pub
  simp only [recordLog,startLog,pre,logShort,logLong,stack,stageLog,callLog,
    copyLog,dest,host,backShortLog,backLongLog,enterLog,argsLog,finishLog,loc,buf,sha,same,sp,ptr,len]

theorem shortRun (e : Entry base delta s) (small : size s ≤ 42) :
    ∃ f, Args base s f ∧ Run base delta s (recordLog base s true [] f) := by
  obtain ⟨a,b,p,n,r,k,h⟩ := startRun (q:=true) e (by simp [small])
  obtain ⟨c,path,w⟩ := backShort e h
  obtain ⟨f,call,t⟩ := args e w
  obtain ⟨g,exec,bound,d⟩ := transfer e t
  obtain ⟨out,last,ret⟩ := finish e d
  refine ⟨f,t,a,b,c,c,f,g,out,p,n,r,k,path,?_,?_,call,?_,exec,bound,last,rfl,ret⟩
  · exact (by decide : 4 ≤ 9)
  · rw [if_pos small];exact ⟨rfl,rfl⟩
  · exact (by decide : 9 ≤ 11)

def ToHash (base delta : Address) (s c : State) :=
  Entered s c base delta ∧
  ∃ a b, Path base delta s (startLog base s false) a ∧ (startLog base s false).length ≤ 32 ∧
    Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s false) a b ∧
    (copyLog base s false).length ≤ 646 ∧
    Path base delta b (backLongLog base s ++ enterLog base s) c

theorem toHash (e : Entry base delta s) (long : ¬size s ≤ 42) :
    ∃ c, ToHash base delta s c := by
  obtain ⟨a,b,p,n,r,k,h⟩ := startRun (q:=false) e (by simp [long])
  obtain ⟨v,back,j⟩ := backLong e h
  obtain ⟨c,call,w⟩ := enter e j
  exact ⟨c,w,a,b,p,n,r,k,back.trans call⟩

theorem longRun {c d : State} {obs : List Crypto.ARM64.Imported.InstructionObservation} (e : Entry base delta s) (long : ¬size s ≤ 42)
    (head : ToHash base delta s c) (run : HashRun (size s) (shaPC base delta) c obs d) :
    ∃ f, Args base s f ∧ Run base delta s (recordLog base s false obs f) := by
  obtain ⟨w,a,b,p,n,r,k,path⟩ := head
  obtain ⟨u,resume,j⟩ := resumed e w run long
  obtain ⟨f,call,t⟩ := args e j
  obtain ⟨g,exec,bound,y⟩ := transfer e t
  obtain ⟨out,last,ret⟩ := finish e y
  refine ⟨f,t,a,b,c,d,f,g,out,p,n,r,k,path,?_,?_,resume.trans call,?_,exec,bound,last,rfl,ret⟩
  · exact (by decide : 9 ≤ 9)
  · rw [if_neg long];exact run
  · exact (by decide : 10 ≤ 11)

theorem equal (base delta : Address) : EqualAt base delta := by
  intro s t e e' pub
  have len := pub.2.2.1
  by_cases small : size s ≤ 42
  · obtain ⟨f,h,r⟩ := shortRun e small
    obtain ⟨g,k,r'⟩ := shortRun e' (by rw [← len];exact small)
    exact ⟨_,r,(record_eq pub h k (xs:=[]) rfl true).symm ▸ r'⟩
  · have large : ¬size t ≤ 42 := by rw [← len];exact small
    obtain ⟨a,ha⟩ := toHash e small
    obtain ⟨b,hb⟩ := toHash e' large
    obtain ⟨u,v,obs,left,right⟩ := hashEqual (setup e ha.1) (setup e' hb.1)
      (sameInputs ha.1 hb.1 pub) ha.1.size (hb.1.size.trans len.symm)
    obtain ⟨f,h,r⟩ := longRun e small ha left
    rw [len] at right
    obtain ⟨g,k,r'⟩ := longRun e' large hb right
    exact ⟨_,r,(record_eq pub h k (xs:=obs) rfl false).symm ▸ r'⟩

#print axioms equal
end Quic.PeerIDOk.ARM64
