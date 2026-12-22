import Proofs.QuicPeerIDOkX86Finish
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

set_option linter.unusedSimpArgs false

def recordLog (base : Val) (s : Cpu) (q : Bool) (body : List Crypto.X86_64.Event) (f : Cpu) : Log :=
  ⟨startLog base s q, copyLog base s q,
    if q then backShortLog base s else backLongLog base s ++ enterLog base s, body,
    if q then argsLog base s else ⟨base+286,6,[]⟩ :: argsLog base s,
    comparison base f, finishLog base s⟩

theorem record_eq {s' t' : Cpu} {xs ys : List Crypto.X86_64.Event} (pub : Public s s')
    (h : Args base s t) (g : Args base s' t') (sha : xs = ys) (q : Bool) :
    recordLog base s q xs t = recordLog base s' q ys t' := by
  have same := comparison_eq pub h g
  obtain ⟨sp,ptr,_,len,_⟩ := pub
  simp only [recordLog,startLog,prefixLog,spillAddress,stageLog,callLog,
    copyLog,dest,host,backShortLog,backLongLog,enterLog,argsLog,finishLog,loc,buf,sha,same,sp,ptr,len]

theorem shortRun (e : Entry win base s) (small : size s ≤ 42) :
    ∃ f, Args base s f ∧ Run win base s (recordLog base s true [] f) := by
  obtain ⟨a,b,p,n,r,k,h⟩ := startRun (q:=true) e (by simp [small])
  obtain ⟨c,path,w⟩ := backShort e h
  obtain ⟨f,call,t⟩ := args e w
  obtain ⟨g,exec,bound,d⟩ := transfer e t
  obtain ⟨out,last,ret⟩ := finish e d
  refine ⟨f,t,a,b,c,c,f,g,out,p,n,r,k,path,?_,?_,call,?_,exec,bound,last,rfl,ret⟩
  · exact (by decide : 5 ≤ 9)
  · rw [if_pos small];exact ⟨rfl,rfl⟩
  · exact (by decide : 10 ≤ 11)

def ToHash (win : Bool) (base : Val) (s c : Cpu) :=
  Entered win base s c ∧
  ∃ a b, Path base s (startLog base s false) a ∧ (startLog base s false).length ≤ 32 ∧
    Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s false) a b ∧
    (copyLog base s false).length ≤ 132 ∧
    Path base b (backLongLog base s ++ enterLog base s) c

theorem toHash (e : Entry win base s) (long : ¬size s ≤ 42) :
    ∃ c, ToHash win base s c := by
  obtain ⟨a,b,p,n,r,k,h⟩ := startRun (q:=false) e (by simp [long])
  obtain ⟨v,back,j⟩ := backLong e h
  obtain ⟨c,call,w⟩ := enter e j
  exact ⟨c,w,a,b,p,n,r,k,back.trans call⟩

theorem longRun {c : Cpu} (e : Entry win base s) (long : ¬size s ≤ 42)
    (head : ToHash win base s c) :
    ∃ f, Args base s f ∧ Run win base s (recordLog base s false (events (shaPC win base) c) f) := by
  obtain ⟨w,a,b,p,n,r,k,path⟩ := head
  obtain ⟨d,obs,retAt,len,u,resume,j⟩ := middle e w long
  obtain ⟨f,call,t⟩ := args e j
  obtain ⟨g,exec,bound,y⟩ := transfer e t
  obtain ⟨out,last,ret⟩ := finish e y
  refine ⟨f,t,a,b,c,d,f,g,out,p,n,r,k,path,?_,?_,resume.trans call,?_,exec,bound,last,rfl,ret⟩
  · exact (by decide : 8 ≤ 9)
  · rw [if_neg long];exact ⟨obs,retAt,len⟩
  · exact (by decide : 11 ≤ 11)

theorem equal (win : Bool) (base : Val) : EqualAt win base := by
  intro s t e e' pub
  have len := pub.2.2.2.1
  by_cases small : size s ≤ 42
  · obtain ⟨f,h,r⟩ := shortRun e small
    obtain ⟨g,k,r'⟩ := shortRun e' (by rw [← len];exact small)
    exact ⟨_,r,(record_eq pub h k (xs:=[]) rfl true).symm ▸ r'⟩
  · have large : ¬size t ≤ 42 := by rw [← len];exact small
    obtain ⟨a,ha⟩ := toHash e small
    obtain ⟨b,hb⟩ := toHash e' large
    have same := sameEvents ha.1 hb.1 pub
    obtain ⟨f,h,r⟩ := longRun e small ha
    obtain ⟨g,k,r'⟩ := longRun e' large hb
    exact ⟨_,r,(record_eq pub h k same false).symm ▸ r'⟩

#print axioms equal
end Quic.PeerIDOk.X86_64
