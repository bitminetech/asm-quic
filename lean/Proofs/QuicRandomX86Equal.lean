import Proofs.QuicRandomX86Copy
import Proofs.QuicRandomX86Slow
import Proofs.QuicRandomX86Finish
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

def roundLog (win : Bool) (base : Val) (s u : Cpu) (off n : Nat) : Round :=
  if slow s off then
    ⟨prepareLog base s,events (shaPC win base) u,selectLog base ++ repLog base s off n,none,tailLog base⟩
  else
    ⟨prepareLog base s,events (shaPC win base) u,selectLog base ++ fastLog base s,
      some (copyLog base s off n),resumeLog base s ++ tailLog base⟩

theorem roundPublic {s' t' u' : Cpu} (h : Entered win base s t u) (g : Entered win base s' t' u')
    (pub : Public s s') :
    roundLog win base s u off n = roundLog win base s' u' off n := by
  have eventEq := sameEvents h g pub
  have byteEq : byteEvent base s off = byteEvent base s' off := by
    funext i
    simp only [byteEvent,digestPtr,cursor,pub.1,pub.2.2.1]
  simp only [roundLog,eventEq,slow,prepareLog,inputLog,repLog,byteEq,fastLog,copyLog,resumeLog,
    counter,key,spillAddress,digestPtr,cursor,pub.1,pub.2.1,pub.2.2.1]
  rfl

theorem nextRound (e : Entry win base s) (start : Head base s off n t) (pos : 0 < n)
    (prep : Path base t (prepareLog base s) u) (h : Entered win base s t u) :
    ∃ v, Pass win base t (roundLog win base s u off n) v ∧
      Head base s (off+min 32 n) (n-min 32 n) v ∧ Emitted s t off n v.mem := by
  have span := makeSpan start e pos
  obtain ⟨a,sha,ret,len,hash⟩ := middle e start h
  obtain ⟨b,sel,g,branch⟩ := selectChunk e start hash
  unfold roundLog
  cases mode : slow s off with
  | true =>
    obtain ⟨w,rep,sent⟩ := slowPath e span g (branch.trans mode)
    obtain ⟨v,rest,head,done⟩ := tailPath e span sent
    refine ⟨v,⟨u,a,w,w,prep,rfl,sha,ret,len,sel.trans rep,?_,rfl,rest,by exact (by decide : 2 ≤ 5)⟩,head,done⟩
    change (selectLog base ++ repLog base s off n).length ≤ 48
    simp [selectLog,repLog] <;> omega
  | false =>
    obtain ⟨c,p,f⟩ := fastPath e g (branch.trans mode)
    obtain ⟨d,w,copy,resume,sent⟩ := alignedPath e span f mode
    obtain ⟨v,rest,head,done⟩ := tailPath e span sent
    exact ⟨v,⟨u,a,c,d,prep,rfl,sha,ret,len,sel.trans p,by exact (by decide : 15 ≤ 48),copy,resume.trans rest,by exact Nat.le_refl 5⟩,head,done⟩

theorem makeOne {ev : Round} (run : Pass win base t ev v)
    (head : Head base s (off+min 32 n) (n-min 32 n) v) (out : Emitted s t off n v.mem) :
    (model win base s).One off n t ev v := by
  refine ⟨run,head,out.count,fun i hi => congrArg UInt8.ofBitVec (out.kept i hi),?_⟩
  refine Eq.trans ?_ out.bytes
  apply List.map_congr_left
  intro i hi
  change UInt8.ofBitVec (v.mem.read (offset (dst s) (off+i))) =
    UInt8.ofBitVec (v.mem.read (offset (offset (dst s) off) i))
  rw [plus]

theorem pairedCall (win : Bool) (base : Val) : Calls win base := by
  intro s t e f pub
  apply completeCall e f pub
  intro off n a b pos sa tb
  obtain ⟨x,p,h⟩ := enter e sa pos
  obtain ⟨y,q,g⟩ := enter f tb pos
  obtain ⟨u,r,hu,eu⟩ := nextRound e sa pos p h
  obtain ⟨v,z,hv,ev⟩ := nextRound f tb pos q g
  rw [← roundPublic h g pub] at z
  exact ⟨_,_,_,makeOne r hu eu,makeOne z hv ev⟩

theorem equal (win : Bool) (base : Val) : EqualAt win base := by
  intro s t e f pub
  obtain ⟨before,body,after,u,v,left,right⟩ := pairedCall win base s t e f pub
  exact ⟨before,body,after,left.toRun,right.toRun⟩

#print axioms pairedCall
#print axioms equal
end Quic.Random.X86_64
