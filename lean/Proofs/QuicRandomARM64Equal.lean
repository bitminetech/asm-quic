import Proofs.QuicRandomARM64Slow
import Proofs.QuicRandomARM64Fast
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {z v : State} {m l : Memory} {off n k i j : Nat} {x : Address}


variable {obs : List Crypto.ARM64.Imported.InstructionObservation}

def roundLog (base : Address) (s : State) (off n : Nat)
    (obs : List Crypto.ARM64.Imported.InstructionObservation) : Round :=
  if slow s off then
    ⟨inputLog base s ++ callLog base s,obs,selectLog base s ++ inlineLog base s off n,none,tailLog base⟩
  else
    ⟨inputLog base s ++ callLog base s,obs,selectLog base s ++ fastLog base,
      some (copyLog base s off n),resumeLog base s ++ tailLog base⟩

theorem roundPublic (pub : Public s t) : roundLog base s off n obs = roundLog base t off n obs := by
  simp only [roundLog,slow,selectLog,inlineLog,slowLog,wordsLog,bytesLog,wordLog,byteLog,copyLog,
    resumeLog,inputLog,callLog,counter,cursor,digestPtr,buf,pub.1,pub.2.1,pub.2.2.1]
  <;> rfl

theorem nextRound (e : Entry base delta s) (start : Head base s off n z) (pos : 0 < n)
    (prep : Path base delta z (inputLog base s ++ callLog base s) t) (h : Entered s z t base delta)
    (sha : HashRun (shaPC base delta) t obs u) :
    ∃ v, Pass base delta z (roundLog base s off n obs) v ∧
      Head base s (off+min 32 n) (n-min 32 n) v ∧ Emitted s z off n v.mem := by
  have span := makeSpan start e pos
  obtain ⟨b,sel,g⟩ := selectChunk e start (resumed e start.stable h sha)
  unfold roundLog
  cases mode : slow s off with
  | true =>
    obtain ⟨w,rep,sent⟩ := slowPath e span g mode
    obtain ⟨v,rest,head,done⟩ := tailPath e span sent
    exact ⟨v,⟨t,u,w,w,prep,rfl,sha,sel.trans rep,inlineLength _ _ _ _,rfl,rest,
      (by decide : 2 ≤ 4)⟩,head,done⟩
  | false =>
    obtain ⟨c,p,f⟩ := fastPath e g mode
    obtain ⟨d,w,copy,resume,sent⟩ := alignedPath e span f
    obtain ⟨v,rest,head,done⟩ := tailPath e span sent
    exact ⟨v,⟨t,u,c,d,prep,rfl,sha,sel.trans p,(by decide : 14 ≤ 176),copy,
      resume.trans rest,Nat.le_refl 4⟩,head,done⟩

theorem makeOne {ev : Round} (run : Pass base delta t ev v)
    (head : Head base s (off+min 32 n) (n-min 32 n) v) (out : Emitted s t off n v.mem) :
    (model base delta s).One off n t ev v := by
  refine ⟨run,head,out.count,fun i hi => congrArg UInt8.ofBitVec (out.kept i hi),?_⟩
  refine Eq.trans ?_ out.bytes
  apply List.map_congr_left
  intro i hi
  change UInt8.ofBitVec (v.mem.read8 (offset (dst s) (off+i))) =
    UInt8.ofBitVec (v.mem.read8 (offset (offset (dst s) off) i))
  rw [plus]

theorem pairedCall (base delta : Address) : Calls base delta := by
  intro s t e f pub
  apply completeCall e f pub
  intro off n a b pos sa tb
  obtain ⟨x,p,h⟩ := enter e sa pos
  obtain ⟨y,q,g⟩ := enter f tb pos
  obtain ⟨u,v,obs,left,right⟩ := hashEqual (setup e h) (setup f g) (sameInputs h g pub) h.size g.size
  obtain ⟨_,r,hu,eu⟩ := nextRound e sa pos p h left
  obtain ⟨_,z,hv,ev⟩ := nextRound f tb pos q g right
  rw [← roundPublic pub] at z
  exact ⟨_,_,_,makeOne r hu eu,makeOne z hv ev⟩

theorem equal (base delta : Address) : EqualAt base delta := by
  intro s t e f pub
  obtain ⟨before,body,after,u,v,left,right⟩ := pairedCall base delta s t e f pub
  exact ⟨before,body,after,left.toRun,right.toRun⟩

#print axioms pairedCall
#print axioms equal
end Quic.Random.ARM64
