import Proofs.QuicExpandLabelRISCV64Exit
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract.RISCV64 (Loaded)
local notation "expandRoutine" => Crypto.HKDFSHA256.RISCV64.expand
open Native (Match)
variable {c d : CPU}


theorem shortCopy (base sp : Address) (l : Address) (src : Address) (i off len : Nat) (h : len ≤ 32) :
    (copyLog base sp l src i off len).length ≤ 240 := by
  unfold copyLog
  split <;> simp only [spillLog,checkLog,fastLog,frontLog,coreLog,slowLog,testLog,
    List.length_append,List.length_cons,List.length_nil,byteLength,wordLength] <;> omega

theorem startLength (e : Entry p base s perm) : (startLog base s).length ≤ 792 := by
  have key := shortCopy base (stack s) (stack s) (pointers s).secret 68 136 32 (by decide)
  have lab := shortCopy base (stack s) (stack s) (pointers s).label 226 201 (labelLen s) e.labels
  have ctx := shortCopy base (stack s) (stack s) (pointers s).context 314 (192+(9+labelLen s+1)) (ctxLen s) e.contexts
  have init : (initLog base s).length = 30 := rfl
  have launch : (launchLog base s).length = 17 := rfl
  have text : (textLog base s).length = 12 := rfl
  have len : (lengthLog base s).length = 6 := rfl
  simp only [startLog,contextLog,labelLog,prefixLog,secretLog,List.length_append,
    List.length_cons,List.length_nil,init,launch,text,len]
  omega

theorem endLength (e : Entry p base s perm) : (endLog base s).length ≤ 488 := by
  have out := copyLength base (stack s) (stack s) (offset (stack s) 512) 442 (outOff s)
    (pointers s).length.toNat e.buffers.length
  have r : (restoreLog base (stack s)).length = 15 := rfl
  simp only [endLog,List.length_append,List.length_cons,List.length_nil,r]
  omega

def transcript (base : Address) (s : RAMMachine) (xs : List (List Access)) : Trace :=
  ⟨startLog base s,xs,endLog base s⟩

theorem publicLog (pub : Public p s t) (xs : List (List Access)) :
    transcript base s xs = transcript base t xs := by
  simp only [transcript,startLog,endLog,contextLog,labelLog,prefixLog,secretLog,initLog,saveLog,
    lengthLog,textLog,launchLog,headerLog,outOff,slot,stack,labelLen,ctxLen,pub.1,pub.2.1]

theorem complete (e : Entry p base s perm) (before : Path base s (startLog base s) t)
    (g : Entered p base s t) {xs : List (List Access)}
    (r : Returned (scope p base s t perm) (bottom s) (cpu p base t perm) (parameters p s) t u xs d)
    (bound : xs.length ≤ 90000) :
    Executes p base s perm (transcript base s xs) := by
  obtain ⟨out,after,post⟩ := ended e g r
  exact ⟨t,u,out,before,r.run,r.grants,after,post,startLength e,bound,endLength e⟩

theorem equal (p : Placement) (base : Address) : EqualAt p base := by
  intro s t l r e f pub
  obtain ⟨a,head,g⟩ := start e
  obtain ⟨b,other,h⟩ := start f
  have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
  have same : SameSize (parameters p s) (parameters p t) := by
    unfold parameters
    rw [pub.2.1];exact equal_size _ _ _
  have left := e.lease a g.frame
  have right := f.lease b h.frame
  have prep := ready f h
  rw [low] at prep
  have link := (reg1Eq g (matched (perm:=l) g)).trans (reg1Eq h (matched (perm:=r) h)).symm
  obtain ⟨c,d,xs,u,v,one,two,bound⟩ := sail left.environment left.fetch (matched g) (loaded e g)
    right.environment right.fetch (matched h) (loaded f h) (ready e g) prep same link
  rw [← low] at two
  exact ⟨_,complete e head g one bound,(publicLog (base:=base) pub xs).symm ▸ complete f other h two bound⟩

#print axioms equal
end Quic.ExpandLabel.RISCV64
