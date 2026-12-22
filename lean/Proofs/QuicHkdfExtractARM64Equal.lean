import Proofs.QuicHkdfExtractARM64End
import Proofs.QuicHkdfExtractARM64Bounds
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.HMACSHA256.ARM64 (routineAddress programAt localBodies shaAddress entry finish key EntryCode)
open Crypto.HKDFSHA256.ARM64 (extract extractProgram events)
open Crypto.ARM64.Imported (codeLoaded_of_cells program_code_length InstructionObservation)


def transcript (os : OS) (base : Address) (s t : State) (xs : List InstructionObservation) : Trace :=
  ⟨startLog base s,events (hmacPC (win os) base) t xs,popLog base s⟩

theorem complete (e : Entry os base s) (before : Outer (win os) base s (startLog base s) t)
    (h : Linked os base s t) :
    ∃ xs, Inner (hmacPC (win os) base) t (saltArg s) (ikmArg s) xs ∧
      Executes os base s (transcript os base s t xs) := by
  obtain ⟨u,xs,body,_,log,bound,eff⟩ := child h.prep
  obtain ⟨out,after,post⟩ := ended e h eff body.keeps
  exact ⟨xs,log,t,u,out,before,body,after,post,startBound base s,bound,rfl⟩

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  intro s t e f pub
  obtain ⟨a,head,h⟩ := stage e
  obtain ⟨b,other,r⟩ := stage f
  obtain ⟨xs,l,left⟩ := complete e head h
  obtain ⟨ys,u,right⟩ := complete f other r
  have together : transcript os base s a xs = transcript os base t b ys := by
    have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
    have dst : reg t 2 = reg s 2 := (congrArg Inputs.dst pub.2.1).symm
    have second := r.prep
    rw [low,dst] at second
    have eq := public_log h.prep second (h.link.trans r.link.symm) l u
    unfold transcript popLog stack
    rw [sameStart base pub,eq,pub.1]
  exact ⟨_,left,together.symm ▸ right⟩

#print axioms equal
end Quic.HkdfExtract.ARM64
