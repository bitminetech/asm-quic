import Proofs.QuicRandomRISCV64Round
import Proofs.QuicRandomRISCV64Restore


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

def endLog (base sp : Address) := [quiet base 32] ++ restoreLog base sp

theorem finish {log} (e : Entry p base s perm) (start : Path base s (pre base s) z)
    (count : rd p z (counter s) = rd p s (counter s))
    (run : (model p base s).Result 0 (size s) z log t) :
    Run p base s (pre base s) log (endLog base (stack s)) := by
  have hd : Head p base s (0+size s) 0 t := run.done
  have pair := hd.test e
  simp only [if_true] at pair
  have written : Written p base s t (jumped t (offset base 36) (offset base 188)) :=
    ⟨pair.2,(show HasWord t 2 (stack s) from hd.sp).jump,hd.slots,rfl⟩
  obtain ⟨out,path,pc,sp,regs,mem,frame⟩ := restorePath e written
  refine ⟨z,t,out,start,rfl,run.run,run.rounds,pair.1.trans path,rfl,pc,sp,regs,?_,frame⟩
  have same : view p out = view p t := by unfold view;rw [mem]
  have words : rd p out = rd p t := by unfold rd;rw [same]
  refine ⟨?_,?_,keySame e frame⟩
  · rw [same,show rd p s (key s+32) = rd p z (counter s) from count.symm]
    have bytes := run.output
    simp only [Loop.segment,model,Nat.zero_add] at bytes
    exact bytes
  · rw [words,show rd p s (key s+32) = rd p z (counter s) from count.symm]
    exact run.counter

theorem equal (base : Address) : EqualAt base := by
  intro p s t r q e f pub
  obtain ⟨a,before,h,ct⟩ := beginPath e
  obtain ⟨b,before',g,ct'⟩ := beginPath f
  have sizeEq := pub.2.2.2.2
  rw [← sizeEq] at g
  have step : ∀ off n x y, 0 < n → Head p base s off n x → Head p base t off n y →
      ∃ ev u v, (model p base s).One off n x ev u ∧ (model p base t).One off n y ev v := by
    intro off n x y pos l k
    obtain ⟨i,path,first⟩ := enter e l pos
    obtain ⟨j,path',second⟩ := enter f k pos
    obtain ⟨u,left⟩ := middle e first
    obtain ⟨v,right⟩ := middle f second
    obtain ⟨z,one⟩ := nextRound e l path first left
    obtain ⟨w,two⟩ := nextRound f k path' second right
    rw [← sameTrace e f first second pub,← roundPublic pub] at two
    exact ⟨_,z,w,one,two⟩
  obtain ⟨log,x,y,left,right⟩ := Loop.paired (m:=model p base s) (l:=model p base t)
    (off:=0) (n:=size s) (s:=a) (t:=b) step h g
  refine ⟨_,_,_,finish e before ct left,?_⟩
  rw [sizeEq] at right
  unfold pre stack
  rw [pub.1]
  exact finish f before' ct' right

#print axioms equal
end Quic.Random.RISCV64
