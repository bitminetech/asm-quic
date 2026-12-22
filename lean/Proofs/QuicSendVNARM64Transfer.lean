import Proofs.QuicSendVNARM64Resume
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

variable {src : Address} {n : Nat} {before : View}

theorem transfer31 (e : Entry os base s) (h : At base s t 124 before)
    (dst : reg t 0 = offset (data s).slot k) (sr : reg t 1 = src)
    (amt : reg t 2 = BitVec.ofNat 64 n) (slot : reg t 22 = (data s).slot)
    (al : alignedPair (offset (data s).slot k) src) (g : Range s src k n) (source : Readable s.mem src n) :
    ∃ a b u, Path base t (saveLog base (stack s) 31 ++ testLog base 34 ++ enterLog base 37) a ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s src k n) a b ∧
      Path base b (resumeLog base (stack s) 39) u ∧
      At base s u 212 before ∧ reg u 0 = offset (offset (data s).slot k) n ∧
      reg u 22 = (data s).slot ∧ reg u 24 = reg t 24 ∧
      collect u.mem.read8 (offset (data s).slot k) n = collect s.mem.read8 src n ∧
      Changed (stackFree s) (offset (data s).slot k) n t.mem.read8 u.mem.read8 := by
  obtain ⟨w,p,save⟩ := saveAt e h (i:=31) (by decide)
  obtain ⟨v,q,test⟩ := branchAt e save.atSite (i:=34) (by decide) true
    (by rw [save.dst,save.src,dst,sr,decide_eq_true al])
  obtain ⟨a,j,call,r24,mem⟩ := enter37 e test.atSite (k:=k) (src:=src) (n:=n)
    (test.dst.trans (save.dst.trans dst)) (test.src.trans (save.src.trans sr))
    (test.slot.trans (save.slot.trans slot)) (by rw [test.same,save.count,amt])
  obtain ⟨b,r,post,post22,post24,copy,bytes,keep⟩ := copied e call g source
  obtain ⟨u,f,out,finish,end22,end24,same⟩ := resume e post (i:=39) (by decide)
  refine ⟨a,b,u,(p.trans q).trans j,r,f,out,?_,end22.trans post22,
    end24.trans (post24.trans (r24.trans (test.body.trans save.body))),?_,?_⟩
  · rw [finish,keep,mem,test.same,save.finish,dst,amt];rfl
  · rw [same,bytes]
  · intro x free sep
    rw [same,copyOutside copy sep,mem,test.same]
    simp only [Memory.read8,save.same x free]

theorem transfer91 (e : Entry os base s) (h : At base s t 364 before)
    (dst : reg t 0 = offset (data s).slot k) (sr : reg t 1 = src)
    (amt : reg t 2 = BitVec.ofNat 64 n) (slot : reg t 22 = (data s).slot)
    (al : alignedPair (offset (data s).slot k) src) (g : Range s src k n) (source : Readable s.mem src n) :
    ∃ a b u, Path base t (saveLog base (stack s) 91 ++ testLog base 94 ++ enterLog base 97) a ∧
      Quic.Copy.ARM64.Executes (copyPC base) (copyLog base s src k n) a b ∧
      Path base b (resumeLog base (stack s) 99) u ∧
      At base s u 452 before ∧ reg u 0 = offset (offset (data s).slot k) n ∧
      reg u 22 = (data s).slot ∧ reg u 24 = reg t 24 ∧
      collect u.mem.read8 (offset (data s).slot k) n = collect s.mem.read8 src n ∧
      Changed (stackFree s) (offset (data s).slot k) n t.mem.read8 u.mem.read8 := by
  obtain ⟨w,p,save⟩ := saveAt e h (i:=91) (by decide)
  obtain ⟨v,q,test⟩ := branchAt e save.atSite (i:=94) (by decide) true
    (by rw [save.dst,save.src,dst,sr,decide_eq_true al])
  obtain ⟨a,j,call,r24,mem⟩ := enter97 e test.atSite (k:=k) (src:=src) (n:=n)
    (test.dst.trans (save.dst.trans dst)) (test.src.trans (save.src.trans sr))
    (test.slot.trans (save.slot.trans slot)) (by rw [test.same,save.count,amt])
  obtain ⟨b,r,post,post22,post24,copy,bytes,keep⟩ := copied e call g source
  obtain ⟨u,f,out,finish,end22,end24,same⟩ := resume e post (i:=99) (by decide)
  refine ⟨a,b,u,(p.trans q).trans j,r,f,out,?_,end22.trans post22,
    end24.trans (post24.trans (r24.trans (test.body.trans save.body))),?_,?_⟩
  · rw [finish,keep,mem,test.same,save.finish,dst,amt];rfl
  · rw [same,bytes]
  · intro x free sep
    rw [same,copyOutside copy sep,mem,test.same]
    simp only [Memory.read8,save.same x free]

end Quic.SendVN.ARM64
