import Proofs.QuicHkdfExtractRISCV64Return
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Crypto.HKDFSHA256.RISCV64 (extract)
open Native (Match)
variable {c d : CPU}

open Crypto.HKDFSHA256.RISCV64 (events)

theorem protectedByte (e : Entry p base s perm) (frame : Frame s u (writes p s))
    (m : ¬ within (bottom s) 1312 a) (n : ¬ within (pointers s).dst 32 a) :
    (view p u).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply frame.2
  intro hit
  have outside (b : Addr) (k : Nat) (endOk : b.toNat + k ≤ 2^64) (away : ¬ within b k a)
      (owned : owns p b k (p.physical a).toNat) : False := by
    obtain ⟨j,hj,eq⟩ := owned
    have loc := e.unique a (b + BitVec.ofNat 64 j) hit (BitVec.toNat_inj.mp eq.symm)
    apply away
    rw [loc]
    unfold within
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact hit.elim (outside _ _ (total e).fits m) (outside _ _ e.buffers.dst n)

def transcript (p : Placement) (base : Address) (s t : RAMMachine)
    (perm : Native.Rights) (xs : List (List Access)) : Trace :=
  ⟨startLog base s,events (hmacPC base) (cpu p base t perm) xs,restoreLog base (stack s)⟩

theorem complete (e : Entry p base s perm) (before : Path base s (startLog base s) t)
    (g : Entered p base s t) :
    ∃ xs, Inner (hmacPC base) (cpu p base t perm) (salt p s) (ikm p s) xs ∧
      Executes p base s perm (transcript p base s t perm xs) := by
  have lease := e.lease _ g.frame
  obtain ⟨d,xs,u,body,matchOut,_,grants,run,inner,bound,eff⟩ :=
    child lease.environment lease.fetch (matched g) (loaded e g) (ready e g)
  obtain ⟨done,result⟩ := writtenBack e g matchOut run inner eff
  obtain ⟨out,after,pc,sp,saved,status,mem,frame⟩ := restorePath e done
  refine ⟨xs,inner,t,u,out,before,body,grants,after,⟨pc,sp,saved,status,frame,?_,
    fun _ m n => protectedByte e frame m n⟩,startLength _ _,bound,rfl⟩
  intro i
  refine (result i).trans (congrArg (fun v => some (UInt8.ofBitVec v)) ?_)
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  exact congrArg (fun m => m[(p.physical (atByte (pointers s).dst i.val)).toNat]?) mem.symm

theorem equal (p : Placement) (base : Address) : EqualAt p base := by
  intro s t l r e f pub
  obtain ⟨a,head,g⟩ := start e
  obtain ⟨b,other,h⟩ := start f
  obtain ⟨xs,first,left⟩ := complete e head g
  obtain ⟨ys,second,right⟩ := complete f other h
  have together : transcript p base s a l xs = transcript p base t b r ys := by
    have low : bottom t = bottom s := by rw [bottom,bottom,pub.1]
    have dst : (pointers t).dst = (pointers s).dst := (congrArg Inputs.dst pub.2.1).symm
    have prep := ready f h
    rw [low,dst] at prep
    have link := (reg1Eq g (matched (perm:=l) g)).trans (reg1Eq h (matched (perm:=r) h)).symm
    have eq := public_log (ready e g) prep link first second
    unfold transcript stack
    rw [startPublic pub,eq,pub.1]
  exact ⟨_,left,together.symm ▸ right⟩

#print axioms equal
end Quic.HkdfExtract.RISCV64
