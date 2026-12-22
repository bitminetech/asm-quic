import Proofs.QuicExpandLabelRISCV64Return
import Expected.QuicExpandLabelRISCV64Outcome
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


theorem protectedByte (e : Entry p base s perm) (frame : Frame s u (writes p s))
    (m : ¬ within (bottom s) 1520 a) (n : ¬ within (pointers s).dst (pointers s).length.toNat a) :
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
  exact hit.elim (outside _ _ (total e).fits m) (outside _ _ e.buffers.output.bound n)

def endLog (base : Address) (s : RAMMachine) :=
  [quiet base 436,quiet base 438,quiet base 440] ++
    (copyLog base (stack s) (stack s) (offset (stack s) 512) 442 (outOff s)
      (pointers s).length.toNat ++ restoreLog base (stack s))

theorem endArgs (e : Entry p base s perm) (a436 : At p base s t 436)
    (h : Held (infoPtr s) p s t) :
    ∃ u, Path base t [quiet base 436,quiet base 438,quiet base 440] u ∧
      CopyArgs (infoPtr s) p base (offset (stack s) 512) s u 442 (outOff s) (pointers s).length.toNat ∧
      view p u = view p t := by
  obtain ⟨p436,a438⟩ := a436.addReg e (zero _) h.dst (.inl rfl)
    (.inr (valid 23 (by decide))) 10 (valid 10 (by decide)) site436
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p436 a438
  have h438 := heldSet a438 h (by decide)
  obtain ⟨p438,a440⟩ := a438.addi e h438.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 512 site438
  have h440 := heldSet a440 h438 (by decide)
  obtain ⟨p440,a442⟩ := a440.addReg e (zero _) h440.length (.inl rfl)
    (.inr (valid 22 (by decide))) 12 (valid 12 (by decide)) site440
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p440 a442
  have h442 := heldSet a442 h440 (by decide)
  refine ⟨_,p436.trans (p438.trans p440),⟨a442,h442,?_,carried a442 (written a440 (by decide)) (by decide),?_⟩,rfl⟩
  · have dest : cursor (stack s) (outOff s) = (pointers s).dst := by
      have eq := outCursor s 0
      simpa [offset] using eq
    rw [dest]
    exact carried a442 (carried a440 (written a438 (by decide)) (by decide)) (by decide)
  · rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact written a442 (by decide)

theorem ended (e : Entry p base s perm) (g : Entered p base s t)
    {xs : List (List Access)}
    (r : Returned (scope p base s t perm) (bottom s) (cpu p base t perm) (parameters p s) t u xs d) :
    ∃ out, Path base u (endLog base s) out ∧ Exit p s out := by
  obtain ⟨site,h⟩ := resume e g r
  obtain ⟨v,q,args,same⟩ := endArgs e site h
  obtain ⟨w,l,copied⟩ := copy e (.inr (.inr (.inr rfl))) (outbound e) args
  have last := copied.last
  rw [outCursor] at last
  have written : Written p base s w := ⟨copied.pos,copied.held.sp,last,copied.held.slots⟩
  obtain ⟨out,pop,pc,sp,regs,status,mem,frame⟩ := restorePath e written
  refine ⟨out,q.trans (l.trans pop),pc,sp,regs,status,frame,?_,fun _ off dst => protectedByte e frame off dst⟩
  intro i hi
  have hit := copied.bytes i hi
  rw [outCursor,same,offsetPlus] at hit
  have src : offset (stack s) (512+ i) = atByte (bottom s) (1440+ i) := by
    rw [show 1440+ i = 928+(512+ i) by omega,← plus,stackAt];rfl
  rw [src] at hit
  have eq : view p out = view p w := by unfold view;rw [mem]
  rw [eq]
  exact (r.effect.result i hi).trans (congrArg (fun b => some (UInt8.ofBitVec b))
    (hit.trans (r.view.mirror _)).symm)

#print axioms ended
end Quic.ExpandLabel.RISCV64
