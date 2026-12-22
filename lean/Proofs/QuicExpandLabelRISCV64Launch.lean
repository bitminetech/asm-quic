import Proofs.QuicExpandLabelRISCV64Header
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


local notation "expandRoutine" => Crypto.HKDFSHA256.RISCV64.expand

structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (routinePC base expandRoutine)
  frame : Frame s t (writes p s)
  held : Held (infoPtr s) p s t
  ra : HasWord t 1 (offset base 436)
  key : HasWord t 10 (slot s 14)
  msg : HasWord t 11 (slot s 21)
  len : HasWord t 12 (slot s 34)
  work : HasWord t 13 (slot s 35)
  out : HasWord t 14 (slot s 61)
  data : Packed p s t

def launchLog (base : Address) (s : RAMMachine) :=
  headerLog base s ++ [quiet base 422,
   quiet base 424,
   quiet base 426,
   quiet base 428,
   quiet base 430,quiet base 432]

theorem launch (e : Entry p base s perm) (pos : At p base s t 392)
    (h : Part p s t (infoLen s) (encode (parameters p s)))
    (last : HasWord t 10 (offset (stack s) (192+ infoLen s))) :
    ∃ u, Path base t (launchLog base s) u ∧ Entered p base s u := by
  obtain ⟨v,front,a422,h422,data⟩ := headerPath e pos h last
  obtain ⟨p422,a424⟩ := a422.addi e h422.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site422
  rw [show stack s + sign_extend (m:=64) (112 : BitVec 12) = offset (stack s) 112 from rfl] at p422 a424
  have h424 := heldSet a424 h422 (by decide)
  obtain ⟨p424,a426⟩ := a424.addi e h424.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 168 site424
  rw [show stack s + sign_extend (m:=64) (168 : BitVec 12) = offset (stack s) 168 from rfl] at p424 a426
  have h426 := heldSet a426 h424 (by decide)
  obtain ⟨p426,a428⟩ := a426.addi e h426.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 272 site426
  rw [show stack s + sign_extend (m:=64) (272 : BitVec 12) = offset (stack s) 272 from rfl] at p426 a428
  have h428 := heldSet a428 h426 (by decide)
  obtain ⟨p428,a430⟩ := a428.addi e h428.sp (.inr (valid 2 (by decide))) 13 (valid 13 (by decide)) 280 site428
  rw [show stack s + sign_extend (m:=64) (280 : BitVec 12) = offset (stack s) 280 from rfl] at p428 a430
  have h430 := heldSet a430 h428 (by decide)
  obtain ⟨p430,a432⟩ := a430.addi e h430.sp (.inr (valid 2 (by decide))) 14 (valid 14 (by decide)) 488 site430
  rw [show stack s + sign_extend (m:=64) (488 : BitVec 12) = offset (stack s) 488 from rfl] at p430 a432
  have h432 := heldSet a432 h430 (by decide)
  have loc : expandRoutine ∈ bodies := by simp [bodies]
  obtain ⟨p432,pc,ra,frame⟩ := a432.call e 63584 site432
    (by rw [routinePC,hmacPC,offset,offset,BitVec.add_assoc,BitVec.add_assoc];rfl)
    (e.routines expandRoutine loc).1
  exact ⟨_,front.trans ((p422.trans (p424.trans (p426.trans (p428.trans (p430))))).trans p432),pc,frame,h432.call,ra,
    (carried a432 (carried a430 (carried a428 (carried a426 (written a424 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a432 (carried a430 (carried a428 (written a426 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a432 (carried a430 (written a428 (by decide)) (by decide)) (by decide)).call (by decide),
    (carried a432 (written a430 (by decide)) (by decide)).call (by decide),
    (written a432 (by decide)).call (by decide),data.same rfl⟩

def startLog (base : Address) (s : RAMMachine) :=
  contextLog base s ++ launchLog base s

theorem start (e : Entry p base s perm) :
    ∃ t, Path base s (startLog base s) t ∧ Entered p base s t := by
  obtain ⟨v,q,pos,h,last⟩ := contextPath e
  obtain ⟨t,r,c⟩ := launch e pos h last
  exact ⟨t,q.trans r,c⟩

#print axioms start
end Quic.ExpandLabel.RISCV64
