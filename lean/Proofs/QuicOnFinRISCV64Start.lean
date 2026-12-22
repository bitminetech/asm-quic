import Proofs.QuicOnFinRISCV64Dig

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (macPC base)
  ra : t.regs.get? .x1 = some (offset base 66)
  frame : Frame s t (writes p s)
  sp : HasWord t 2 (stack s)
  arg : HasWord t 19 (wire s)
  tlsPtr : HasWord t 18 (tls s)
  init : Native.Initialized t
  slots : Slots p s t
  data : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt
  key : HasWord t 10 (secret s)
  output : HasWord t 11 (slot s 14)
  word0 : HasWord t 20 (rd p s (part s 0))
  word1 : HasWord t 21 (rd p s (part s 8))
  word2 : HasWord t 22 (rd p s (part s 16))
  word3 : HasWord t 23 (rd p s (part s 24))

def front (base : Address) (s : RAMMachine) :=
  testLog base s ++ [touch base 42 false (part s 0) 8,
    touch base 46 false (part s 8) 8,
    touch base 50 false (part s 16) 8,
    touch base 54 false (part s 24) 8,
    quiet base 58,quiet base 60,quiet base 62]

theorem launch (e : Entry p base s perm) (ok : Quic.OnFin.length (pointers base s) = 32) :
    ∃ t, Path base s (front base s) t ∧ Ready p base s t := by
  obtain ⟨a,run,h⟩ := test e
  rw [if_pos ok] at h
  have f0 := h.pos
  have ptr0 := h.tlsPtr
  obtain ⟨p0,f1⟩ := loadPart e f0 ptr0 h.data 20 (valid _ (by decide)) 0 (by decide)
    (by decide) 616 site42 (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp only [observe,touch,value18 ptr0];simp [part,offset,BitVec.add_assoc])
  have ptr1 := carried f1 ptr0 (by decide)
  obtain ⟨p1,f2⟩ := loadPart e f1 ptr1 h.data 21 (valid _ (by decide)) 8 (by decide)
    (by decide) 624 site46 (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp only [observe,touch,value18 ptr1];simp [part,offset,BitVec.add_assoc])
  have ptr2 := carried f2 ptr1 (by decide)
  obtain ⟨p2,f3⟩ := loadPart e f2 ptr2 h.data 22 (valid _ (by decide)) 16 (by decide)
    (by decide) 632 site50 (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp only [observe,touch,value18 ptr2];simp [part,offset,BitVec.add_assoc])
  have ptr3 := carried f3 ptr2 (by decide)
  obtain ⟨p3,f4⟩ := loadPart e f3 ptr3 h.data 23 (valid _ (by decide)) 24 (by decide)
    (by decide) 640 site54 (by rw [part,offset,BitVec.add_assoc];rfl)
    (by simp only [observe,touch,value18 ptr3];simp [part,offset,BitVec.add_assoc])
  have ptr4 := carried f4 ptr3 (by decide)
  obtain ⟨p4,f5⟩ := f4.addReg e (zero _) (carried f4 (carried f3 (carried f2 (carried f1 (h.key) (by decide)) (by decide)) (by decide)) (by decide))
    (.inl rfl) (.inr (valid 12 (by decide))) 10 (valid 10 (by decide)) site58
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p4 f5
  have sp := carried f5 (carried f4 (carried f3 (carried f2 (carried f1 (h.sp) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
  obtain ⟨p5,f6⟩ := f5.addi e sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 112 site60
  have pc : offset base 62 + (-9662 : BitVec 21).signExtend 64 = macPC base := by
    rw [offset,BitVec.add_assoc,macPC,BitVec.sub_eq_add_neg];rfl
  have al : (macPC base).toNat % 2 = 0 := by
    have := e.aligned
    rw [macPC,BitVec.toNat_sub]
    simp;omega
  obtain ⟨p6,entry,ra,f⟩ := f6.call e (-9662) site62 pc al
  exact ⟨_,run.trans (p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6))))))),entry,ra,f,
    (carried f6 (sp) (by decide)).call (by decide),
    (carried f6 (carried f5 (carried f4 (carried f3 (carried f2 (carried f1 (h.arg) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried f6 (carried f5 (ptr4) (by decide)) (by decide)).call (by decide),
    initializedCall  (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet (initializedSet h.init)))))),
    h.slots,h.data,
    (carried f6 (written f5 (by decide)) (by decide)).call (by decide),
    (written f6 (by decide)).call (by decide),
    (carried f6 (carried f5 (carried f4 (carried f3 (carried f2 (written f1 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried f6 (carried f5 (carried f4 (carried f3 (written f2 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried f6 (carried f5 (carried f4 (written f3 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide),
    (carried f6 (carried f5 (written f4 (by decide)) (by decide)) (by decide)).call (by decide)⟩

#print axioms launch

end Quic.OnFin.RISCV64
