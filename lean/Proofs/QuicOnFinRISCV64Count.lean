import Proofs.QuicOnFinRISCV64Loop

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


def callLog (base : Address) (s : RAMMachine) :=
  [quiet base 112,quiet base 114,quiet base 116,touch base 120 true (slot s 22) 8,
    quiet base 122,quiet base 124,quiet base 126]

structure Counted (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 122
  saved : Staged p base s t 32
  left : HasWord t 10 (slot s 18)
  right : HasWord t 11 (slot s 14)
  size : rd p t (slot s 22) = 32

theorem saveCount (e : Entry p base s perm) (h : Loop p base s t 32) :
    ∃ u, Path base t [quiet base 112,quiet base 114,quiet base 116,touch base 120 true (slot s 22) 8] u ∧
      Counted p base s u := by
  have pos : At p base s t 112 := h.pos
  obtain ⟨p112,b⟩ := pos.addi e (zero _) (.inl rfl) 7 (valid 7 (by decide)) 0 site112
  have hb := stagedSet b h.saved (by decide)
  obtain ⟨p114,c⟩ := b.addi e hb.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 144 site114
  have hc := stagedSet c hb (by decide)
  obtain ⟨p116,d⟩ := c.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site116
  have hd := stagedSet d hc (by decide)
  have left := carried d (written c (by decide)) (by decide)
  have right := carried d (carried c (carried b h.output (by decide)) (by decide)) (by decide)
  obtain ⟨p120,f⟩ := d.store8 e hd.sp (written d (by decide))
    (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide))) 176 site120
    (d:=slot s 22) rfl (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs : ∀ q, HasWord q 2 (stack s) →
      observe (offset base 120) 120 q = touch base 120 true (slot s 22) 8 := by
    intro q sp
    simp [observe,touch,reg2 sp,slot,offset]
  rw [obs _ hd.sp] at p120
  have hf := Staged.storeCount (next:=offset base 122) e hd
  exact ⟨_,p112.trans (p114.trans (p116.trans p120)),f,hf,left.stored,right.stored,
    storedWord e (slotGrant e (by decide)) 32⟩

theorem stagedCall (h : Staged p base s t 32) : Staged p base s (called t x y) 32 :=
  ⟨⟨h.sp.call (by decide),h.slots,h.data,h.mac⟩,h.copied⟩

end Quic.OnFin.RISCV64
