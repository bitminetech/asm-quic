import Proofs.QuicHpCoreRISCV64Output

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)


def finishLog (base : Address) (s : RAMMachine) :=
  [quiet base 76,touch base 78 false (slot s 22) 8,touch base 80 false (slot s 23) 8,
   touch base 82 true (mask s) 8,touch base 86 true (mask s+8) 8]

theorem commit (e : Entry p base s perm) (h : Returned p base s t) :
    ∃ u, Path base t (finishLog base s) u ∧ Written p base s u 0 ∧
      ∀ i : Fin 16, (view p u).byteAt (atByte (mask s) i.val) =
        (expected (pointers s) (view p s).byteAt)[i].toBitVec := by
  have dest : offset base 76 + sign_extend (m:=64) (14 : BitVec 13) = offset base 90 := by
    unfold offset;rw [BitVec.add_assoc];rfl
  obtain ⟨p76,a⟩ := h.pos.branch e h.status (.inr (valid 10 (by decide))) (zero _) (.inl rfl)
    .ne 14 site76 dest (by decide)
  change At p base s (skipped t (offset base 78)) 78 at a
  have sp := h.sp.skip (x:=offset base 78)
  have status := h.status.skip (x:=offset base 78)
  have dst := h.maskPtr.skip (x:=offset base 78)
  obtain ⟨p78,b⟩ := a.load8 e sp (.inr (valid 2 (by decide))) 5 (valid 5 (by decide))
    176 site78 (d:=slot s 22) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have sp' := carried b sp (by decide)
  obtain ⟨p80,c⟩ := b.load8 e sp' (.inr (valid 2 (by decide))) 6 (valid 6 (by decide))
    184 site80 (d:=slot s 23) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have dst' := carried c (carried b dst (by decide)) (by decide)
  have sp'' := carried c sp' (by decide)
  have ret := carried c (carried b status (by decide)) (by decide)
  have lo := carried c (written b (by decide)) (by decide)
  have hi := written c (by decide)
  obtain ⟨p82,d⟩ := c.store8 e dst' lo (.inr (valid 18 (by decide))) (.inr (valid 5 (by decide)))
    0 site82 (d:=offset (mask s) 0) rfl (maskGrant e (by decide) (by decide))
    (alignedOffset _ e.buffers.maskAligned _ (by decide))
  obtain ⟨p86,f⟩ := d.store8 e dst'.stored hi.stored (.inr (valid 18 (by decide))) (.inr (valid 6 (by decide)))
    8 site86 (d:=offset (mask s) 8) rfl (maskGrant e (by decide) (by decide))
    (alignedOffset _ e.buffers.maskAligned _ (by decide))
  simp only [observe,reg2 sp] at p78
  simp only [observe,reg2 sp'] at p80
  simp only [observe,reg18 dst'] at p82
  have held {u : RAMMachine} {next a v : Address} (h : HasWord u 18 (mask s)) :
      reg (store p u next a 8 v) .x18 = mask s := reg18 h.stored
  simp only [observe,held dst'] at p86
  refine ⟨_,p76.trans (p78.trans (p80.trans (p82.trans p86))),⟨f,sp''.stored.stored,ret.stored.stored,?_⟩,?_⟩
  · apply Slots.mask e _ (by decide) (by decide)
    apply Slots.mask e _ (by decide) (by decide)
    exact h.slots
  · intro i
    refine Eq.trans ?_ (h.output i)
    apply writtenBytes e <;> rfl

#print axioms commit

end Quic.HpCore.RISCV64
