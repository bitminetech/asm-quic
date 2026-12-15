import Expected.QuicOnCloseHandoff
import Proofs.QuicOnCloseBounds

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member disp)
open Quic.PTOPeriodUncapped (extent connectionSize)
variable {p : Profile} {c : Data p}
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem Text.protectedByte {a : Address} {n : Nat} (f : Text c a n) (h : Loans c)
    (i : Nat) (hi : i < n) : ¬ c.writable (atByte a i) := by
  have mem := member (r := ⟨a,n⟩) f.valid (i := i) hi
  rintro (x|⟨yes,x⟩)
  · exact f.localStack _ mem (h.frameIn.sub x)
  · exact f.ram _ mem ((flagsFit c yes).1.sub x)

theorem callSite (h : Loans c) (i : Nat)
    (hi : i < (c.close.incoming.call ++ c.close.incoming.continuation).length) :
    c.code.Contains (atByte c.close.callPC i) := by
  rw [closeCall]
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply member (r := c.code) (h.text _ (by simp [Data.texts])).1
  rw [c.closeBranch] at hi
  have hbound : (Linked.transition p).off +
      ((Linked.closeSite p).call ++ (Linked.closeSite p).continuation).length ≤ (Linked.text p).length := by
    cases p <;> decide +kernel
  change _ < (Linked.text p).length
  omega

theorem sourceLoaded (h : Loans c) {m n : Address → BitVec 8}
    (atEntry : ConnClose.Linked.LoadedCall c.close m)
    (kept : ∀ a, ¬ c.writable a → n a = m a) : ConnClose.Linked.LoadedCall c.close n := by
  intro i hi
  exact (kept _ (h.noText (r := c.code) (by simp [Data.texts]) (callSite h i hi))).trans (atEntry i hi)

theorem connExtent (yes : c.active) : extent c.conn connectionSize :=
  ⟨(slotFit c yes.1).2,(slotFit c yes.1).1.1⟩

theorem Node.clockSize (h : Node c) : extent c.clock 8 := ⟨h.clockAligned,h.clock.1⟩
theorem Loans.reasonSize (_ : Loans c) : extent c.reason 8 :=
  ⟨c.d.valid.aligned.2.1,c.d.valid.output⟩

theorem Loans.errorSize (h : Loans c) : extent c.codeWord 8 := by
  have a := h.aligned
  have v := h.event
  simp only [Region.Valid,Data.input,c.size] at v
  have pos : c.codeWord.toNat = c.event.toNat + 24 := disp (n := 24) (by omega)
  unfold extent
  omega

theorem Loans.closeFit (h : Loans c) :
    c.closeStack.base.toNat + closeDepth p = c.base.toNat := by
  have enough := h.enough
  have small : closeDepth p < 2^64 := by cases p <;> decide
  simp only [Data.closeStack,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  omega

theorem Loans.closeIn (h : Loans c) : Within c.closeStack c.depth := by
  have fit := h.depth
  simp only [Within,Region.Valid,Data.depth,Data.closeStack] at fit ⊢
  omega

end Quic.OnClose
