import Proofs.QuicUnprotectRISCV64Count

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem Held.saved (h : Held p s t) (e : Entry p base s perm)
    (lo : 13 ≤ i) (hi : i < 16) :
    Held p s (store p t next (slot s i) 8 v) := by
  refine ⟨h.sp.stored,h.key.stored,h.packet.stored,h.off.stored,h.scratch.stored,
    Slots.save e h.slots lo hi,initializedWrite h.init,?_,h.dst.stored,h.src.stored⟩
  intro a free
  refine (outside e (slotGrant e hi) _ ?_).trans (h.same _ free)
  intro j hj eq
  subst a
  apply free
  rw [slot,offsetPlus]
  exact (floor e).absolute (by omega)

structure Armed (p : Placement) (s t : RAMMachine) : Prop extends Held p s t where
  count : rd p t (slot s 14) = 16

def stageLog (base : Address) (s : RAMMachine) :=
  [touch base 72 true (slot s 14) 8,quiet base 74,touch base 76 true (slot s 15) 8]

theorem stagePath (e : Entry p base s perm) (h : Held p s t) (pos : At p base s t 72)
    (count : HasWord t 12 16) :
    ∃ u, Path base t (stageLog base s) u ∧ At p base s u 78 ∧ Armed p s u := by
  have obs : observe (offset base 72) 72 t = touch base 72 true (slot s 14) 8 := by
    simp only [observe,reg2 h.sp];rfl
  obtain ⟨p72,a74⟩ := pos.store8 e h.sp count (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 112 site72 (d:=slot s 14) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  rw [obs] at p72
  have f := h.saved (i:=14) (next:=offset base (72+2)) (v:=16) e (by decide) (by decide)
  obtain ⟨p74,a76⟩ := a74.addReg e count.stored f.dst (.inr (valid 12 (by decide)))
    (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site74
  have g : ∀ {z : RAMMachine} {q : Address}, Held p s z →
      Held p s (set z q 12 (16+(pointers s).hp.sample)) := by
    intro z q r
    exact ⟨r.sp.keep (by decide),r.key.keep (by decide),r.packet.keep (by decide),
      r.off.keep (by decide),r.scratch.keep (by decide),r.slots,initializedSet r.init,r.same,
      r.dst.keep (by decide),r.src.keep (by decide)⟩
  have held := g (q:=offset base (74+2)) f
  have obs' {z : RAMMachine} (sp : HasWord z 2 (stack s)) :
      observe (offset base 76) 76 z = touch base 76 true (slot s 15) 8 := by
    simp only [observe,reg2 sp];rfl
  obtain ⟨p76,a78⟩ := a76.store8 e held.sp (written a76 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 12 (by decide))) 120 site76 (d:=slot s 15) rfl
    (slotGrant e (by decide)) (slotAligned e (by decide))
  erw [obs' held.sp] at p76
  refine ⟨_,p72.trans (p74.trans p76),a78,held.saved e (by decide) (by decide),?_⟩
  unfold rd
  erw [slotOther (i:=15) (j:=14) e (by decide) (by decide) (by decide)]
  exact storedWord (t:=t) (next:=offset base 74) e (slotGrant e (by decide)) 16

end Quic.Unprotect.RISCV64
