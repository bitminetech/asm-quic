import Proofs.QuicPeerIDOkRISCV64Gate


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def linked (base : Address) (m : Nat) (t : RAMMachine) :=
  put (put (put (stage t (offset base m)) .nextPC (offset base copyOff))
    .x1 (offset base m)) .PC (offset base copyOff)

theorem HasWord.linked (h : HasWord t i v) (ne : xreg i ≠ .x1) :
    HasWord (RISCV64.linked base m t) i v := by
  simpa only [HasWord,RISCV64.linked,stage,read_put_other _ _ _ _ (noPC i),
    read_put_other _ _ _ _ ne,read_put_other _ _ _ _ (noNext i)] using h

theorem Live.linkedCall (h : Live p base s z t pc off m 0)
    (pos : At p base s (linked base m t) copyOff) :
    Live p base s z (linked base m t) copyOff off m 0 := by
  refine ⟨pos,h.sp.linked (by decide),h.bp.linked (by decide),h.rem.linked (by decide),?_,?_⟩
  · unfold linked stage
    iterate 4 apply Native.initialized_put
    exact h.init
  · exact h.keep.same (u:=linked base m t) rfl

theorem At.copyCall (h : At p base s t pc) (e : Entry p base s perm)
    (which : pc = 72 ∧ m = 76 ∨ pc = 168 ∧ m = 172) :
    Path base t [quiet base pc] (linked base m t) ∧ At p base s (linked base m t) copyOff := by
  rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have f := stageFrame h (offset base 76)
    have eq : offset base 72 + (-9272 : BitVec 21).signExtend 64 = offset base copyOff := by
      rw [offset,BitVec.add_assoc];rfl
    have al := aligned e (off:=copyOff) (by decide)
    have effect := jump_link (-9272) _ _ (stagePC h (offset base 76)) (read_put _ _ _)
      (by rw [eq];exact al) (e.controls _ f).1
    rw [eq] at effect
    exact ⟨h.one e site72 _ effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
      read_put _ _ _,frame_put (frame_put (frame_put f .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩
  · have f := stageFrame h (offset base 172)
    have eq : offset base 168 + (-9368 : BitVec 21).signExtend 64 = offset base copyOff := by
      rw [offset,BitVec.add_assoc];rfl
    have al := aligned e (off:=copyOff) (by decide)
    have effect := jump_link (-9368) _ _ (stagePC h (offset base 172)) (read_put _ _ _)
      (by rw [eq];exact al) (e.controls _ f).1
    rw [eq] at effect
    exact ⟨h.one e site168 _ effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
      read_put _ _ _,frame_put (frame_put (frame_put f .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def invokeLog (base : Address) (s : RAMMachine) (pc : Nat) :=
  [quiet base pc,quiet base (pc+2),touch base copyOff false (slot s 40) 8]

theorem invoke (e : Entry p base s perm) (h : Gate p base s z t pc off m)
    (which : pc = 70 ∧ m = 76 ∨ pc = 166 ∧ m = 172) :
    ∃ u, Path base t (invokeLog base s pc) u ∧ Moving p base s z u copyOff (copyOff+2) off m (size p s) 0 := by
  have op : Certified pc 2 (.ITYPE (320,r 2,r 12,.ADDI)) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact site70;exact site166
  have obs : observe (offset base pc) pc t = quiet base pc := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨q,a⟩ := h.live.pos.addi e h.live.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 320 op
  rw [obs] at q
  obtain ⟨r,b⟩ := a.copyCall (m:=m) e (by omega)
  have f := h.live.other a (by decide) (by decide)
  have g := f.linkedCall b
  have ptr : HasWord (linked base m _) 12 (slot s 40) := (written a (by decide)).linked (by decide)
  obtain ⟨w,c⟩ := b.load8 e ptr (.inr (valid 12 (by decide))) 12 (valid 12 (by decide))
    0 child0 (d:=slot s 40) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) (.inl ⟨rfl,40,by decide,rfl⟩) (slotAligned e (by decide))
  have seen : ∀ u, HasWord u 12 (slot s 40) → observe (offset base copyOff) copyOff u =
      touch base copyOff false (slot s 40) 8 := by
    intro u v
    rw [← reg12 v];rfl
  have saved : ∀ v, mappedBytes (view p (linked base m (set t (offset base (pc+2)) 12 v))) (slot s 40) 8 =
      BitVec.ofNat 64 (size p s) := fun _ => h.amount
  rw [seen _ ptr,saved] at w
  rw [saved] at c
  refine ⟨_,q.trans (r.trans w),g.other c (by decide) (by decide),
    carried c ((carried a h.dest (by decide)).linked (by decide)) (by decide),?_,
    written c (by decide),?_⟩
  · rw [show offset (host s) 0 = host s by simp [offset]]
    exact carried c ((carried a h.src (by decide)).linked (by decide)) (by decide)
  · intro _
    apply carried c _ (by decide : xreg 1 ≠ xreg 12)
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.PeerIDOk.RISCV64
