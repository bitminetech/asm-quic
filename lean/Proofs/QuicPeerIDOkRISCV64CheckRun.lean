import Proofs.QuicPeerIDOkRISCV64Pointers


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

def compared (base : Address) (t : RAMMachine) :=
  put (put (put (stage t (offset base 270)) .nextPC (offset base compareOff))
    .x1 (offset base 270)) .PC (offset base compareOff)

theorem HasWord.compared (h : HasWord t i v) (ne : xreg i ≠ .x1) :
    HasWord (RISCV64.compared base t) i v := by
  simpa only [HasWord,RISCV64.compared,stage,read_put_other _ _ _ _ (noPC i),
    read_put_other _ _ _ _ ne,read_put_other _ _ _ _ (noNext i)] using h

theorem At.compareCall (h : At p base s t 266) (e : Entry p base s perm) :
    Path base t [quiet base 266] (compared base t) ∧ At p base s (compared base t) compareOff := by
  have f := stageFrame h (offset base 270)
  have eq : offset base 266 + (-2170 : BitVec 21).signExtend 64 = offset base compareOff := by
    rw [offset,BitVec.add_assoc];rfl
  have al := aligned e (off:=compareOff) (by decide)
  have effect := jump_link (-2170) _ _ (stagePC h (offset base 270)) (read_put _ _ _)
    (by rw [eq];exact al) (e.controls _ f).1
  rw [eq] at effect
  exact ⟨h.one e site266 _ effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    read_put _ _ _,frame_put (frame_put (frame_put f .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

theorem Fixed.compared (h : Fixed p base s t 266) (pos : At p base s (RISCV64.compared base t) compareOff) :
    Reading p base s t (RISCV64.compared base t) compareOff := by
  refine ⟨⟨pos,h.sp.compared (by decide),h.bp.compared (by decide),h.len.compared (by decide),?_,h.slots⟩,rfl,?_⟩
  · unfold RISCV64.compared stage
    iterate 4 apply Native.initialized_put
    exact h.init
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

def sendLog (base : Address) := [quiet base 260,quiet base 262,quiet base 264,quiet base 266]

theorem send (e : Entry p base s perm) (h : Staged p base s t) :
    ∃ u, Path base t (sendLog base) u ∧ Args p base s t u compareOff (extent p s) (idExtent p s) := by
  obtain ⟨p0,a⟩ := h.fixed.pos.addi e h.fixed.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 336 site260
  have f := h.fixed.other a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addi e f.sp (.inr (valid 2 (by decide))) 13 (valid 13 (by decide)) 344 site262
  have g := f.other b (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.addi e g.sp (.inr (valid 2 (by decide))) 14 (valid 14 (by decide)) 352 site264
  have j := g.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.compareCall e
  have r := j.compared d
  exact ⟨_,p0.trans (p1.trans (p2.trans p3)),⟨r.fixed,rfl,r.ret⟩,
    (carried c (carried b (carried a h.left (by decide)) (by decide)) (by decide)).compared (by decide),
    (carried c (carried b (written a (by decide)) (by decide)) (by decide)).compared (by decide),
    (carried c (carried b (carried a h.right (by decide)) (by decide)) (by decide)).compared (by decide),
    (carried c (written b (by decide)) (by decide)).compared (by decide),
    (written c (by decide)).compared (by decide),h.nval,h.mval⟩

def checkLog (p : Placement) (base : Address) (s : RAMMachine) :=
  pointersLog base s ++ (stageLog base s ++ (sendLog base ++
    (compareLog base s (extent p s) (idExtent p s) ++ exitLog base s)))

theorem check (e : Entry p base s perm) (h : Ready p base s t) :
    ∃ out, Path base t (checkLog p base s) out ∧
      out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.regs.get? .x10 = some (computed p s) ∧ Frame s out (writes p s) := by
  obtain ⟨v,a,f⟩ := pointers e h
  obtain ⟨w,b,g⟩ := stageCounts e f
  obtain ⟨x,c,j⟩ := send e g
  obtain ⟨y,d,k⟩ := compareRun e j (Nat.le_trans (extentBound p s) (by decide)) e.idBound
  rw [g.key.correct e g.fixed.pos.frame] at k
  obtain ⟨out,l,m⟩ := exitPath e k
  exact ⟨out,a.trans (b.trans (c.trans (d.trans l))),m⟩

#print axioms check
end Quic.PeerIDOk.RISCV64
