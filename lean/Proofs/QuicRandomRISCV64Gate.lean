import Proofs.QuicRandomRISCV64Select
import Proofs.QuicRandomRISCV64ChildSites


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

def mask (s : RAMMachine) (off : Nat) := (cursor s off ||| digestPtr s) &&& 7#64

def gateLog (base : Address) := [quiet base 120,quiet base 124,quiet base 126]

structure Gate (p : Placement) (base : Address) (s z t : RAMMachine) (pc off m len : Nat) : Prop where
  live : Live p base s z t pc off m 0
  dest : HasWord t 10 (cursor s off)
  src : HasWord t 11 (digestPtr s)
  amount : rd p t (slot s 26) = BitVec.ofNat 64 len
  last : rd p t (slot s 27) = cursor s (off+len)

theorem gate (e : Entry p base s perm) (h : Selected p base s z t off m len) :
    ∃ u, Path base t (gateLog base) u ∧ Gate p base s z u (if mask s off ≠ 0 then 138 else 128) off m len := by
  obtain ⟨p1,a⟩ := h.live.pos.orReg e h.dest h.src (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site120
  have f := h.live.other a (by decide) (by decide)
  obtain ⟨p2,b⟩ := a.andi e (written a (by decide)) (valid 12 (by decide)) 7 site124
  have g := f.other b (by decide) (by decide)
  have dest := carried b (carried a h.dest (by decide)) (by decide)
  have src := carried b (carried a h.src (by decide)) (by decide)
  have val : HasWord _ 12 (mask s off) := written b (by decide)
  obtain ⟨p3,c⟩ := b.branch (dest:=138) e val (.inr (valid 12 (by decide))) (zero _) (.inl rfl) .ne 12 site126
    (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p3 c
  by_cases fast : mask s off = 0
  · simp only [fast,ne_eq,not_true_eq_false,if_false] at p3 c ⊢
    exact ⟨_,p1.trans (p2.trans p3),g.skip c,dest.skip,src.skip,h.amount,h.last⟩
  · simp only [if_pos fast] at p3 c ⊢
    exact ⟨_,p1.trans (p2.trans p3),g.jump c,dest.jump,src.jump,h.amount,h.last⟩

def linked (base : Address) (t : RAMMachine) :=
  put (put (put (stage t (offset base 134)) .nextPC (offset base copyOff))
    .x1 (offset base 134)) .PC (offset base copyOff)

theorem At.copyCall (h : At p base s t 130) (e : Entry p base s perm) :
    Path base t [quiet base 130] (linked base t) ∧ At p base s (linked base t) copyOff := by
  have f := stageFrame h (offset base 134)
  have eq : offset base 130 + (-738 : BitVec 21).signExtend 64 = offset base copyOff := by
    rw [offset,BitVec.add_assoc];rfl
  have al := aligned e (off:=copyOff) (by decide)
  have effect := jump_link (-738) _ _ (stagePC h (offset base 134)) (read_put _ _ _)
    (by rw [eq];exact al) (e.controls _ f).1
  rw [eq] at effect
  exact ⟨h.one e site130 _ effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    read_put _ _ _,frame_put (frame_put (frame_put f .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

theorem HasWord.linked (h : HasWord t i v) (ne : xreg i ≠ .x1) :
    HasWord (RISCV64.linked base t) i v := by
  simpa only [HasWord,RISCV64.linked,stage,read_put_other _ _ _ _ (noPC i),
    read_put_other _ _ _ _ ne,read_put_other _ _ _ _ (noNext i)] using h

theorem Live.linkedCall (h : Live p base s z t 130 off m 0)
    (pos : At p base s (linked base t) copyOff) :
    Live p base s z (linked base t) copyOff off m 0 := by
  refine ⟨pos,h.sp.linked (by decide),h.bp.linked (by decide),h.rem.linked (by decide),?_,?_⟩
  · unfold linked stage
    iterate 4 apply Native.initialized_put
    exact h.init
  · exact h.keep.same (u:=linked base t) rfl

theorem reg12 (h : HasWord t 12 v) : reg t .x12 = v := by
  change t.regs.get? .x12 = some v at h
  simp [reg,h]

structure Moving (p : Placement) (base : Address) (s z t : RAMMachine) (root pc off m len k : Nat) : Prop where
  live : Live p base s z t pc off m k
  dest : HasWord t 10 (cursor s (off+k))
  src : HasWord t 11 (offset (digestPtr s) k)
  num : HasWord t 12 (BitVec.ofNat 64 (len-k))
  ret : root = copyOff → HasWord t 1 (offset base 134)
  last : rd p t (slot s 27) = cursor s (off+len)

def slowStart (base : Address) (s : RAMMachine) := [access base 138 false (slot s 26)]
def fastStart (base : Address) (s : RAMMachine) :=
  [quiet base 128,quiet base 130,access base copyOff false (slot s 26)]

theorem inlineStart (e : Entry p base s perm) (h : Gate p base s z t 138 off m len) :
    ∃ u, Path base t (slowStart base s) u ∧ Moving p base s z u 138 140 off m len 0 := by
  obtain ⟨q,a⟩ := h.live.pos.load8 e h.live.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide))
    208 site138 (d:=slot s 26) rfl (.inl ⟨rfl,26,by decide,rfl⟩) (slotAligned e (by decide))
  have seen : observe (offset base 138) 138 t = access base 138 false (slot s 26) := by
    simp only [observe,access,reg2 h.live.sp];rfl
  have amt := h.amount
  unfold rd at amt
  rw [seen,amt] at q
  rw [amt] at a
  refine ⟨_,q,h.live.other a (by decide) (by decide),carried a h.dest (by decide),?_,
    written a (by decide),fun bad => False.elim ((by decide : (138 : Nat) ≠ copyOff) bad),h.last⟩
  rw [show offset (digestPtr s) 0 = digestPtr s by simp [offset]]
  exact carried a h.src (by decide)

theorem nestedStart (e : Entry p base s perm) (h : Gate p base s z t 128 off m len) :
    ∃ u, Path base t (fastStart base s) u ∧ Moving p base s z u copyOff (copyOff+2) off m len 0 := by
  obtain ⟨q,a⟩ := h.live.pos.addi e h.live.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 208 site128
  obtain ⟨r,b⟩ := a.copyCall e
  have f := h.live.other a (by decide) (by decide)
  have g := f.linkedCall b
  have ptr : HasWord (linked base _) 12 (slot s 26) := (written a (by decide)).linked (by decide)
  obtain ⟨w,c⟩ := b.load8 e ptr (.inr (valid 12 (by decide))) 12 (valid 12 (by decide))
    0 child0 (d:=slot s 26) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) (.inl ⟨rfl,26,by decide,rfl⟩) (slotAligned e (by decide))
  have seen : ∀ u, HasWord u 12 (slot s 26) → observe (offset base copyOff) copyOff u =
      access base copyOff false (slot s 26) := by
    intro u v
    rw [← reg12 v];rfl
  have saved : ∀ v, mappedBytes (view p (linked base (set t (offset base (128+2)) 12 v))) (slot s 26) 8 =
      BitVec.ofNat 64 len := fun _ => h.amount
  rw [seen _ ptr,saved] at w
  rw [saved] at c
  refine ⟨_,q.trans (r.trans w),g.other c (by decide) (by decide),
    carried c ((carried a h.dest (by decide)).linked (by decide)) (by decide),?_,
    written c (by decide),?_,h.last⟩
  · rw [show offset (digestPtr s) 0 = digestPtr s by simp [offset]]
    exact carried c ((carried a h.src (by decide)).linked (by decide)) (by decide)
  · intro _
    apply carried c _ (by decide : xreg 1 ≠ xreg 12)
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.Random.RISCV64
