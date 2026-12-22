import Proofs.QuicExpandLabelRISCV64Spill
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

def checkLog (base : Address) (i : Nat) :=
  [quiet base (i+10),quiet base (i+14),quiet base (i+16)]

theorem check (e : Entry p base s perm) (q : Site i)
    (h : Spilled tag p base src s t (i+10) off len) :
    ∃ u, Path base t (checkLog base i) u ∧
      Spilled tag p base src s u (if mask (stack s) src off ≠ 0 then i+30 else i+18) off len ∧
      u.mem = t.mem := by
  obtain ⟨p10,a14⟩ := h.pos.orReg e h.dest h.source (.inr (valid 10 (by decide)))
    (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) q.op10
  have f := h.other a14
  obtain ⟨p14,a16⟩ := a14.andi e (written a14 (by decide)) (valid 12 (by decide)) 7 q.op14
  have g := f.other a16
  have val : HasWord _ 12 (mask (stack s) src off) := written a16 (by decide)
  obtain ⟨p16,a⟩ := a16.branch (dest:=i+30) e val (.inr (valid 12 (by decide))) (zero _) (.inl rfl)
    .ne 14 q.op16 (by rcases q with rfl|rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases q with rfl|rfl|rfl|rfl <;> decide)
  rw [q.obs10] at p10
  rw [q.obs14] at p14
  rw [q.obs16] at p16
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p16 a
  by_cases fast : mask (stack s) src off = 0
  · simp only [fast,ne_eq,not_true_eq_false,if_false] at p16 a ⊢
    exact ⟨_,p10.trans (p14.trans p16),⟨a,g.held.skip,g.dest.skip,g.source.skip,g.count,g.last⟩,rfl⟩
  · simp only [if_pos fast] at p16 a ⊢
    exact ⟨_,p10.trans (p14.trans p16),⟨a,g.held.jump,g.dest.jump,g.source.jump,g.count,g.last⟩,rfl⟩

theorem Site.copyDest (q : Site i) (base : Address) :
    offset base (i+18+2) + (delta i).signExtend 64 = offset base copyOff := by
  rw [offset,BitVec.add_assoc]
  apply congrArg (base + ·)
  rcases q with rfl|rfl|rfl|rfl <;> decide +kernel

theorem copyEven (e : Entry p base s perm) : (offset base copyOff).toNat % 2 = 0 := by
  have := e.aligned
  have lo := e.before
  have eq : offset base copyOff = base - 2160 := by
    rw [BitVec.sub_eq_add_neg];rfl
  rw [eq,BitVec.toNat_sub];simp;omega

def frontLog (base sp : Address) (i : Nat) :=
  [quiet base (i+18),quiet base (i+20),touch base copyOff false (sp+576) 8]

theorem enterLoad (e : Entry p base s perm) (pos : At p base s t copyOff)
    (held : Held tag p s t) (dest : HasWord t 10 (cursor (stack s) off))
    (source : HasWord t 11 src) (count : HasWord t 12 (stack s+576))
    (link : HasWord t 1 (offset base m)) (amt : rd p t (slot s 72) = BitVec.ofNat 64 len)
    (same : t.mem = z.mem) :
    ∃ u, Path base t [touch base copyOff false (stack s+576) 8] u ∧
      Moving tag p base src s z u copyOff (copyOff+2) off m len 0 := by
  obtain ⟨p0,a4⟩ := pos.load8 e count (.inr (valid 12 (by decide))) 12 (valid 12 (by decide))
    0 child0 (show stack s+576 + sign_extend (m:=64) (0 : BitVec 12) = slot s 72 by
      rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp [slot,offset])
    (.inl (slotRange e (by decide))) (slotAligned e (by decide))
  unfold rd at amt
  rw [amt] at p0 a4
  have obs (m : RAMMachine) (a : Address) (reg : HasWord m 12 a) :
      observe (offset base copyOff) copyOff m = touch base copyOff false a 8 := by
    rw [← reg12 reg];rfl
  rw [obs _ _ count] at p0

  have viewEq : view p t = view p z := by unfold view;rw [same]
  refine ⟨_,p0,⟨a4,heldSet a4 held (by decide),?_,?_,?_⟩,
    carried a4 dest (by decide),?_,written a4 (by decide),fun _ => carried a4 link (by decide)⟩
  · change rd p t _ = rd p z _
    unfold rd;rw [viewEq]
  · intro a _
    change (view p t).byteAt a = _
    rw [viewEq]
  · intro j hj;omega
  · rw [show offset src 0 = src by simp [offset]]
    exact carried a4 source (by decide)

theorem enter (e : Entry p base s perm) (q : Site i)
    (h : Spilled tag p base src s t (i+18) off len) :
    ∃ u, Path base t (frontLog base (stack s) i) u ∧
      Moving tag p base src s t u copyOff (copyOff+2) off (i+24) len 0 := by
  obtain ⟨p18,a20⟩ := h.pos.addi e h.held.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide))
    576 q.op18
  rw [show stack s + sign_extend (m:=64) (576 : BitVec 12) = stack s+576 from rfl] at p18 a20
  have f := h.other a20
  obtain ⟨p20,pc,link,frame⟩ := a20.call e (delta i) q.op20 (q.copyDest base) (copyEven e)
  rw [q.obs18] at p18
  rw [q.obs20] at p20
  rw [show i+18+2+4 = i+24 from rfl] at pc link frame p20
  obtain ⟨u,p0,h0⟩ := enterLoad (src:=src) (off:=off) (len:=len) (m:=i+24) (z:=t) e
    ⟨pc,frame⟩ f.held.call (f.dest.call (by decide)) (f.source.call (by decide))
    ((written a20 (by decide)).call (by decide)) link h.count rfl
  exact ⟨u,p18.trans (p20.trans p0),h0⟩

end Quic.ExpandLabel.RISCV64
