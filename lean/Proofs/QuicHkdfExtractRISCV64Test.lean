import Proofs.QuicHkdfExtractRISCV64Spill
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def checkLog (base : Address) (i : Nat) :=
  [quiet base (i+6),quiet base (i+10),quiet base (i+12)]

theorem check (e : Entry p base s perm) (q : Site i)
    (h : Spilled p base src s t (i+6) off len) :
    ∃ u, Path base t (checkLog base i) u ∧
      Spilled p base src s u (if mask (stack s) src off ≠ 0 then i+24 else i+14) off len ∧
      u.mem = t.mem := by
  obtain ⟨p6,a10⟩ := h.pos.orReg e h.dest h.source (.inr (valid 10 (by decide)))
    (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) q.op6
  have f := h.other a10
  obtain ⟨p10,a12⟩ := a10.andi e (written a10 (by decide)) (valid 12 (by decide)) 7 q.op10
  have g := f.other a12
  have val : HasWord _ 12 (mask (stack s) src off) := written a12 (by decide)
  obtain ⟨p12,a⟩ := a12.branch (dest:=i+24) e val (.inr (valid 12 (by decide))) (zero _) (.inl rfl)
    .ne 12 q.op12 (by rcases q with rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases q with rfl|rfl <;> decide)
  rw [q.obs6] at p6
  rw [q.obs10] at p10
  rw [q.obs12] at p12
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p12 a
  by_cases fast : mask (stack s) src off = 0
  · simp only [fast,ne_eq,not_true_eq_false,if_false] at p12 a ⊢
    exact ⟨_,p6.trans (p10.trans p12),⟨a,g.held.skip,g.dest.skip,g.source.skip,g.count,g.last⟩,rfl⟩
  · simp only [if_pos fast] at p12 a ⊢
    exact ⟨_,p6.trans (p10.trans p12),⟨a,g.held.jump,g.dest.jump,g.source.jump,g.count,g.last⟩,rfl⟩

theorem Site.copyDest (q : Site i) (base : Address) :
    offset base (i+14+2) + (delta i).signExtend 64 = offset base copyOff := by
  rw [offset,BitVec.add_assoc]
  apply congrArg (base + ·)
  rcases q with rfl|rfl <;> decide +kernel

theorem copyEven (e : Entry p base s perm) : (offset base copyOff).toNat % 2 = 0 := by
  have := e.aligned
  have lo := e.before
  have eq : offset base copyOff = base - 17088 := by
    rw [BitVec.sub_eq_add_neg];rfl
  rw [eq,BitVec.toNat_sub];simp;omega

def frontLog (base sp : Address) (i : Nat) :=
  [quiet base (i+14),quiet base (i+16),touch base copyOff false (sp+384) 8]

theorem enterLoad (e : Entry p base s perm) (pos : At p base s t copyOff)
    (held : Held p s t) (dest : HasWord t 10 (cursor (stack s) off))
    (source : HasWord t 11 src) (count : HasWord t 12 (stack s+384))
    (link : HasWord t 1 (offset base m)) (amt : rd p t (slot s 48) = BitVec.ofNat 64 len)
    (same : t.mem = z.mem) :
    ∃ u, Path base t [touch base copyOff false (stack s+384) 8] u ∧
      Moving p base src s z u copyOff (copyOff+2) off m len 0 := by
  obtain ⟨p0,a2⟩ := pos.load8 e count (.inr (valid 12 (by decide))) 12 (valid 12 (by decide))
    0 child0 (show stack s+384 + sign_extend (m:=64) (0 : BitVec 12) = slot s 48 by
      rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp [slot,offset])
    (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  unfold rd at amt
  rw [amt] at p0 a2
  have obs (m : RAMMachine) (a : Address) (reg : HasWord m 12 a) :
      observe (offset base copyOff) copyOff m = touch base copyOff false a 8 := by
    rw [← reg12 reg];rfl
  rw [obs _ _ count] at p0

  have viewEq : view p t = view p z := by unfold view;rw [same]
  refine ⟨_,p0,⟨a2,heldSet a2 held (by decide),?_,?_,?_⟩,
    carried a2 dest (by decide),?_,written a2 (by decide),fun _ => carried a2 link (by decide)⟩
  · change rd p t _ = rd p z _
    unfold rd;rw [viewEq]
  · intro a _
    change (view p t).byteAt a = _
    rw [viewEq]
  · intro j hj;omega
  · rw [show offset src 0 = src by simp [offset]]
    exact carried a2 source (by decide)

theorem enter (e : Entry p base s perm) (q : Site i)
    (h : Spilled p base src s t (i+14) off len) :
    ∃ u, Path base t (frontLog base (stack s) i) u ∧
      Moving p base src s t u copyOff (copyOff+2) off (i+20) len 0 := by
  obtain ⟨p14,a16⟩ := h.pos.addi e h.held.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide))
    384 q.op14
  rw [show stack s + sign_extend (m:=64) (384 : BitVec 12) = stack s+384 from rfl] at p14 a16
  have f := h.other a16
  obtain ⟨p16,pc,link,frame⟩ := a16.call e (delta i) q.op16 (q.copyDest base) (copyEven e)
  rw [q.obs14] at p14
  rw [q.obs16] at p16
  rw [show i+14+2+4 = i+20 from rfl] at pc link frame p16
  obtain ⟨u,p0,h0⟩ := enterLoad (src:=src) (off:=off) (len:=len) (m:=i+20) (z:=t) e
    ⟨pc,frame⟩ f.held.call (f.dest.call (by decide)) (f.source.call (by decide))
    ((written a16 (by decide)).call (by decide)) link h.count rfl
  exact ⟨u,p14.trans (p16.trans p0),h0⟩

end Quic.HkdfExtract.RISCV64
