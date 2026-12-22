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

private theorem startLong (e : Entry p base s perm) (h : Fixed p base s t 144) :
    ∃ u, Path base t [quiet base 144,quiet base 146,quiet base 150,touch base 152 true (cursor s 320) 8] u ∧
      Gate p base s t u 154 136 172 ∧ HasWord u 12 (BitVec.ofNat 64 (size p s)) := by
  have h0 := h.live (off:=136) (by decide) 172
  obtain ⟨p0,a⟩ := h.pos.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 136 site144
  have h1 := h0.other a (by decide) (by decide)
  obtain ⟨p1,b⟩ := a.addi e h1.bp (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) 320 site146
  have h2 := h1.other b (by decide) (by decide)
  obtain ⟨p2,c⟩ := b.addReg e (zero _) h2.rem (.inl rfl) (.inr (valid 19 (by decide))) 12 (valid 12 (by decide)) site150
  rw [show (0 : Address) + BitVec.ofNat 64 (size p s) = BitVec.ofNat 64 (size p s) by simp] at p2 c
  have h3 := h2.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.store8 e h3.sp (written c (by decide)) (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide)))
    320 site152 (d:=slot s 40) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  change Path base _ [observe (offset base 152) 152 _] _ at p3
  rw [seenStack (base:=base) h3.sp 152 320 8 true (fun _ => rfl)] at p3
  have h4 := h3.arg e d (by decide) (by decide) (by decide)
  have dest := carried c (carried b (written a (by decide)) (by decide)) (by decide)
  have src := carried c (written b (by decide)) (by decide)
  refine ⟨_,p0.trans (p1.trans (p2.trans p3)),⟨h4,dest.stored,src.stored,?_⟩,(written c (by decide)).stored⟩
  exact storedWord e (slotGrant _ (by decide)) _

private theorem finishLong (e : Entry p base s perm) (h : Gate p base s z t 154 136 172)
    (num : HasWord t 12 (BitVec.ofNat 64 (size p s))) :
    ∃ u, Path base t [quiet base 154,touch base 156 true (cursor s 328) 8] u ∧
      Gate p base s z u 158 136 172 := by
  obtain ⟨p4,f⟩ := h.live.pos.addReg e num h.dest (.inr (valid 12 (by decide)))
    (.inr (valid 10 (by decide))) 12 (valid 12 (by decide)) site154
  have h5 := h.live.other f (by decide) (by decide)
  obtain ⟨p5,g⟩ := f.store8 e h5.sp (written f (by decide)) (.inr (valid 2 (by decide))) (.inr (valid 12 (by decide)))
    328 site156 (d:=slot s 41) rfl (slotGrant s (by decide)) (slotAligned e (by decide))
  change Path base _ [observe (offset base 156) 156 _] _ at p5
  rw [seenStack (base:=base) h5.sp 156 328 8 true (fun _ => rfl)] at p5
  have h6 := h5.arg e g (by decide) (by decide) (by decide)
  have dst := carried f h.dest (by decide)
  have source := carried f h.src (by decide)
  refine ⟨_,p4.trans p5,h6,dst.stored,source.stored,?_⟩
  unfold rd
  rw [slotOther e (by decide) (by decide) (by decide)]
  exact h.amount

private theorem branchLong (e : Entry p base s perm) (h : Gate p base s z t 158 136 172) :
    ∃ u, Path base t [quiet base 158,quiet base 162,quiet base 164] u ∧
      Gate p base s z u 166 136 172 := by
  obtain ⟨p6,j⟩ := h.live.pos.orReg e h.dest h.src (.inr (valid 10 (by decide))) (.inr (valid 11 (by decide)))
    12 (valid 12 (by decide)) site158
  have h7 := h.live.other j (by decide) (by decide)
  obtain ⟨p7,l⟩ := j.andi e (written j (by decide)) (valid 12 (by decide)) 7 site162
  have h8 := h7.other l (by decide) (by decide)
  have val : HasWord _ 12 (mask s 136) := written l (by decide)
  obtain ⟨p8,r⟩ := l.branch (dest:=176) e val (.inr (valid 12 (by decide))) (zero _) (.inl rfl) .ne 12 site164
    (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  have clear := maskClear (off:=136) e (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,clear,ne_eq,not_true_eq_false,if_false] at p8 r
  exact ⟨_,p6.trans (p7.trans p8),h8.skip r,
    (carried l (carried j h.dest (by decide)) (by decide)).skip,
    (carried l (carried j h.src (by decide)) (by decide)).skip,h.amount⟩

theorem setupLong (e : Entry p base s perm) (h : Fixed p base s t 144) :
    ∃ u, Path base t (setupLog base s 144) u ∧ Gate p base s t u 166 136 172 := by
  obtain ⟨v,q,a,num⟩ := startLong e h
  obtain ⟨w,r,b⟩ := finishLong e a num
  obtain ⟨u,l,c⟩ := branchLong e b
  exact ⟨u,q.trans (r.trans l),c⟩

end Quic.PeerIDOk.RISCV64
