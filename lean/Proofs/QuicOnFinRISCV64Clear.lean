import Proofs.QuicOnFinRISCV64Result
import Proofs.QuicOnFinRISCV64Reject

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


structure Clearing (p : Placement) (base : Address) (s t : RAMMachine) (off : Nat) (v : Address) : Prop where
  pos : At p base s t off
  sp : HasWord t 2 (stack s)
  result : HasWord t 10 v
  slots : Slots p s t
  data : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt

theorem wipe (e : Entry p base s perm) (h : Clearing p base s t off v) (i : Nat)
    (lo : 13 ≤ i) (hi : i < 24) (imm : BitVec 12) (site : Certified off 2 (.STORE (imm,rx 0,rx 2,8)))
    (addr : stack s + sign_extend (m:=64) imm = slot s i)
    (obs : observe (offset base off) off t = touch base off true (slot s i) 8) :
    ∃ u, Path base t [touch base off true (slot s i) 8] u ∧ Clearing p base s u (off+2) v := by
  obtain ⟨path,pos⟩ := h.pos.store8 e h.sp (zero _) (.inr (valid 2 (by decide))) (.inl rfl)
    imm site addr (slotGrant e hi) (slotAligned e hi)
  rw [obs] at path
  exact ⟨_,path,pos,h.sp.stored,h.result.stored,Slots.save e h.slots lo hi,storeData e hi h.data⟩

def clearLog (base : Address) (s : RAMMachine) :=
  [touch base 130 false (slot s 23) 8,quiet base 132,
    touch base 134 true (slot s 14) 8,
    touch base 136 true (slot s 15) 8,
    touch base 138 true (slot s 16) 8,
    touch base 140 true (slot s 17) 8,
    touch base 142 true (slot s 18) 8,
    touch base 144 true (slot s 19) 8,
    touch base 146 true (slot s 20) 8,
    touch base 148 true (slot s 21) 8]

theorem clear (e : Entry p base s perm) (h : Result p base s t) :
    ∃ u, Path base t (clearLog base s) u ∧ Clearing p base s u 150 (rd p t (slot s 23) - 1) := by
  obtain ⟨p130,b⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    184 site130 (d:=slot s 23) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have obs : observe (offset base 130) 130 t = touch base 130 false (slot s 23) 8 := by
    simp [observe,touch,reg2 h.sp,slot,offset]
  rw [obs] at p130
  obtain ⟨p132,c⟩ := b.addi e (written b (by decide)) (.inr (valid 10 (by decide)))
    10 (valid 10 (by decide)) (-1) site132
  have first : ∃ u, Path base t [touch base 130 false (slot s 23) 8,quiet base 132] u ∧
      Clearing p base s u 134 (rd p t (slot s 23) - 1) := by
    rw [BitVec.sub_eq_add_neg]
    exact ⟨_,p130.trans p132,c,carried c (carried b h.sp (by decide)) (by decide),
      written c (by decide),h.slots,h.data⟩
  obtain ⟨u0,path,h0⟩ := first
  obtain ⟨u1,p0,h1⟩ := wipe e h0 14 (by decide) (by decide) 112 site134 rfl
    (by simp [observe,touch,reg2 h0.sp,slot,offset])
  obtain ⟨u2,p1,h2⟩ := wipe e h1 15 (by decide) (by decide) 120 site136 rfl
    (by simp [observe,touch,reg2 h1.sp,slot,offset])
  obtain ⟨u3,p2,h3⟩ := wipe e h2 16 (by decide) (by decide) 128 site138 rfl
    (by simp [observe,touch,reg2 h2.sp,slot,offset])
  obtain ⟨u4,p3,h4⟩ := wipe e h3 17 (by decide) (by decide) 136 site140 rfl
    (by simp [observe,touch,reg2 h3.sp,slot,offset])
  obtain ⟨u5,p4,h5⟩ := wipe e h4 18 (by decide) (by decide) 144 site142 rfl
    (by simp [observe,touch,reg2 h4.sp,slot,offset])
  obtain ⟨u6,p5,h6⟩ := wipe e h5 19 (by decide) (by decide) 152 site144 rfl
    (by simp [observe,touch,reg2 h5.sp,slot,offset])
  obtain ⟨u7,p6,h7⟩ := wipe e h6 20 (by decide) (by decide) 160 site146 rfl
    (by simp [observe,touch,reg2 h6.sp,slot,offset])
  obtain ⟨u8,p7,h8⟩ := wipe e h7 21 (by decide) (by decide) 168 site148 rfl
    (by simp [observe,touch,reg2 h7.sp,slot,offset])
  exact ⟨_,path.trans (p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7)))))))),h8⟩

def finalLog (base : Address) (s : RAMMachine) :=
  clearLog base s ++ [quiet base 150,quiet base 154] ++ restoreLog base (stack s)

theorem conclude (e : Entry p base s perm) (h : Result p base s t) :
    ∃ out, Path base t (finalLog base s) out ∧ Exit p base s out := by
  obtain ⟨u,path,r⟩ := clear e h
  obtain ⟨p150,b⟩ := r.pos.andi e r.result (valid 10 (by decide)) 307 site150
  have addr : offset base 154 + sign_extend (m:=64) (6 : BitVec 21) = offset base 160 := by
    rw [offset,BitVec.add_assoc];rfl
  have frame := stageFrame b (offset base 156)
  have effect := Quic.HeapFree.RISCV64.jump _ _ _ 6 (stagePC b (offset base 156)) (read_put _ _ _)
    (by rw [addr]; exact aligned e (by decide)) (e.controls _ frame).1
  rw [addr] at effect
  have p154 := b.one e site154 _ effect (read_put _ _ _)
  have last : Written p base s (jumped (set u (offset base 154) 10 (mask (rd p t (slot s 23))))
      (offset base 156) (offset base 160)) := by
    refine ⟨⟨read_put _ _ _,frame_put (frame_put frame .nextPC _ rfl) .PC _ rfl⟩,
      (carried b r.sp (by decide)).jump,?_,r.slots⟩
    rw [← h.value]
    exact (written b (by decide)).jump
  obtain ⟨out,tail,exit⟩ := finish e last r.data
  exact ⟨_,(path.trans (p150.trans p154)).trans tail,exit⟩

end Quic.OnFin.RISCV64
