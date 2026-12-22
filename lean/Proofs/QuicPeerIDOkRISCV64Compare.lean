import Proofs.QuicPeerIDOkRISCV64Pair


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

def lengthsLog (base : Address) (s : RAMMachine) :=
  [touch base compareOff false (slot s 42) 8,touch base (compareOff+4) false (slot s 43) 8,
   quiet base (compareOff+8)]

theorem lengths (e : Entry p base s perm) (h : Args p base s z t compareOff n m)
    (nb : n ≤ 48) (mb : m ≤ 48) :
    ∃ u, Path base t (lengthsLog base s) u ∧
      (if n = m then Args p base s z u (compareOff+12) n m
       else Reading p base s z u (compareOff+32) ∧ HasWord u 14 (slot s 44)) := by
  obtain ⟨p0,a⟩ := h.read.fixed.pos.load8 e h.count (.inr (valid 11 (by decide))) 5 (valid 5 (by decide))
    0 compare0 (d:=slot s 42) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp)
    (.inl ⟨rfl,42,by decide,rfl⟩) (slotAligned e (by decide))
  have obs : observe (offset base compareOff) compareOff t = touch base compareOff false (slot s 42) 8 := by
    rw [← reg11 h.count];rfl
  have nval := h.nval
  unfold rd at nval
  rw [obs,h.read.mem,nval] at p0
  rw [h.read.mem,nval] at a
  have f := h.other a (by decide)
  obtain ⟨p1,b⟩ := a.load8 e f.extent (.inr (valid 13 (by decide))) 6 (valid 6 (by decide))
    0 compare4 (d:=slot s 43) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp)
    (.inl ⟨rfl,43,by decide,rfl⟩) (slotAligned e (by decide))
  have obs' : ∀ u, HasWord u 13 (slot s 43) → observe (offset base (compareOff+4)) (compareOff+4) u =
      touch base (compareOff+4) false (slot s 43) 8 := by
    intro u v;rw [← reg13 v];rfl
  have mval := f.mval
  unfold rd at mval
  rw [obs' _ f.extent,f.read.mem,mval] at p1
  rw [f.read.mem,mval] at b
  have g := f.other b (by decide)
  obtain ⟨p2,c⟩ := b.branch (dest:=compareOff+32) e (carried b (written a (by decide)) (by decide))
    (.inr (valid 5 (by decide))) (written b (by decide)) (.inr (valid 6 (by decide))) .ne 24 compare8
    (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  have vals : BitVec.ofNat 64 n = BitVec.ofNat 64 m ↔ n = m := by
    refine ⟨fun eq => ?_,fun eq => by rw [eq]⟩
    have same := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
    exact same
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,vals] at p2 c
  by_cases eq : n = m
  · simp only [eq,not_true_eq_false,if_false,if_true] at p2 c ⊢
    subst n
    exact ⟨_,p0.trans (p1.trans p2),g.skip c⟩
  · simp only [if_pos eq,if_neg eq] at p2 c ⊢
    exact ⟨_,p0.trans (p1.trans p2),g.read.jump c,g.out.jump⟩

def compareLog (base : Address) (s : RAMMachine) (n m : Nat) :=
  lengthsLog base s ++ if n = m then
    tailLog base ++ (beginLog base s ++ equalLog base s n)
  else [touch base (compareOff+32) true (slot s 44) 8] ++ compareRetLog base

theorem compareRun (e : Entry p base s perm) (h : Args p base s z t compareOff n m)
    (nb : n ≤ 48) (mb : m ≤ 48) :
    ∃ u, Path base t (compareLog base s n m) u ∧ Answered p base s u
      (Quic.BytesIs.reference (view p z).byteAt (idPtr s) (expected s) n m).2 := by
  obtain ⟨v,q,g⟩ := lengths e h nb mb
  unfold compareLog Quic.BytesIs.reference
  by_cases eq : n = m
  · rw [if_pos eq] at g
    rw [if_pos eq,if_pos eq]
    obtain ⟨w,a,f⟩ := tailCall e g
    obtain ⟨r,b,l⟩ := beginScan e f
    obtain ⟨u,c,j⟩ := equalRun e l nb
    exact ⟨u,q.trans (a.trans (b.trans c)),j⟩
  · rw [if_neg eq] at g
    rw [if_neg eq,if_neg eq]
    obtain ⟨r,out⟩ := g
    obtain ⟨p1,b⟩ := r.fixed.pos.store8 e out (zero _) (.inr (valid 14 (by decide))) (.inl rfl)
      0 compare32 (d:=slot s 44) (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp)
      (slotGrant s (by decide)) (slotAligned e (by decide))
    have obs : observe (offset base (compareOff+32)) (compareOff+32) v =
        touch base (compareOff+32) true (slot s 44) 8 := by rw [← reg14 out];rfl
    rw [obs] at p1
    obtain ⟨u,l,j⟩ := compareReturn (v:=0) e
      ⟨r.fixed.save e b (by decide) (by decide),r.ret.stored,storedWord e (slotGrant s (by decide)) _⟩
    exact ⟨u,q.trans (p1.trans l),j⟩

end Quic.PeerIDOk.RISCV64
