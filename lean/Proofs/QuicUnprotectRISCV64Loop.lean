import Proofs.QuicUnprotectRISCV64Byte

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


open Quic.HeapFree.RISCV64 (Condition)

def byteLog (base : Address) (s : RAMMachine) (i : Nat) :=
  [quiet base 124,touch base 126 false (atByte (pointers s).source i) 1,
   touch base 130 true (atByte (pointers s).hp.sample i) 1,
   quiet base 134,quiet base 136,quiet base 138,quiet base 140]

theorem afterStore {d : BitVec (8*n)} {pc' : Nat} (pos : At p base s (store p t next a n d) pc')
    (h : HasWord t j v) : HasWord (store p t next a n d) j v := h.stored

theorem oneByte (e : Entry p base s perm) (fit : (pointers s).fits)
    (h : Moving p base s z t i (k+1)) (sum : i+(k+1) = 16) :
    ∃ u, Path base t (byteLog base s i) u ∧ Moving p base s z u (i+1) k := by
  obtain ⟨p124,a126⟩ := h.pos.branch (dest:=142) e h.count (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .eq 18 site124 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  have nz : BitVec.ofNat 64 (k+1) ≠ 0 := by
    rw [ne_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change k+1 ≠ 0
    omega
  simp only [Condition.holds,nz,decide_false,Bool.false_eq_true,if_false] at p124 a126
  have read {w : RAMMachine} (src : HasWord w 11 (atByte (pointers s).source i)) :
      observe (offset base 126) 126 w = touch base 126 false (atByte (pointers s).source i) 1 := by
    simp only [observe,reg11 src];rfl
  have write {w : RAMMachine} (dst : HasWord w 10 (atByte (pointers s).hp.sample i)) :
      observe (offset base 130) 130 w = touch base 130 true (atByte (pointers s).hp.sample i) 1 := by
    simp only [observe,reg10 dst];rfl
  obtain ⟨p126,a130⟩ := a126.load1 e h.src.skip (.inr (valid 11 (by decide))) 15 (valid 15 (by decide))
    0 site126 (d:=atByte (pointers s).source i) (BitVec.add_zero _) (sourceGrant fit (by omega)) (Nat.mod_one _)
  have dst := carried a130 h.dst.skip (by decide)
  obtain ⟨p130,a134⟩ := a130.store1 e dst (written a130 (by decide))
    (.inr (valid 10 (by decide))) (.inr (valid 15 (by decide))) 0 site130
    (d:=atByte (pointers s).hp.sample i) (BitVec.add_zero _) (sampleGrant (by omega)) (Nat.mod_one _)
  erw [read h.src.skip] at p126
  erw [write dst] at p130
  obtain ⟨p134,a136⟩ := a134.addi e dst.stored (.inr (valid 10 (by decide)))
    10 (valid 10 (by decide)) 1 site134
  obtain ⟨p136,a138⟩ := a136.addi e (carried a136 (afterStore a134 (carried a130 h.src.skip (by decide))) (by decide))
    (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 1 site136
  obtain ⟨p138,a140⟩ := a138.addi e (carried a138 (carried a136
    (afterStore a134 (carried a130 h.count.skip (by decide))) (by decide)) (by decide))
    (.inr (valid 12 (by decide))) 12 (valid 12 (by decide)) (-1) site138
  have dec : BitVec.ofNat 64 (k+1) + sign_extend (m:=64) (-1 : BitVec 12) = BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
  rw [dec] at p138 a140
  obtain ⟨p140,a⟩ := a140.go (dest:=124) e (-16) site140 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  refine ⟨_,(p124.trans (p126.trans (p130.trans (p134.trans (p136.trans (p138.trans p140)))))),a,
    ((carried a140 (carried a138 (carried a136 (afterStore a134 (carried a130 h.sp.skip (by decide))) (by decide)) (by decide)) (by decide)).jump),
    ((carried a140 (carried a138 (carried a136 (afterStore a134 (carried a130 h.key.skip (by decide))) (by decide)) (by decide)) (by decide)).jump),
    ((carried a140 (carried a138 (carried a136 (afterStore a134 (carried a130 h.packet.skip (by decide))) (by decide)) (by decide)) (by decide)).jump),
    ((carried a140 (carried a138 (carried a136 (afterStore a134 (carried a130 h.off.skip (by decide))) (by decide)) (by decide)) (by decide)).jump),
    ((carried a140 (carried a138 (carried a136 (afterStore a134 (carried a130 h.scratch.skip (by decide))) (by decide)) (by decide)) (by decide)).jump),
    (initializedJump (initializedSet (initializedSet (initializedSet (initializedWrite (initializedSet (initializedSkip h.init))))))),?_,?_,
    (written a140 (by decide)).jump,?_⟩
  · rw [←plus]
    exact ((carried a140 (carried a138 (written a136 (by decide)) (by decide)) (by decide)).jump)
  · rw [←plus]
    exact ((carried a140 (written a138 (by decide)) (by decide)).jump)
  · exact extendByte (next:=offset base 134) e fit (by omega) h.data

#print axioms oneByte
end Quic.Unprotect.RISCV64
