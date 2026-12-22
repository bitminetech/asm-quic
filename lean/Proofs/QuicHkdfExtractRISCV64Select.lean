import Proofs.QuicHkdfExtractRISCV64Blanks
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


abbrev Payload (p : Placement) (s t : RAMMachine) (src : Address) (off : Nat) :=
  Filled (view p s).byteAt (view p t).byteAt src (atByte (stack s) off)

theorem sourceSpan (e : Entry p base s perm) (which : src = (pointers s).salt ∨ src = (pointers s).ikm)
    (ne : src ≠ 0) (lo : 104 ≤ off) (hi : off+32 ≤ 224) :
    ReadSpan p s src off 32 := by
  have g : Source (bottom s) 1312 src := by
    rcases which with rfl|rfl
    · exact e.buffers.salt
    · exact e.buffers.ikm
  exact ⟨lo,hi,by decide,fun _ _ grant => .inr ⟨_,which,ne,grant⟩,
    fun _ hj hit => g.away ne hj (narrow e hit)⟩

structure Selected (p : Placement) (base src : Address) (s t u : RAMMachine)
    (pc off other : Nat) : Prop where
  pos : At p base s u pc
  held : Held p s u
  headers : Headers p s u
  filled : Payload p s u src off
  keep : ∀ j < 32, (view p u).byteAt (atByte (atByte (stack s) other) j) =
    (view p t).byteAt (atByte (atByte (stack s) other) j)

def selectLog90 (base : Address) (s : RAMMachine) :=
  [quiet base 90] ++ if (pointers s).salt = 0 then [] else
    [quiet base 92,
    quiet base 94,
    quiet base 96] ++ copyLog base (stack s) (stack s) (pointers s).salt 100 136 32

theorem select90 (e : Entry p base s perm) (a90 : At p base s t 90)
    (h90 : Held p s t) (hd : Headers p s t) (clear : Blank p s t 136) :
    ∃ u, Path base t (selectLog90 base s) u ∧ Selected p base (pointers s).salt s t u 170 136 192 := by
  obtain ⟨p90,next⟩ := a90.branch (dest:=170) e h90.salt (.inr (valid 9 (by decide)))
    (zero _) (.inl rfl) .eq 80 site90 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p90 next
  unfold selectLog90
  split
  next null =>
    rw [if_pos null] at p90
    rw [if_pos null,if_pos null] at next
    refine ⟨_,p90,next,h90.jump,?_,?_,fun _ _ => rfl⟩
    · exact ⟨hd.salt,hd.ikm⟩
    · apply Filled.zero null
      intro i hi
      rw [plus]
      exact clear i hi
  next ne =>
    rw [if_neg ne] at p90
    rw [if_neg ne,if_neg ne] at next
    have a92 := next
    have h92 := h90.skip (x:=offset base 92)
    obtain ⟨p92,a94⟩ := a92.addi e h92.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 136 site92
    rw [show stack s + sign_extend (m:=64) (136 : BitVec 12) = slot s 17 from rfl] at p92 a94
    have h94 := heldSet a94 h92 (by decide)
    obtain ⟨p94,a96⟩ := a94.addReg e (zero _) h94.salt (.inl rfl)
      (.inr (valid 9 (by decide))) 11 (valid 11 (by decide)) site94
    rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p94 a96
    have h96 := heldSet a96 h94 (by decide)
    obtain ⟨p96,a100⟩ := a96.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site96
    rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p96 a100
    have h100 := heldSet a100 h96 (by decide)
    have span := sourceSpan (off:=136) e (.inl rfl) ne (by decide) (by decide)
    obtain ⟨u,run,f⟩ := copy (i:=100) e (.inl rfl) span
      ⟨a100,h100,(carried a100 (carried a96 (written a94 (by decide)) (by decide)) (by decide)),(carried a100 (written a96 (by decide)) (by decide)),(written a100 (by decide))⟩
    obtain ⟨v,d1,d2⟩ := f.changed
    rw [readSet,readSet,readSet,readSkip] at d1
    have hd' := hd.keep e d1 (by decide) (by decide) (by decide)
    refine ⟨u,p90.trans ((p92.trans (p94.trans (p96))).trans run),f.pos,f.held,
      hd'.keep e d2 (by decide) (by decide) (by decide),?_,?_⟩
    · apply Filled.copy ne
      intro i hi
      rw [plus]
      exact f.bytes i hi
    · intro i hi
      exact (d2.payload (k:=192) (floor e) (by decide) (by decide) (by decide) i hi).trans
        (d1.payload (floor e) (by decide) (by decide) (by decide) i hi)

def selectLog170 (base : Address) (s : RAMMachine) :=
  [quiet base 170] ++ if (pointers s).ikm = 0 then [] else
    [quiet base 174,
    quiet base 176,
    quiet base 178] ++ copyLog base (stack s) (stack s) (pointers s).ikm 182 192 32

theorem select170 (e : Entry p base s perm) (a170 : At p base s t 170)
    (h170 : Held p s t) (hd : Headers p s t) (clear : Blank p s t 192) :
    ∃ u, Path base t (selectLog170 base s) u ∧ Selected p base (pointers s).ikm s t u 252 192 136 := by
  obtain ⟨p170,next⟩ := a170.branch (dest:=252) e h170.ikm (.inr (valid 18 (by decide)))
    (zero _) (.inl rfl) .eq 82 site170 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at p170 next
  unfold selectLog170
  split
  next null =>
    rw [if_pos null] at p170
    rw [if_pos null,if_pos null] at next
    refine ⟨_,p170,next,h170.jump,?_,?_,fun _ _ => rfl⟩
    · exact ⟨hd.salt,hd.ikm⟩
    · apply Filled.zero null
      intro i hi
      rw [plus]
      exact clear i hi
  next ne =>
    rw [if_neg ne] at p170
    rw [if_neg ne,if_neg ne] at next
    have a174 := next
    have h174 := h170.skip (x:=offset base 174)
    obtain ⟨p174,a176⟩ := a174.addi e h174.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 192 site174
    rw [show stack s + sign_extend (m:=64) (192 : BitVec 12) = slot s 24 from rfl] at p174 a176
    have h176 := heldSet a176 h174 (by decide)
    obtain ⟨p176,a178⟩ := a176.addReg e (zero _) h176.ikm (.inl rfl)
      (.inr (valid 18 (by decide))) 11 (valid 11 (by decide)) site176
    rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p176 a178
    have h178 := heldSet a178 h176 (by decide)
    obtain ⟨p178,a182⟩ := a178.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 32 site178
    rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p178 a182
    have h182 := heldSet a182 h178 (by decide)
    have span := sourceSpan (off:=192) e (.inr rfl) ne (by decide) (by decide)
    obtain ⟨u,run,f⟩ := copy (i:=182) e (.inr rfl) span
      ⟨a182,h182,(carried a182 (carried a178 (written a176 (by decide)) (by decide)) (by decide)),(carried a182 (written a178 (by decide)) (by decide)),(written a182 (by decide))⟩
    obtain ⟨v,d1,d2⟩ := f.changed
    rw [readSet,readSet,readSet,readSkip] at d1
    have hd' := hd.keep e d1 (by decide) (by decide) (by decide)
    refine ⟨u,p170.trans ((p174.trans (p176.trans (p178))).trans run),f.pos,f.held,
      hd'.keep e d2 (by decide) (by decide) (by decide),?_,?_⟩
    · apply Filled.copy ne
      intro i hi
      rw [plus]
      exact f.bytes i hi
    · intro i hi
      exact (d2.payload (k:=136) (floor e) (by decide) (by decide) (by decide) i hi).trans
        (d1.payload (floor e) (by decide) (by decide) (by decide) i hi)

end Quic.HkdfExtract.RISCV64
