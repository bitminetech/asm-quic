import Proofs.QuicHkdfExtractRISCV64Clear
import Proofs.QuicHkdfExtractRISCV64Init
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


theorem At.zeroRet (h : At p base s t (zeroOff+32)) (e : Entry p base s perm)
    (even : m % 2 = 0) (ra : HasWord t 1 (offset base m)) :
    let u := jumped t (offset base (zeroOff+34)) (offset base m)
    Path base t [quiet base (zeroOff+32)] u ∧ At p base s u m := by
  have f := stageFrame h (offset base (zeroOff+34))
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base (zeroOff+34))).regs.get? .x1 = some (offset base m) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (aligned e (off:=m) even) zca cfi
  exact ⟨h.one e zero32 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩


def zeroIn (base : Address) (s : RAMMachine) :=
  [touch base zeroOff false (slot s 48) 8,quiet base (zeroOff+2)]

theorem zeroEnter (e : Entry p base s perm) (pos : At p base s t zeroOff)
    (h : Held p s t) (ra : HasWord t 1 (offset base m))
    (dest : HasWord t 10 (offset (stack s) off)) (ptr : HasWord t 11 (slot s 48))
    (count : rd p t (slot s 48) = 32) :
    ∃ u, Path base t (zeroIn base s) u ∧ Clearing p base s t u m off 0 := by
  obtain ⟨p0,a2⟩ := pos.load8 e ptr (.inr (valid 11 (by decide))) 11 (valid 11 (by decide))
    0 zero0 (show slot s 48 + sign_extend (m:=64) (0 : BitVec 12) = slot s 48 from BitVec.add_zero _)
    (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  unfold rd at count
  rw [count] at p0 a2
  have obs : observe (offset base zeroOff) zeroOff t = touch base zeroOff false (slot s 48) 8 := by
    rw [← reg11 ptr];rfl
  rw [obs] at p0
  obtain ⟨p2,a4⟩ := a2.addi e (zero _) (.inl rfl) 13 (valid 13 (by decide)) 8 zero2
  rw [show (0 : Address)+sign_extend (m:=64) (8 : BitVec 12) = 8 from BitVec.zero_add _] at p2 a4
  exact ⟨_,p0.trans p2,a4,heldSet a4 (heldSet a2 h (by decide)) (by decide),
    carried a4 (carried a2 ra (by decide)) (by decide),
    carried a4 (carried a2 dest (by decide)) (by decide),
    carried a4 (written a2 (by decide)) (by decide),written a4 (by decide),
    Delta.refl,fun _ bad => by omega⟩

theorem clearNext (e : Entry p base s perm) (h : Clearing p base s z t m off k)
    (lo : 104 ≤ off) (hi : off+32 ≤ 224) (al : off % 8 = 0)
    (multiple : k % 8 = 0) (fit : k+8 ≤ 32) :
    ∃ u, Path base t (zeroWordLog base (stack s) off k) u ∧ Clearing p base s z u m off (k+8) := by
  obtain ⟨a,p1,r⟩ := clearTest e h
  rw [if_neg (by omega : ¬ 32-k < 8)] at r
  obtain ⟨b,p2,f⟩ := clearStore e r lo hi al multiple fit
  obtain ⟨c,p3,g⟩ := clearAdvance e f fit
  exact ⟨c,p1.trans (p2.trans p3),g⟩

def zeroEnd (base : Address) :=
  [quiet base (zeroOff+4),quiet base (zeroOff+18),quiet base (zeroOff+30),quiet base (zeroOff+32)]

def Blank (p : Placement) (s t : RAMMachine) (off : Nat) :=
  ∀ j < 32, (view p t).byteAt (offset (stack s) (off+j)) = 0

theorem zeroExit (e : Entry p base s perm) (h : Clearing p base s z t m off 32)
    (even : m % 2 = 0) :
    ∃ u, Path base t (zeroEnd base) u ∧ At p base s u m ∧ Held p s u ∧
      Delta (stack s) off 32 (view p z).byteAt (view p u).byteAt ∧ Blank p s u off := by
  obtain ⟨v,p4,r⟩ := clearTest e h
  change Clearing p base s z v m off 32 (zeroOff+18) at r
  have left : HasWord v 11 0 := r.left
  obtain ⟨p18,a30⟩ := r.pos.branch (dest:=zeroOff+30) e left (.inr (valid 11 (by decide)))
    (zero _) (.inl rfl) .eq 12 zero18 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos rfl] at p18 a30
  obtain ⟨p30,a32⟩ := a30.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 zero30
  obtain ⟨p32,last⟩ := a32.zeroRet e even (carried a32 r.ret.jump (by decide))
  exact ⟨_,p4.trans (p18.trans (p30.trans p32)),last,(heldSet a32 r.held.jump (by decide)).jump,
    r.changed,r.filled⟩

def zeroLog (base : Address) (s : RAMMachine) (off : Nat) :=
  zeroIn base s ++ (zeroWordLog base (stack s) off 0 ++
    (zeroWordLog base (stack s) off 8 ++ (zeroWordLog base (stack s) off 16 ++
      (zeroWordLog base (stack s) off 24 ++ zeroEnd base))))

theorem zeroLeaf (e : Entry p base s perm) (pos : At p base s t zeroOff)
    (h : Held p s t) (ra : HasWord t 1 (offset base m))
    (dest : HasWord t 10 (offset (stack s) off)) (ptr : HasWord t 11 (slot s 48))
    (count : rd p t (slot s 48) = 32) (even : m % 2 = 0)
    (lo : 104 ≤ off) (hi : off+32 ≤ 224) (al : off % 8 = 0) :
    ∃ u, Path base t (zeroLog base s off) u ∧ At p base s u m ∧ Held p s u ∧
      Delta (stack s) off 32 (view p t).byteAt (view p u).byteAt ∧ Blank p s u off := by
  obtain ⟨v,q,a⟩ := zeroEnter e pos h ra dest ptr count
  obtain ⟨_,p0,b⟩ := clearNext e a lo hi al (by decide) (by decide)
  obtain ⟨_,p8,c⟩ := clearNext e b lo hi al (by decide) (by decide)
  obtain ⟨_,p16,d⟩ := clearNext e c lo hi al (by decide) (by decide)
  obtain ⟨_,p24,f⟩ := clearNext e d lo hi al (by decide) (by decide)
  obtain ⟨u,r,rest⟩ := zeroExit e f even
  exact ⟨u,q.trans (p0.trans (p8.trans (p16.trans (p24.trans r)))),rest⟩

end Quic.HkdfExtract.RISCV64
