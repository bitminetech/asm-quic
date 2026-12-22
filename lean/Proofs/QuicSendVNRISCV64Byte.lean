import Proofs.QuicSendVNRISCV64Chunk


noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def byteMoveLog (base : Address) (root : Nat) (l : Layout) (src : Address) (off k : Nat) :=
  [touch base (root+30) false (offset src k) 1,touch base (root+34) true (cursor l (off+k)) 1,
   quiet base (root+38),quiet base (root+40),quiet base (root+42),quiet base (root+44)]

theorem byteMove (e : Entry p base s perm) (o : Origin root)
    (h : Moving p base src s z t root (root+30) off m len k)
    (extent : ReadSpan p s src off len) (_room : len ≤ 128) (fit : k+1 ≤ len) :
    ∃ u, Path base t (byteMoveLog base root (data p s) src off k) u ∧
      Moving p base src s z u root (root+28) off m len (k+1) := by
  have op30 : Certified (root+30) 4 (.LOAD (0, r 11, r 15, true, 1)) := by
    rcases o with rfl|rfl|rfl|rfl
    · exact child30
    · exact site286
    · exact site370
    · exact site156
  have op34 : Certified (root+34) 4 (.STORE (0, r 15, r 10, 1)) := by
    rcases o with rfl|rfl|rfl|rfl
    · exact child34
    · exact site290
    · exact site374
    · exact site160
  have op38 : Certified (root+38) 2 (.ITYPE (1, r 10, r 10, .ADDI)) := by
    rcases o with rfl|rfl|rfl|rfl
    · exact child38
    · exact site294
    · exact site378
    · exact site164
  have op40 : Certified (root+40) 2 (.ITYPE (1, r 11, r 11, .ADDI)) := by
    rcases o with rfl|rfl|rfl|rfl
    · exact child40
    · exact site296
    · exact site380
    · exact site166
  have op42 : Certified (root+42) 2 (.ITYPE (-1, r 12, r 12, .ADDI)) := by
    rcases o with rfl|rfl|rfl|rfl
    · exact child42
    · exact site298
    · exact site382
    · exact site168
  have op44 : Certified (root+44) 2 (.JAL (-16, r 0)) := by
    rcases o with rfl|rfl|rfl|rfl
    · exact child44
    · exact site300
    · exact site384
    · exact site170
  have obs0 : ∀ m, HasWord m 11 (offset src k) →
      observe (offset base (root+30)) (root+30) m = touch base (root+30) false (offset src k) 1 := by
    intro m v
    rw [← reg11 v];rcases o with rfl|rfl|rfl|rfl <;> rfl
  have obs1 : ∀ m, HasWord m 10 (cursor (data p s) (off+k)) →
      observe (offset base (root+34)) (root+34) m = touch base (root+34) true (cursor (data p s) (off+k)) 1 := by
    intro m v
    rw [← reg10 v];rcases o with rfl|rfl|rfl|rfl <;> rfl
  have obs2 : ∀ m,
      observe (offset base (root+38)) (root+38) m = quiet base (root+38) := by
    intro m
    rcases o with rfl|rfl|rfl|rfl <;> rfl
  have obs3 : ∀ m,
      observe (offset base (root+40)) (root+40) m = quiet base (root+40) := by
    intro m
    rcases o with rfl|rfl|rfl|rfl <;> rfl
  have obs4 : ∀ m,
      observe (offset base (root+42)) (root+42) m = quiet base (root+42) := by
    intro m
    rcases o with rfl|rfl|rfl|rfl <;> rfl
  have obs5 : ∀ m,
      observe (offset base (root+44)) (root+44) m = quiet base (root+44) := by
    intro m
    rcases o with rfl|rfl|rfl|rfl <;> rfl
  have align : (offset src k).toNat % 1 = 0 := by omega
  have destAlign : (cursor (data p s) (off+k)).toNat % 1 = 0 := by omega
  have grant := extent.permit (offset src k) 1 ⟨by decide,k,fit,rfl,align⟩
  have lenBound := extent.toSpan.length
  have ok := queueWrite (i:=off+k) (n:=1) extent.slot (by omega) (by decide) destAlign
  obtain ⟨p0,a⟩ := h.live.pos.load1 e h.src (.inr (valid 11 (by decide))) 15 (valid 15 (by decide))
    0 op30 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp) grant align
  rw [obs0 _ h.src] at p0
  have f := h.temp a (by decide)
  obtain ⟨p1,b⟩ := a.store1 e f.dest (written a (by decide)) (.inr (valid 10 (by decide))) (.inr (valid 15 (by decide)))
    0 op34 (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp [cursor]) ok destAlign
  change Path base _ [observe (offset base (root+34)) (root+34) _] _ at p1
  rw [obs1 _ f.dest] at p1
  have narrow (v : BitVec 8) : (v.zeroExtend 64).setWidth (8 * 1) = v := by simp
  simp only [mappedBytes,narrow] at p1 b
  have g := f.live.emit b (byteKept e f.live.keep extent fit f.live.pos ok)
  obtain ⟨p2,c⟩ := b.addi e f.dest.stored (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 1 op38
  have adv : cursor (data p s) (off+k) + sign_extend (m:=64) (1 : BitVec 12) = cursor (data p s) (off+(k+1)) :=
    incCursor _ _ _ 1
  rw [adv] at p2 c
  have h2 := g.other c (by decide) (by decide)
  obtain ⟨p3,d⟩ := c.addi e (carried c f.src.stored (by decide)) (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 1 op40
  have adv' : offset src k + sign_extend (m:=64) (1 : BitVec 12) = offset src (k+1) :=
    addOffset _ _ 1
  rw [adv'] at p3 d
  have h3 := h2.other d (by decide) (by decide)
  obtain ⟨p4,l⟩ := d.addi e (carried d (carried c f.num.stored (by decide)) (by decide))
    (.inr (valid 12 (by decide))) 12 (valid 12 (by decide)) (-1) op42
  have less : BitVec.ofNat 64 (len-k) + sign_extend (m:=64) (-1 : BitVec 12) =
      BitVec.ofNat 64 (len-(k+1)) := by
    rw [show sign_extend (m:=64) (-1 : BitVec 12) = -(BitVec.ofNat 64 1) by decide]
    exact decCount (i:=1) fit
  rw [less] at p4 l
  have h4 := h3.other l (by decide) (by decide)
  obtain ⟨p5,j⟩ := l.go (dest:=(root+28)) e (-16) op44
    (by rcases o with rfl|rfl|rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl)
    (by rcases o with rfl|rfl|rfl|rfl <;> decide)
  change Path base _ [observe (offset base (root+38)) (root+38) _] _ at p2
  rw [obs2] at p2
  change Path base _ [observe (offset base (root+40)) (root+40) _] _ at p3
  rw [obs3] at p3
  change Path base _ [observe (offset base (root+42)) (root+42) _] _ at p4
  rw [obs4] at p4
  change Path base _ [observe (offset base (root+44)) (root+44) _] _ at p5
  rw [obs5] at p5
  refine ⟨_,p0.trans (p1.trans (p2.trans (p3.trans (p4.trans p5)))),h4.jump j,
    (carried l (carried d (written c (by decide)) (by decide)) (by decide)).jump,
    (carried l (written d (by decide)) (by decide)).jump,(written l (by decide)).jump,
    fun eq => (carried l (carried d (carried c (f.ret eq).stored (by decide)) (by decide)) (by decide)).jump⟩


end Quic.SendVN.RISCV64
