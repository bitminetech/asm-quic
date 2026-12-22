import Proofs.QuicSendVNAction

namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (Completed fullyWritten address addressNat inBounds)

set_option maxHeartbeats 1600000
variable {m b t : View} {rd wr : Words} {l : Layout} {a entry req out sp ret : Address}
variable {n i : Nat} {sf : Address → Prop}

theorem readBytes (endian : LittleEndian rd m)
    (bytes : ∀ i < 8, m (offset a i) = Quic.Action.byte n i) :
    rd a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    ((endian a _ byteFits).trans (bytes _ byteFits))
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  rw [Quic.Action.byte,BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
  simp [inside,bitFits,bitSplit]

def Layout.size (l : Layout) := actionSize l.d l.s
def Layout.used (l : Layout) := 24 + l.count
def Layout.fits (l : Layout) := l.used + l.size ≤ l.extent

structure Reserved (l : Layout) (m t : View) (sf : Address → Prop) : Prop where
  room : l.fits
  count : ∀ i < 8, t (offset (l.actions+16) i) = Quic.Action.byte (l.count+l.size) i
  length : ∀ i < 8, t (offset l.slot i) = Quic.Action.byte l.size i
  kind : ∀ i < 8, t (offset (l.slot+8) i) = Quic.Action.byte 1 i
  padding : ∀ i, 64 + packetSize l.d l.s ≤ i → i < l.size → t (offset l.slot i) = 0
  frame : ∀ a, sf a → Outside a (l.actions+16) 8 → Outside a l.slot l.size → t a = m a

theorem reserve (done : Completed (actionKey l entry req out sp ret) 1 b t)
    (fit : l.fits) (limit : l.actions.toNat + l.extent ≤ 2^64)
    (prior : ∀ a, sf a → b a = m a)
    (stack : ∀ a, sf a → Outside a out 8) :
    Reserved l m t sf ∧ (∀ i < 8, t (offset out i) = Quic.Action.byte l.used i) := by
  obtain ⟨action,count,output⟩ := fullyWritten done fit
  have bytes (j : Nat) (hj : j < l.size) :
      t (offset l.slot j) = Quic.Action.actionByte ⟨1,l.size⟩ j := by
    rw [Layout.slot,plus]
    exact action _ hj
  refine ⟨⟨fit,?_,?_,?_,?_,?_⟩,output⟩
  · intro i hi
    change t (offset (offset l.actions 16) i) = _
    rw [plus]
    exact count i hi
  · intro i hi
    have low : 80 ≤ l.size := by unfold Layout.size actionSize packetSize;omega
    rw [bytes _ (by omega),Quic.Action.actionByte,if_pos hi]
  · intro i hi
    have low : 80 ≤ l.size := by unfold Layout.size actionSize packetSize;omega
    change t (offset (offset l.slot 8) i) = _
    rw [plus,bytes _ (by omega),Quic.Action.actionByte,if_neg (by omega),
      if_pos (by unfold Quic.Action.actionHeader;omega),Nat.add_sub_cancel_left]
    rfl
  · intro i hi hj
    rw [bytes _ hj,Quic.Action.actionByte,if_neg (by omega),if_neg (by unfold Quic.Action.actionHeader;omega)]
  · intro a free c z
    refine Eq.trans ?_ (prior a free)
    by_cases inList : (Region.mk l.actions l.extent).Contains a
    · obtain ⟨i,hi,rfl⟩ := inBounds (r:=⟨l.actions,l.extent⟩) limit inList
      dsimp only at c z ⊢
      change i < l.extent at hi
      have h := done.1 i hi
      have commit : (actionKey l entry req out sp ret).commit 1 =
          some ⟨l.count+l.size,l.used,⟨1,l.size⟩⟩ := Quic.Action.append_eq_some fit
      rw [commit] at h
      change t (address l.actions i) = Quic.Action.stateByte (fun j => b (address l.actions j))
        (some ⟨l.count+l.size,l.used,⟨1,l.size⟩⟩) i at h
      have full : 24+l.count+l.size ≤ l.extent := fit
      have low : 80 ≤ l.size := by unfold Layout.size actionSize packetSize;omega
      have at16 : (l.actions+16).toNat = l.actions.toNat+16 :=
        addressNat (i:=16) (by omega)
      have start : l.slot.toNat = l.actions.toNat+(24+l.count) :=
        addressNat (i:=24+l.count) (by omega)
      unfold Outside at c z
      rw [addressNat (by omega),at16] at c
      rw [addressNat (by omega),start] at z
      simp only [Quic.Action.stateByte,Layout.used,if_neg (by omega : ¬(16 ≤ i ∧ i < 24)),
        if_neg (by omega : ¬(24+l.count ≤ i ∧ i < 24+l.count+l.size))] at h
      exact h
    · refine done.2.2 a inList ?_
      have := stack a free
      change ¬(out.toNat ≤ a.toNat ∧ a.toNat < out.toNat+8)
      unfold Outside at this
      omega

end Quic.SendVN
