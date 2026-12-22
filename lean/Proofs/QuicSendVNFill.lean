import Proofs.QuicSendVNAdvance
import Proofs.QuicSendVNAssembly

namespace Quic.SendVN
open Quic.Baseline
open Quic.Action.Registered (insideOverwrite outsideOverwrite)

variable {l : Layout} {p : Pointers} {sf valid : Address → Prop}
variable {rd wr : Words} {m t u : View} {i j n : Nat} {xs ys : List UInt8}

structure Filled (l : Layout) (p : Pointers) (m t : View) (n : Nat) (xs : List UInt8) : Prop where
  prefixData : Prefix l p m t
  bound : n ≤ packetSize l.d l.s
  contents : collect t (offset l.slot 64) n = xs

theorem Filled.start (h : Prefix l p m t) : Filled l p m t 0 [] :=
  ⟨h,Nat.zero_le _,rfl⟩

theorem Filled.append (h : Filled l p m t i xs) (slot : Slot l p sf valid)
    (hi : i+j ≤ packetSize l.d l.s)
    (same : Changed sf (offset l.slot (64+i)) j t u)
    (bytes : collect u (offset l.slot (64+i)) j = ys) :
    Filled l p m u (i+j) (xs ++ ys) := by
  have len : 64 + packetSize l.d l.s ≤ l.size := slot.length
  refine ⟨h.prefixData.update slot (by omega) (by omega) same,hi,?_⟩
  rw [join,plus,bytes,slot.unchanged (by omega) (by omega) (.inl (by omega)) same,h.contents]

theorem Filled.keep (h : Filled l p m t i xs) (slot : Slot l p sf valid)
    (same : ∀ a, sf a → u a = t a) : Filled l p m u i xs := by
  have len : 64 + packetSize l.d l.s ≤ l.size := slot.length
  have := h.bound
  exact ⟨h.prefixData.keep slot same,h.bound,(slot.agree (by omega) same).trans h.contents⟩

def lead (l : Layout) (b : UInt8) : List UInt8 := [b ||| 128,0,0,0,0,UInt8.ofNat l.s]
def withSource (l : Layout) (m : View) (b : UInt8) := lead l b ++ collect m l.scid l.s
def withSize (l : Layout) (m : View) (b : UInt8) := withSource l m b ++ [UInt8.ofNat l.d]
def withIDs (l : Layout) (m : View) (b : UInt8) := withSize l m b ++ collect m l.dcid l.d

theorem advancedRead (g : Geometry rd p l sf valid) (slot : Slot l p sf valid)
    (r : Reserved l (advanced m rd p) t sf) (endian : LittleEndian wr t) :
    wr (p.node+256) = rd (p.node+256)+1 := by
  have ok : (Region.mk (p.node+256) 8).Valid := by
    unfold Region.Valid
    dsimp only
    rw [g.ctrNat];exact g.node.bound
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  have hi : bit / 8 < 8 := by omega
  have lo : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨a,b,c⟩ := g.counterByte slot hi
  have byte := endian (p.node+256) _ hi
  rw [r.frame _ a b c] at byte
  have byte : (wr (p.node+256)).extractLsb' (8*(bit/8)) 8 =
      (rd (p.node+256)+1).extractLsb' (8*(bit/8)) 8 :=
    byte.trans (insideOverwrite (bytes:=fun i => (rd (p.node+256)+1).extractLsb' (8*i) 8) ok hi)
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit%8)) byte
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb'] at octet
  simpa only [lo,decide_true,Bool.true_and,show 8*(bit/8)+bit%8 = bit by omega] using octet

theorem finishPacket (g : Geometry rd p l sf valid) (slot : Slot l p sf valid)
    (r : Reserved l (advanced m rd p) t sf) (endian : LittleEndian wr t)
    (eq : l = layout rd p)
    (filled : Filled l p m t (7+l.s+l.d+4) (withIDs l m (nonceByte m rd p) ++ [0,0,0,1])) :
    Effect m t rd wr p sf := by
  have adm : Admitted (inputs m rd p) := by
    apply admitted <;> rw [← eq]
    exact g.dBound
    exact g.sBound
    exact g.used
    exact g.countAlign
  have fit : Fits (inputs m rd p) := by
    unfold Fits
    rw [size_eq]
    simp only [inputs,← eq]
    exact slot.fit
  apply committed adm fit (advancedRead g slot r endian)
  · rw [← eq];exact readBytes endian r.count
  · rw [← eq]
    refine ⟨?_,word_read endian (readBytes endian r.kind),filled.prefixData.route,?_,?_,?_⟩
    · rw [size_eq,← eq];exact word_read endian (readBytes endian r.length)
    · simp only [inputs,length_collect,← eq];exact filled.prefixData.size
    · simp only [inputs,length_collect,← eq,packet]
      rw [show packetSize l.d l.s = 7+l.s+l.d+4 by unfold packetSize;omega]
      exact filled.contents
    · rw [size_eq]
      simp only [inputs,length_collect,← eq]
      exact r.padding
  · rw [← eq]
    intro a free ctr count body
    rw [r.frame _ free count body,advanced]
    apply outsideOverwrite
    unfold Region.Contains
    dsimp only
    unfold Outside at ctr
    omega

#print axioms finishPacket
end Quic.SendVN
