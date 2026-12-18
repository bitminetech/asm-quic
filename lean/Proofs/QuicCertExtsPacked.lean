import Proofs.QuicCertExtsCapacity
import Init.Data.BitVec.Lemmas

namespace Quic.CertExts
open EthLib.Networking.Libp2p.Tls

def pushByte (z : BitVec 64) (b : UInt8) : BitVec 64 :=
  (z <<< 8) ||| b.toBitVec.setWidth 64

def packed (xs : Key) := xs.foldl pushByte 0

def matchesHost (xs : Key) : Prop :=
  xs.length = 10 ∧ packed xs = 0x01040183a25a0101 ∧ xs.take 2 = [0x2b,6]

private theorem append_iff {w v : Nat} {a c : BitVec w} {b d : BitVec v} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro eq
    have l := congrArg (BitVec.extractLsb' v w) eq
    have r := congrArg (BitVec.extractLsb' 0 v) eq
    rw [BitVec.extractLsb'_append_eq_left,BitVec.extractLsb'_append_eq_left] at l
    rw [BitVec.extractLsb'_append_eq_right,BitVec.extractLsb'_append_eq_right] at r
    exact ⟨l,r⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem packEight (z : BitVec 64) (a b c d e f g h : UInt8) :
    [a,b,c,d,e,f,g,h].foldl pushByte z =
      (a.toBitVec ++ (b.toBitVec ++ (c.toBitVec ++ (d.toBitVec ++ (e.toBitVec ++ (f.toBitVec ++ (g.toBitVec ++ h.toBitVec))))))) := by
  have eq : z = z.setWidth 64 := by simp
  simp only [List.foldl_cons,List.foldl_nil,pushByte]
  conv => lhs; rw [eq]
  simp only [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  iterate 7 rw [BitVec.append_assoc,BitVec.setWidth_cast]
  rw [BitVec.setWidth_append_eq_right]

theorem matches_iff (xs : Key) : matchesHost xs ↔ xs = libp2pOid.data.toList := by
  constructor
  · rintro ⟨len,word,front⟩
    obtain ⟨u,v,a,b,c,d,e,f,g,h,rfl⟩ :
        ∃ u v a b c d e f g h, xs = [u,v,a,b,c,d,e,f,g,h] := by
      obtain _ | ⟨u,xs⟩ := xs
      · simp at len
      obtain _ | ⟨v,xs⟩ := xs
      · simp at len
      obtain _ | ⟨a,xs⟩ := xs
      · simp at len
      obtain _ | ⟨b,xs⟩ := xs
      · simp at len
      obtain _ | ⟨c,xs⟩ := xs
      · simp at len
      obtain _ | ⟨d,xs⟩ := xs
      · simp at len
      obtain _ | ⟨e,xs⟩ := xs
      · simp at len
      obtain _ | ⟨f,xs⟩ := xs
      · simp at len
      obtain _ | ⟨g,xs⟩ := xs
      · simp at len
      obtain _ | ⟨h,xs⟩ := xs
      · simp at len
      cases xs with
      | nil => exact ⟨u,v,a,b,c,d,e,f,g,h,rfl⟩
      | cons => simp at len
    simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at front
    change [a,b,c,d,e,f,g,h].foldl pushByte (pushByte (pushByte 0 u) v) = _ at word
    rw [packEight] at word
    have target : (0x01040183a25a0101 : BitVec 64) =
        ((1#8 ++ (4#8 ++ (1#8 ++ (131#8 ++ (162#8 ++ (90#8 ++ (1#8 ++ 1#8)))))))) := by decide
    rw [target] at word
    obtain ⟨ha,word⟩ := (append_iff (w := 8) (v := 56)).mp word
    obtain ⟨hb,word⟩ := (append_iff (w := 8) (v := 48)).mp word
    obtain ⟨hc,word⟩ := (append_iff (w := 8) (v := 40)).mp word
    obtain ⟨hd,word⟩ := (append_iff (w := 8) (v := 32)).mp word
    obtain ⟨he,word⟩ := (append_iff (w := 8) (v := 24)).mp word
    obtain ⟨hf,word⟩ := (append_iff (w := 8) (v := 16)).mp word
    obtain ⟨hg,hh⟩ := (append_iff (w := 8) (v := 8)).mp word
    rcases front with ⟨rfl,rfl⟩
    have ea : a = 1 := UInt8.toBitVec_inj.mp ha
    subst a
    have eb : b = 4 := UInt8.toBitVec_inj.mp hb
    subst b
    have ec : c = 1 := UInt8.toBitVec_inj.mp hc
    subst c
    have ed : d = 131 := UInt8.toBitVec_inj.mp hd
    subst d
    have ee : e = 162 := UInt8.toBitVec_inj.mp he
    subst e
    have ef : f = 90 := UInt8.toBitVec_inj.mp hf
    subst f
    have eg : g = 1 := UInt8.toBitVec_inj.mp hg
    subst g
    have eh : h = 1 := UInt8.toBitVec_inj.mp hh
    subst h
    rfl
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

end Quic.CertExts
