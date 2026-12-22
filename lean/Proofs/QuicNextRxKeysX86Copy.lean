import Proofs.QuicNextRxKeysX86Calls
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}


open Quic.ExpandLabel (collect collect_eq collect_split)
open Quic.DeriveKeys (pos)

theorem eqWord {m n : Mem} {b : Val}
    (h : m.readSize .q a = n.readSize .q b) : collect m.read a 8 = collect n.read b 8 := by
  apply collect_eq
  intro i hi
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold atByte
  rw [← readNBit m a 8 i j hi hj (by omega),← readNBit n b 8 i j hi hj (by omega)]
  change m.readN a 8 = n.readN b 8 at h
  rw [h]

def putPair (m : Mem) (a b : Val) :=
  (m.writeSize .q b (m.readSize .q a)).writeSize .q (b+8) (m.readSize .q (a+8))

theorem pairCopy (m : Mem) (a b : Val) :
    collect (putPair m a b).read b 16 = collect m.read a 16 := by
  rw [collect_split _ b 8 8,collect_split m.read a 8 8]
  have join {x y z w : List UInt8} (h : x = y) (k : z = w) : x ++ z = y ++ w := by rw [h,k]
  apply join
  · apply eqWord
    refine Eq.trans ?_ (read_write_word m b (m.readSize .q a))
    apply read_word_unchanged
    intro i hi
    apply writeN_outside
    intro j hj eq
    change j < 8 at hj
    change offset b i = offset b 8 + BitVec.ofNat 64 j at eq
    rw [Quic.MessageHash.addOffset] at eq
    have := Quic.MessageHash.offsetInj (by omega) (by omega) eq
    omega
  · exact eqWord (read_write_word (m.writeSize .q b (m.readSize .q a)) (b+8) (m.readSize .q (a+8)))

theorem writeAwayPart (m : Mem) (b : Val) (v : Val) (fit : b.toNat+8 ≤ 2^64)
    (x : Val) (far : ¬within b 8 x) : (m.writeSize .q b v).read x = m.read x := by
  apply writeN_outside
  rintro i hi rfl
  exact far (Quic.HkdfExtract.inside fit hi)

theorem pairAway (m : Mem) (a b : Val) (fit : b.toNat+16 ≤ 2^64)
    (x : Val) (far : ¬within b 16 x) : (putPair m a b).read x = m.read x := by
  have loc : (b+8).toNat = b.toNat+8 := pos fit (i:=8) (by decide)
  unfold putPair
  unfold within at far
  rw [writeAwayPart _ (b+8) _ (by omega) _ (by unfold within;omega),
    writeAwayPart _ b _ (by omega) _ (by unfold within;omega)]

end Quic.NextRxKeys.X86_64
