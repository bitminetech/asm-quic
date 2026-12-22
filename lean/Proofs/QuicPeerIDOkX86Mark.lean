import Proofs.QuicPeerIDOkX86Back
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def marked (s : Cpu) (m : Mem) (ret : Val) :=
  ((m.writeSize .b (loc s 190) 18).writeSize .b (loc s 191) 32).writeSize .q (spillAddress s 44) ret

structure Marked (s : Cpu) (m : Mem) : Prop where
  stable : Stable s m
  headers : m.readSize .q (buf s) = 152 ∧ m.readSize .q (buf s+8) = 24 ∧
    m.readSize .q (buf s+16) = BitVec.ofNat 64 (size s)
  data : collect m.read (buf s+24) (size s) = collect s.mem.read (host s) (size s)
  tag : m.read (loc s 190) = 18 ∧ m.read (loc s 191) = 32

theorem localBuf (s : Cpu) : buf s = loc s 32 := by
  unfold buf loc offset
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

theorem localDigest (s : Cpu) : digestPtr s = loc s 192 := by
  unfold digestPtr loc offset
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

theorem markedOk (e : Entry win base s) (h : Long base s t) (ret : Val) :
    Marked s (marked s t.mem ret) := by
  have bound := e.hostBound
  have same (j : Nat) (hj : j < 190) :
      (marked s t.mem ret).read (loc s j) = t.mem.read (loc s j) := by
    unfold marked
    rw [returnOther e (by omega),otherByte e (by omega) (by decide) (by omega),otherByte e (by omega) (by decide) (by omega)]
  have words (j : Nat) (hj : j+8 ≤ 56) :
      (marked s t.mem ret).readSize .q (loc s j) = t.mem.readSize .q (loc s j) := by
    apply read_word_unchanged
    intro k hk
    rw [locAdd]
    exact same _ (by omega)
  have hdr := h.header
  rw [Header,if_neg (by decide)] at hdr
  constructor
  · exact ((h.stable.byte e (by decide) _).byte e (by decide) _).call e ret
  · rw [localBuf,show loc s 32+8 = loc s 40 from locAdd s 32 8,
      show loc s 32+16 = loc s 48 from locAdd s 32 16,words 32 (by decide),words 40 (by decide),words 48 (by decide)]
    exact hdr
  · rw [localBuf,show loc s 32+24 = loc s 56 from locAdd s 32 24]
    refine Eq.trans ?_ h.bytes
    apply collect_same
    intro k hk
    rw [show offset (loc s 56) k = loc s (56+k) from locAdd s 56 k]
    exact same _ (by omega)
  · unfold marked
    rw [returnOther e (by decide),returnOther e (by decide)]
    rw [otherByte e (by decide) (by decide) (by decide),selfByte,selfByte]
    exact ⟨rfl,rfl⟩

end Quic.PeerIDOk.X86_64
