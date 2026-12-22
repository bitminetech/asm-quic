import Proofs.QuicFinMessageX86Ops
import Proofs.QuicFinMessageX86Jump
import Proofs.QuicFinMessageX86Restore
import Proofs.QuicFinMessageMemory
import Proofs.QuicHkdfExtractDelta

namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.regs.rsp.toNat - 1912 := by
  unfold bottom
  rw [BitVec.toNat_sub_of_le (show (1912 : Val).toNat ≤ s.regs.rsp.toNat from e.stackLower)]
  rfl

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1920 a := by
  rw [stackFree,outside,within,e.low]
  omega

theorem readByteWrite (m : Mem) (p a v : Val) :
    (m.writeSize .b p v).read a = if a = p then v.setWidth 8 else m.read a := by
  by_cases e : a = p
  · subst a; simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read, Mem.write]
  · simp [Mem.writeSize, Mem.writeN, Size.bytes, Mem.read_write_ne, e]

theorem Entry.apart (e : Entry os base s)
    (ha : free s a ∨ (s.regs.rsp.toNat-48 ≤ a.toNat ∧ a.toNat < s.regs.rsp.toNat+8)) :
    ¬ within s.regs.rdi 36 a ∧ ¬ within (s.regs.rbp+616) 32 a ∧ ¬within (bottom s) 1824 a := by
  rcases ha with h | h
  · have hs := e.off.mp h.1
    exact ⟨h.2.2,h.2.1,fun w => hs ⟨w.1,by have := w.2;omega⟩⟩
  · have hs : within (bottom s) 1920 a := by rw [within,e.low];have := e.stackLower;omega
    exact ⟨fun w => e.buffers.dst.apart _ w hs,
      fun w => e.buffers.tls.apart _ (e.buffers.digest w) hs,
      by rw [within,e.low];have := e.stackLower;omega⟩

theorem Stable.byte (h : Stable s m) (e : Entry os base s) (v : Val) (hi : i < 4) :
    Stable s (m.writeSize .b (atByte s.regs.rdi i) v) := by
  intro a ha
  have ne : a ≠ atByte s.regs.rdi i := by
    intro eq
    apply (e.apart ha).1
    rw [eq]
    exact inside e.buffers.dst.bound (by omega)
  rw [readByteWrite,if_neg ne]
  exact h a ha

def marked (s : Cpu) : Mem :=
  ((((spills s 6).writeSize .b s.regs.rdi 20).writeSize .b (s.regs.rdi+1) 0).writeSize .b
    (s.regs.rdi+2) 0).writeSize .b (s.regs.rdi+3) 32

theorem markedBytes (s : Cpu) (hi : i < 4) :
    header[i]? = some (UInt8.ofBitVec ((marked s).read (atByte s.regs.rdi i))) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;>
    simp [marked,readByteWrite,atByte,header] <;> rfl

theorem markedAway (s : Cpu) (ha : ¬within s.regs.rdi 4 a) (e : Entry os base s) :
    (marked s).read a = (spills s 6).read a := by
  have ne : ∀ i < 4, a ≠ atByte s.regs.rdi i := by
    intro i hi h
    apply ha
    rw [h]
    have bound : s.regs.rdi.toNat + 36 ≤ 2^64 := e.buffers.dst.bound
    exact inside (by omega) hi
  have h0 : a ≠ s.regs.rdi := by simpa [atByte] using ne 0 (by decide)
  have h1 : a ≠ s.regs.rdi+1 := ne 1 (by decide)
  have h2 : a ≠ s.regs.rdi+2 := ne 2 (by decide)
  have h3 : a ≠ s.regs.rdi+3 := ne 3 (by decide)
  unfold marked
  rw [readByteWrite,if_neg h3,readByteWrite,if_neg h2,
    readByteWrite,if_neg h1,readByteWrite,if_neg h0]

def pushed (base : Val) (s : Cpu) := (marked s).writeSize .q (s.regs.rsp-96) (base+53)

theorem pushAway (e : Entry os base s) (ha : outside a (s.regs.rsp.toNat-96) 8) :
    (pushed base s).read a = (marked s).read a := by
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have k := slotByte e (n:=12) (by decide) hj
  change (s.regs.rsp-96+BitVec.ofNat 64 j).toNat = _ at k
  have eq' := congrArg BitVec.toNat eq
  unfold outside at ha
  omega

theorem pushedStable (e : Entry os base s) (h : Stable s (marked s)) :
    Stable s (pushed base s) := by
  intro a ha
  apply Eq.trans _ (h a ha)
  apply pushAway e
  have lo := e.stackLower
  have k := (e.apart ha).2.2
  rw [within,e.low] at k
  unfold outside
  omega

theorem before (e : Entry os base s) :
    Before (bottom s) 1920 (pointers base s) s.mem.read (pushed base s).read := by
  have sep : ∀ a, ¬within (bottom s) 1920 a → outside a (s.regs.rsp.toNat-96) 8 ∧
      outside a (s.regs.rsp.toNat-1912) 1912 := by
    intro a h
    rw [within,e.low] at h
    have := e.stackLower
    unfold outside
    omega
  constructor
  · intro i hi
    rw [pushAway e (sep _ (e.buffers.dst.away (by omega : i < 36))).1]
    exact markedBytes s hi
  · intro a ha hd
    rw [pushAway e (sep _ ha).1,markedAway s hd e]
    exact prologueAway e 6 (by decide) (sep _ ha).2

end Quic.FinMessage.X86_64
