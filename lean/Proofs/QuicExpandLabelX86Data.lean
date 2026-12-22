import Proofs.QuicExpandLabelX86Route
import Proofs.QuicExpandLabelX86Child
import Proofs.AsmCrypto.HMACSHA256.ARM64Memory

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

theorem byteAt (m : Mem) (a : Val) (i : Nat) (hi : i < 8) :
    (m.readSize .q a).extractLsb' (8*i) 8 = m.read (atByte a i) := by
  rw [Crypto.X86_64.byteView_read64]
  exact Crypto.HMACSHA256.ARM64.read64_byte _ _ ⟨i,hi⟩

structure Secret (s : Cpu) (m : Mem) : Prop where
  header : Header (m.readSize .q) (spot s 896)
  data : collect m.read (spot s 920) 32 = collect s.mem.read s.regs.rdi 32

theorem collect_word (h : m.readSize .q src = l.readSize .q dst) :
    collect m.read src 8 = collect l.read dst 8 := by
  apply collect_eq
  intro i hi
  rw [← byteAt _ _ _ hi,h,byteAt _ _ _ hi]

theorem Fixed.secretWord (e : Entry os base s) (fixed : Fixed s m) (hi : i+8 ≤ 32) :
    m.readSize .q (atByte s.regs.rdi i) = s.mem.readSize .q (atByte s.regs.rdi i) := by
  apply read_word_unchanged
  intro j hj
  change m.read (atByte (atByte s.regs.rdi i) j) = s.mem.read (atByte (atByte s.regs.rdi i) j)
  rw [plus]
  exact fixed.source e e.buffers.secret (by omega)

theorem secretWords (s : Cpu) (m : Mem)
    (a : m.readSize .q (spot s 920) = s.mem.readSize .q (atByte s.regs.rdi 0))
    (b : m.readSize .q (spot s 928) = s.mem.readSize .q (atByte s.regs.rdi 8))
    (c : m.readSize .q (spot s 936) = s.mem.readSize .q (atByte s.regs.rdi 16))
    (d : m.readSize .q (spot s 944) = s.mem.readSize .q (atByte s.regs.rdi 24)) :
    collect m.read (spot s 920) 32 = collect s.mem.read s.regs.rdi 32 := by
  have h := collect_word a
  rw [show atByte s.regs.rdi 0 = s.regs.rdi by simp [atByte]] at h
  rw [collect_split m.read _ 24 8,collect_split s.mem.read _ 24 8,
    collect_split m.read _ 16 8,collect_split s.mem.read _ 16 8,
    collect_split m.read _ 8 8,collect_split s.mem.read _ 8 8]
  unfold spot at *
  rw [plus,plus,plus,h,collect_word b,collect_word c,collect_word d]

def Same (s : Cpu) (m l : Mem) (i n : Nat) : Prop :=
  ∀ p, within (spot s i) n p → l.read p = m.read p

theorem Same.trans {o : Mem} (h : Same s m l i n) (p : Same s l o i n) : Same s m o i n :=
  fun a ha => (p a ha).trans (h a ha)

theorem Same.word (e : Entry os base s) (h : Same s m l i n)
    (lo : i ≤ k) (hi : k+8 ≤ i+n) (fit : i+n ≤ 1440) :
    l.readSize .q (spot s k) = m.readSize .q (spot s k) := by
  apply read_word_unchanged
  intro j hj
  apply h
  change within (spot s i) n (atByte (spot s k) j)
  rw [plus,within,e.area.stack.index (by omega),e.area.stack.index (by omega)]
  omega

theorem Same.bytes (e : Entry os base s) (h : Same s m l i n)
    (lo : i ≤ k) (hi : k+j ≤ i+n) (fit : i+n ≤ 1440) :
    collect l.read (spot s k) j = collect m.read (spot s k) j := by
  apply collect_eq
  intro x hx
  have hit : within (spot s i) n (atByte (spot s k) x) := by
    rw [plus,within,e.area.stack.index (by omega),e.area.stack.index (by omega)]
    omega
  exact h _ hit

theorem sameDelta (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (start : i < 1440) (bound : k < 1440) (apart : i+n ≤ k ∨ k+j ≤ i) :
    Same s m l k j := by
  intro p hp
  apply d
  rw [within,e.area.stack.index start]
  rw [within,e.area.stack.index bound] at hp
  omega

theorem Secret.keep (e : Entry os base s) (h : Secret s m) (same : Same s m l 896 56) :
    Secret s l := by
  refine ⟨h.header.keep ?_,(same.bytes e (by decide) (by decide) (by decide)).trans h.data⟩
  intro q hq
  rw [plus]
  exact same.word e (by omega) (by omega) (by decide)

end Quic.ExpandLabel.X86_64
