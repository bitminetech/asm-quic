import Proofs.QuicPeerIDOkX86Align
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def protect (i : Nat) := i < 56 ∨ (184 ≤ i ∧ i < 192)

theorem Header.keep (h : Header s m q)
    (same : ∀ i, protect i → l.read (loc s i) = m.read (loc s i)) : Header s l q := by
  have words (i : Nat) (fit : i+8 ≤ 56) :
      l.readSize .q (loc s i) = m.readSize .q (loc s i) := by
    apply read_word_unchanged
    intro j hj
    rw [locAdd];exact same _ (.inl (by omega))
  unfold Header at *
  split at h <;> rename_i mode
  · rw [if_pos mode,same 190 (.inr (by decide)),same 191 (.inr (by decide))]
    exact h
  · rw [if_neg mode,words 32 (by decide),words 40 (by decide),words 48 (by decide)]
    exact h

structure Packed (s : Cpu) (m : Mem) (q : Bool) : Prop where
  stable : Stable s m
  header : Header s m q

theorem Packed.write (h : Packed s m q) (e : Entry win base s)
    (hi : i+8 ≤ 296) (lo : 240 ≤ i) (x : Val) :
    Packed s (m.writeSize .q (loc s i) x) q := by
  refine ⟨h.stable.word e hi x,h.header.keep ?_⟩
  intro k hk
  unfold protect at hk
  apply writeN_outside
  intro j hj
  change j < 8 at hj
  rw [locAdd]
  exact locSep e (by omega) (by omega) (by omega)

theorem returnOther (e : Entry win base s) (hi : i < 344) (m : Mem) (x : Val) :
    (m.writeSize .q (spillAddress s 44) x).read (loc s i) = m.read (loc s i) := by
  apply writeN_outside
  intro j hj same
  change j < 8 at hj
  have al := e.stackLower
  have eq := congrArg BitVec.toNat same
  rw [slotByte e (by decide) hj,locNat e hi] at eq
  omega

theorem returnWord (e : Entry win base s) (hi : i+8 ≤ 344) (m : Mem) (x : Val) :
    (m.writeSize .q (spillAddress s 44) x).readSize .q (loc s i) = m.readSize .q (loc s i) := by
  apply read_word_unchanged
  intro j hj
  rw [locAdd];exact returnOther e (by omega) _ _

theorem Packed.call (h : Packed s m q) (e : Entry win base s) (x : Val) :
    Packed s (m.writeSize .q (spillAddress s 44) x) q := by
  refine ⟨h.stable.call e x,h.header.keep ?_⟩
  intro i hi
  unfold protect at hi
  exact returnOther e (by omega) m x

def resume (q : Bool) : Nat := if q then 108 else 226

structure CopyStart (base : Val) (s t : Cpu) (q : Bool) : Prop where
  pc : t.rip = copyPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spillAddress s 44
  bp : t.regs.rbp = tls s
  count : t.regs.r12 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  src : t.regs.rsi = host s
  dst : t.regs.rdi = dest s q
  arg : t.regs.rdx = loc s 240
  amount : t.mem.readSize .q (loc s 240) = BitVec.ofNat 64 (size s)
  ret : t.mem.readSize .q (spillAddress s 44) = offset base (resume q)
  packed : Packed s t.mem q

end Quic.PeerIDOk.X86_64
