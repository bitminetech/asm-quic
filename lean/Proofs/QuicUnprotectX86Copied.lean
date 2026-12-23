import Proofs.QuicUnprotectX86Align

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem wordKept (e : Entry os base s) (d : Delta (bottom s) i n m.read l.read)
    (start : i < 1736) (bound : k+8 ≤ 1736) (apart : i+n ≤ k ∨ k+8 ≤ i) :
    l.readSize .q (spot s k) = m.readSize .q (spot s k) := by
  apply read_word_unchanged
  intro q hq
  change l.read (atByte (atByte (bottom s) k) q) = m.read (atByte (atByte (bottom s) k) q)
  rw [plus]
  apply d
  rw [within,index e.bound start,index e.bound (show k+q < 1736 by omega)]
  omega


structure Retained (s t : Cpu) : Prop where
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1624
  key : t.regs.rbx = s.regs.rdi
  buf : t.regs.rbp = s.regs.rsi
  pn : t.regs.r12 = s.regs.rdx
  work : t.mem.readSize .q (spot s 1632) = s.regs.r8
  stable : Stable s t.mem
  copied : Copied (bottom s) 1736 (pointers s) s.mem.read t.mem.read

theorem Fixed.after (e : Entry os base s) (f : Fixed s m)
    (out : Quic.Copy.Copied m.read l.read (pointers s).hp.sample (pointers s).source k)
    (lim : k ≤ 16) : Stable s l ∧ l.readSize .q (spot s 1632) = m.readSize .q (spot s 1632) := by
  have off : ∀ a, within (bottom s) 1736 a → ¬Quic.Copy.Inside (pointers s).hp.sample k a := by
    intro a ha hit
    exact e.buffers.dst.apart a ⟨hit.1,by have := hit.2;omega⟩ ha
  constructor
  · intro a sep
    rw [out,if_neg, f.stable e a sep]
    rcases sep with ha|ha
    · exact fun hit => ha.2 (e.buffers.touch lim hit)
    · apply off
      rw [within,e.low]
      have := e.stackLower
      omega
  · apply read_word_unchanged
    intro q hq
    rw [out,if_neg]
    apply off
    change within _ _ (atByte (spot s 1632) q)
    rw [spot,plus]
    exact e.absolute (by omega)

end Quic.Unprotect.X86_64
