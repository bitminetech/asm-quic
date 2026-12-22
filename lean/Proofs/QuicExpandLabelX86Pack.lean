import Proofs.QuicExpandLabelX86Context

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

open Crypto.X86_64 (byteView byteView_read64)

theorem Payload.keep (h : Payload s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read)
    (lo : i+n ≤ 864 ∨ 952 ≤ i) (hi : i < 1440) (apart : i+n ≤ 976 ∨ 1056 ≤ i) :
    Payload s l := by
  have len : total s ≤ 74 := by
    have := e.labels
    have := e.contexts
    unfold total;omega
  have same : Same s m l 976 (total s) := sameDelta e d hi (by decide) (by omega)
  refine ⟨h.contents.keep e (sameDelta e d hi (by decide) (by omega)),?_⟩
  exact (same.bytes e (by decide) (Nat.le_refl _) (by omega)).trans h.info

theorem Payload.staged (h : Payload s m) (e : Entry os base s)
    (capacity : m.readSize .q (spot s 952) = 104) (off : m.readSize .q (spot s 960) = 24)
    (len : m.readSize .q (spot s 968) = BitVec.ofNat 64 (total s))
    (out : m.readSize .q (spot s 1056) = s.regs.r9)
    (tmp : m.readSize .q (spot s 1064) = 208) (cap : m.readSize .q (spot s 1272) = 88) :
    Staged (bottom s) 896 (byteView m) (parameters s) := by
  have hdr := h.contents.secret.header
  refine ⟨e.buffers.valid,?_,?_,?_,?_,?_⟩
  · apply pack (xs:=collect s.mem.read s.regs.rdi 32)
    · rw [← byteView_read64];exact hdr.size
    · rw [← byteView_read64];exact hdr.off
    · rw [← byteView_read64,collect_size];exact hdr.len
    · rw [collect_size,plus]
      exact h.contents.secret.data
  · apply pack (xs:=encode (parameters s))
    · rw [← byteView_read64];exact capacity
    · rw [← byteView_read64,show atByte (bottom s) (896+56) + 8 = spot s 960 from plus (bottom s) 952 8]
      exact off
    · rw [← byteView_read64,show atByte (bottom s) (896+56) + 16 = spot s 968 from plus (bottom s) 952 16,size]
      exact len
    · rw [plus,size];exact h.info
  · rw [← byteView_read64]
    change m.readSize .q (spot s 1056) = BitVec.ofNat 64 s.regs.r9.toNat
    rw [BitVec.ofNat_toNat,out,BitVec.setWidth_eq]
  · rw [← byteView_read64];exact tmp
  · rw [← byteView_read64];exact cap

end Quic.ExpandLabel.X86_64
