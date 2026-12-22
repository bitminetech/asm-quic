import Proofs.QuicInitialDeriveX86ExtractChild
import Proofs.QuicInitialDeriveX86Launch

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Crypto.HMACSHA256.X86_64 (routineAddress shaAddress localBodies)
open Crypto.HKDFSHA256.X86_64 (extract)


theorem ExtractCode.target (r : ExtractCode os base s) : canonical (extractPC (win os) base) = true := by
  have ok := (r.area.code extract (by simp [localBodies]) 0 (by decide +kernel)).1
  change canonical (routineAddress (hmacPC (win os) base) extract) = true
  simpa using ok

theorem Fixed.crypto (f : Fixed s m) (e : Entry os base s) (r : ExtractCode os base s) :
    Extract.Images (hmacPC (win os) base) m := by
  have same (p : Val) (hit : Extract.text (hmacPC (win os) base) p) : m.read p = s.mem.read p :=
    f.same e (e.off.mp (r.free _ hit))
  constructor
  · intro i hi
    exact (same _ (.inl (inside r.area.shaEnd hi))).trans (r.crypto.sha i hi)
  · intro body hr i hi
    exact (same _ (r.area.body body hr i hi)).trans (r.crypto.bodies body hr i hi)

theorem encode {xs : List UInt8} (h : Staged (m.readSize .q) m.read a xs) :
    Crypto.HMACSHA256.EncodedByteList (Crypto.X86_64.byteView m) a (block xs) := by
  apply Staged.encoded
  refine ⟨?_,h.bytes⟩
  apply h.header.keep
  intro i _
  exact (Crypto.X86_64.byteView_read64 m _).symm

theorem prepared (e : Entry os base s) (r : ExtractCode os base s) (h : ForExtract os base s t) :
    Extract.Prepared (hmacPC (win os) base) (spot s 688) (spot s 1664) t
      salt (input (pointers base s) (count s) s.mem.read) := by
  refine ⟨r.area,h.fixed.crypto e r,h.live,h.df,h.pc,?_,?_,?_,?_,?_,h.out,by decide,?_,?_,?_,?_⟩
  · change canonical (t.mem.readSize .q t.regs.rsp) = true
    rw [h.sp,h.ret];exact e.codeValid 289 (by decide)
  · exact h.sp.trans (plus _ 688 840).symm
  · exact h.key.trans (plus _ 688 880).symm
  · exact h.msg.trans (plus _ 688 928).symm
  · exact h.scratch.trans (plus _ 688 1040).symm
  · rw [inputSize];exact e.length
  · rw [show atByte (spot s 688) 880 = spot s 1568 from plus _ _ _]
    exact encode h.keyBytes
  · rw [show atByte (spot s 688) 928 = spot s 1616 from plus _ _ _]
    exact encode h.msgBytes
  · rw [show atByte (spot s 688) 1040 = spot s 1728 from plus _ _ _]
    exact h.size

#print axioms prepared
end Quic.InitialDerive.X86_64
