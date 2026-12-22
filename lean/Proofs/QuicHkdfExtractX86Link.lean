import Proofs.QuicHkdfExtractX86Child
import Proofs.QuicHkdfExtractX86Select

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

open Crypto.HMACSHA256.X86_64 (routineAddress shaAddress localBodies)
open Crypto.HKDFSHA256.X86_64 (extract)

def callee (os : OS) (base : Val) := routineAddress (hmacPC (win os) base) extract

theorem call348 (e : Entry os base s) (h : Fixed s t.mem) (pc : t.rip = base+348)
    (live : t.ms = none) (sp : t.regs.rsp = spot s 848) :
    Path base t [⟨base+348,5,[(.write,spot s 848-8,8)]⟩]
      (invoke s t (callee os base) (base+353)) := by
  have can : canonical (callee os base) = true := by
    have ok := (e.area.code extract (by simp [localBodies]) 0 (by decide +kernel)).1
    simpa [callee] using ok
  have ret : t.rip+5#64 = base+353 := by rw [pc,BitVec.add_assoc];rfl
  have dest : base+353+(if win os then (-59633 : Val) else 58159) = callee os base := by
    change _ = hmacPC (win os) base + 272#64
    cases os <;> simp [win,hmacPC,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have p := one (s:=t) (off:=348) (h.code e) (by decide +kernel) pc live (dec348 (win os))
    (invokeStep _ _ _ live sp ret dest can)
  unfold observe at p
  rw [pc,sp] at p
  exact p

theorem Fixed.crypto (f : Fixed s m) (e : Entry os base s) : Images (hmacPC (win os) base) m := by
  have same (p : Val) (hit : text (hmacPC (win os) base) p) : m.read p = s.mem.read p :=
    f.same e (e.area.readOnly p hit).1
  constructor
  · intro i hi
    exact (same _ (.inl (inside e.area.shaEnd hi))).trans (e.crypto.sha i hi)
  · intro r hr i hi
    exact (same _ (e.area.body r hr i hi)).trans (e.crypto.bodies r hr i hi)

theorem encode (h : Header (m.readSize .q) (spot s k))
    (f : Filled s.mem.read m.read src (spot s (k+24))) :
    Crypto.HMACSHA256.EncodedByteList (Crypto.X86_64.byteView m) (spot s k) (block (input s.mem.read src)) := by
  apply encoded
  · constructor
    · rw [← Crypto.X86_64.byteView_read64];exact h.size
    · rw [← Crypto.X86_64.byteView_read64];exact h.off
    · rw [← Crypto.X86_64.byteView_read64];exact h.len
  · unfold spot at *
    rw [plus];exact f

structure Packed (s : Cpu) (m : Mem) : Prop where
  headers : Headers s m
  salt : Filled s.mem.read m.read s.regs.rdi (spot s 904)
  ikm : Filled s.mem.read m.read s.regs.rsi (spot s 960)

theorem Packed.keep (h : Packed s m) (e : Entry os base s)
    (d : Delta (bottom s) i n m.read l.read) (lo : i < 1232)
    (sep : i+n ≤ 880 ∨ 992 ≤ i) : Packed s l :=
  ⟨h.headers.keep e d lo (by omega) (by omega),
    h.salt.keep (d.payload (k:=904) e.area.stack lo (by decide) (by omega)),
    h.ikm.keep (d.payload (k:=960) e.area.stack lo (by decide) (by omega))⟩

structure Started (os : OS) (base : Val) (s t : Cpu) : Prop where
  prepared : Prepared (hmacPC (win os) base) (bottom s) s.regs.rdx t
    (input s.mem.read s.regs.rdi) (input s.mem.read s.regs.rsi)
  fixed : Fixed s t.mem
  ret : t.mem.readSize .q t.regs.rsp = base+353

end Quic.HkdfExtract.X86_64
