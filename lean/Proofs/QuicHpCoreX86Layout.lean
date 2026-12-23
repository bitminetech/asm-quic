import Proofs.QuicHpCoreX86Launch
import Proofs.QuicHpCoreLayout
import Proofs.AsmCrypto.X86_64.Memory64

namespace Quic.HpCore.X86_64
open X86 Crypto.X86_64
open Quic.HkdfExtract (atByte within inside)
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)
open Quic.StreamCredit.ARM64 (read64_write64_other)

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64
variable {os : OS} {base : Val} {s t : Cpu}

theorem layout_link (m : Arm64.Memory) (sp lo hi ret : Val)
    (h : CtrLayout m.read64 (sp+32) (sp+72) (sp+112) lo hi) :
    CtrLayout (m.write64 (sp-8) ret).read64 (sp+32) (sp+72) (sp+112) lo hi := by
  have keep (i : Nat) (fit : i < 200) :
      (m.write64 (sp-8) ret).read64 (sp + BitVec.ofNat 64 i) = m.read64 (sp + BitVec.ofNat 64 i) := by
    apply read64_write64_other
    intro a ha b hb
    bv_omega
  obtain ⟨a,b,c,d,f,g,i,j⟩ := h
  constructor
  · exact (keep 32 (by decide)).trans a
  · rw [BitVec.add_assoc] at b ⊢; exact (keep 40 (by decide)).trans b
  · rw [BitVec.add_assoc] at c ⊢; exact (keep 48 (by decide)).trans c
  · rw [BitVec.add_assoc] at d ⊢; exact (keep 56 (by decide)).trans d
  · rw [BitVec.add_assoc] at f ⊢; exact (keep 64 (by decide)).trans f
  · exact (keep 72 (by decide)).trans g
  · exact (keep 112 (by decide)).trans i
  · rw [BitVec.add_assoc] at j ⊢; exact (keep 120 (by decide)).trans j

theorem pack_layout (sp : Val) (m : Mem) (src : Val) :
    CtrLayout (byteView (pack sp m src)).read64 (sp+32) (sp+72) (sp+112)
      ((byteView m).read64 src) ((byteView m).read64 (src+8)) := by
  have shape : byteView (pack sp m src) =
      packed (byteView m) (sp+32) ((byteView m).read64 src) ((byteView m).read64 (src+8)) := by
    simp [pack,packed,atByte,BitVec.add_assoc,byteView_write64,byteView_read64]
  rw [shape]
  simpa [BitVec.add_assoc] using packed_values (byteView m) (sp+32)
    ((byteView m).read64 src) ((byteView m).read64 (src+8))

theorem Issued.layout (h : Issued os base s t) :
    CtrLayout (byteView t.mem).read64 t.regs.rdx t.regs.rcx t.regs.rsi
      ((byteView (Quic.TlsHash.X86_64.spills s 6)).read64 s.regs.rsi)
      ((byteView (Quic.TlsHash.X86_64.spills s 6)).read64 (s.regs.rsi+8)) := by
  have link : spot s 1424 = staging s-8 := by unfold spot atByte bottom staging; bv_omega
  rw [h.memory,h.input,h.output,h.sample,stagedMemory,byteView_write64,link]
  exact layout_link _ _ _ _ _ (pack_layout ..)

theorem Issued.inputs (h : Issued os base s t) (e : Entry os base s) :
    EncodedByteList (byteView t.mem) t.regs.rdx zeroInput ∧
    t.mem.readSize .q t.regs.rcx = 40 ∧
    (∀ i : Fin 16, t.mem.read (atByte t.regs.rdi i.val) = s.mem.read (atByte s.regs.rdi i.val)) ∧
    (∀ i : Fin 16, t.mem.read (atByte t.regs.rsi i.val) = s.mem.read (atByte s.regs.rsi i.val)) := by
  refine ⟨h.layout.encoded,(byteView_read64 _ _).trans h.layout.capacity,?_,?_⟩
  · intro i
    rw [h.key]
    exact h.fixed.same _ (e.off.mpr (e.buffers.key.apart _ (inside e.buffers.key.bound i.isLt)))
  · intro i
    refine Eq.trans ?_ ((initial e).same _ (e.off.mpr (e.buffers.sample.apart _ (inside e.buffers.sample.bound i.isLt))))
    change (byteView t.mem).read8 (atByte t.regs.rsi i.val) =
      (byteView (Quic.TlsHash.X86_64.spills s 6)).read8 (atByte s.regs.rsi i.val)
    rw [bytePair _ _ i,bytePair (byteView (Quic.TlsHash.X86_64.spills s 6)) _ i,h.layout.low,h.layout.high]

#print axioms Issued.inputs

end Quic.HpCore.X86_64
