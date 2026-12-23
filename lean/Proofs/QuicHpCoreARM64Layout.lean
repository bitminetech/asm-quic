import Proofs.QuicHpCoreARM64Launch
import Proofs.QuicHpCoreLayout

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Quic.HkdfExtract (atByte within inside)
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] Memory.write64 Memory.read64

variable {os : OS} {base : Address} {s t : State}

theorem pack_layout (sp : Address) (m : Memory) (src : Address) :
    CtrLayout (pack sp m src).read64 sp (sp+40) (sp+80) (m.read64 src) (m.read64 (src+8)) := by
  have shape : pack sp m src = packed m sp (m.read64 src) (m.read64 (src+8)) := by
    simp [pack,packed,atByte,BitVec.add_assoc]
  rw [shape]
  exact packed_values ..

theorem Issued.layout (h : Issued os base s t) :
    CtrLayout t.mem.read64 (reg t 2) (reg t 3) (reg t 1)
      ((saves s 6).read64 (reg s 1)) ((saves s 6).read64 (reg s 1 + 8)) := by
  rw [h.memory,h.input,h.output,h.sample]
  exact pack_layout ..

theorem Issued.inputs (h : Issued os base s t) (e : Entry os base s) :
    EncodedByteList t.mem (reg t 2) zeroInput ∧
    t.mem.read64 (reg t 3) = 40 ∧
    (∀ i : Fin 16, t.mem.read8 (atByte (reg t 0) i.val) = s.mem.read8 (atByte (reg s 0) i.val)) ∧
    (∀ i : Fin 16, t.mem.read8 (atByte (reg t 1) i.val) = s.mem.read8 (atByte (reg s 1) i.val)) := by
  refine ⟨h.layout.encoded,h.layout.capacity,?_,?_⟩
  · intro i
    rw [h.key]
    have eq := h.fixed.unchanged _ (e.off.mpr (e.buffers.key.apart _ (inside e.buffers.key.bound i.isLt)))
    exact Crypto.ARM64.Imported.read8_of_cell _ eq
  · intro i
    have eq := (initial e).unchanged _ (e.off.mpr (e.buffers.sample.apart _ (inside e.buffers.sample.bound i.isLt)))
    refine Eq.trans ?_ (Crypto.ARM64.Imported.read8_of_cell _ eq)
    change t.mem.read8 (atByte (reg t 1) i.val) = (saves s 6).read8 (atByte (reg s 1) i.val)
    rw [bytePair _ _ i,bytePair (saves s 6) _ i,h.layout.low,h.layout.high]

#print axioms Issued.inputs

end Quic.HpCore.ARM64
