import Proofs.QuicExpandLabelLayout

namespace Quic.ExpandLabel
open Quic.HkdfExtract (Addr atByte within Stack slice plus)
open Crypto.HKDFSHA256 (ExpandBuffers ExpandData ExpandPublic)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.Reference (ByteList hkdfExpandBytes)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {low a : Addr} {n k depth i j : Nat} {code : Addr → Prop} {x y : Input}
variable {m t : Arm64.Memory}

open Crypto.HMACSHA256 (regionSlice_inside)

def OutOfScope (low : Addr) (depth k : Nat) (a : Addr) :=
  ¬ within low depth a ∧ ¬ within (atByte low (k+168)) 208 a ∧ ¬ within (atByte low (k+376)) 88 a

theorem untouched {P : Prop} (l : Layout low n depth k) (h : Admitted x)
    (outside : OutOfScope low depth k a)
    (frame : ¬ (buffers low depth k).stack.Contains a →
      ¬ (regionSlice (buffers low depth k).scratch 8 (121 + (info x).bytes.size)).Contains a →
      ¬ (regionSlice (buffers low depth k).output 8 (16 + x.length)).Contains a → P) : P := by
  have v := l.stack
  have endAt := l.room
  apply frame
  · simpa only [buffers,slice,atByte,BitVec.add_zero, Crypto.Baseline.Region.Contains]
      using outside.1
  · intro hit
    have bound := infoBound h
    apply outside.2.1
    exact regionSlice_inside (slice low (k+168) 208) _ _ (v.valid (by omega) (by omega))
      (by change 8 + (121 + (info x).bytes.size) ≤ 208;omega) _ hit
  · intro hit
    have bound := h.2.2.2
    apply outside.2.2
    exact regionSlice_inside (slice low (k+376) 88) _ _ (v.valid (by omega) (by omega))
      (by change 8 + (16 + x.length) ≤ 88;omega) _ hit

theorem OutOfScope.above (l : Layout low n depth k) (far : ¬ within low (k+464) a) :
    OutOfScope low depth k a := by
  have v := l.stack
  have bound := l.room
  refine ⟨?_,fun hit => far (v.sub (i:=k+168) (j:=208) (by omega) (by omega) _ hit),
    fun hit => far (v.sub (i:=k+376) (j:=88) (by omega) (by omega) _ hit)⟩
  have := l.below
  unfold within at *
  omega

end Quic.ExpandLabel
