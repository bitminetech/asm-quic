import Expected.QuicExpandLabelMemory
import Reference.QuicHpMask

namespace Quic.HpCore
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader Span)

structure Args where
  key : Addr
  sample : Addr
  mask : Addr

def read16 (m : Reader) (a : Addr) : Vector UInt8 16 :=
  Vector.ofFn fun i => UInt8.ofBitVec (m (atByte a i.val))

def expected (p : Args) (m : Reader) :=
  Quic.HpMask.block (read16 m p.key) (read16 m p.sample)

structure Buffers (low : Addr) (size : Nat) (p : Args) : Prop where
  key : Span low size p.key 16
  sample : Span low size p.sample 16
  mask : Span low size p.mask 16
  separated : ∀ a, within p.mask 16 a → ¬within p.key 16 a ∧ ¬within p.sample 16 a
  keyAligned : p.key.toNat % 8 = 0
  sampleAligned : p.sample.toNat % 8 = 0
  maskAligned : p.mask.toNat % 8 = 0

end Quic.HpCore
