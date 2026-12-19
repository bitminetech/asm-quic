import Expected.QuicFrameNewCidLayout
import Expected.QuicFrameStreamMachine

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes)
open EthLib.Networking.Quic (Varint)

/-- Public frame metadata, excluding the connection ID, reset token and suffix. -/
structure Prefix where
  seq : Nat
  prior : Nat
  cursor : Nat
  size : Nat
  deriving DecidableEq

def prefixData (stop : Nat) (w : List UInt8) : Option Prefix :=
  match Varint.decodeList w with
  | .error _ => none
  | .ok (seq,tail) =>
    match Varint.decodeList tail with
    | .error _ => none
    | .ok (prior,rest) =>
      some ⟨seq.val,prior.val,stop - rest.length,(rest.headD 0).toNat⟩

def metadata (b : Buffers) (x : Bytes) :=
  prefixData b.stop (wire b.args (view x b.packet))

def selectors (b : Buffers) (x : Bytes) :=
  FrameStream.Registered.widths 2 (wire b.args (view x b.packet))

def directory (b : Buffers) (x : Bytes) :=
  controls (view x b.state) b.conn

structure Public (b d : Buffers) (x y : Bytes) : Prop where
  buffers : b = d
  tags : selectors b x = selectors d y
  header : metadata b x = metadata d y
  control : directory b x = directory d y

end Quic.FrameNewCid.Registered
