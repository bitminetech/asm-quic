import Expected.QuicExpandLabelMemory
import Expected.QuicMessageHashMemory
import Reference.QuicDeriveSecret

namespace Quic.DeriveSecret
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect)
open Quic.MessageHash (payload Matches)

structure Args where
  tls : Addr
  secret : Addr
  label : Addr
  length : Addr
  dst : Addr

def expandArgs (p : Args) : Quic.ExpandLabel.Args :=
  ⟨p.secret,p.label,p.length,p.tls + 616,32,32,p.dst⟩

def inputs (p : Args) (n : Nat) (m : Reader) : Input :=
  ⟨collect m p.secret 32,collect m p.label p.length.toNat,payload m p.tls n⟩

structure Buffers (low : Addr) (size : Nat) (p : Args) : Prop where
  spans : Quic.ExpandLabel.Buffers low size (expandArgs p)
  separate : ∀ a, within (p.tls + 616) 32 a →
    ¬within p.secret 32 a ∧ ¬within p.label p.length.toNat a ∧ ¬within p.dst 32 a

structure Hashed (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  digest : Matches t p.tls 616 (reference (inputs p n m)).digest
  frame : ∀ a, ¬within low size a → ¬within (p.tls + 616) 32 a → t a = m a

structure Post (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  digest : Matches t p.tls 616 (reference (inputs p n m)).digest
  answer : ∀ i < 32, (reference (inputs p n m)).secret[i]? = some (UInt8.ofBitVec (t (atByte p.dst i)))
  frame : ∀ a, ¬within low size a → ¬within (p.tls + 616) 32 a → ¬within p.dst 32 a → t a = m a

end Quic.DeriveSecret
