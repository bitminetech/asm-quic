import Expected.QuicFinishedMacMemory
import Reference.QuicFinMessage

namespace Quic.FinMessage
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.MessageHash (payload Matches)

structure Args where
  tls : Addr
  secret : Addr
  literal : Addr
  dst : Addr

def child (p : Args) (keyPtr msgPtr : Addr) : Quic.FinishedMac.Args :=
  ⟨p.tls,p.secret,p.literal,p.dst+4,keyPtr,msgPtr⟩

def inputs (p : Args) (n : Nat) (m : Reader) : Input :=
  ⟨collect m p.secret 32,payload m p.tls n⟩

structure Buffers (low : Addr) (size : Nat) (p : Args) : Prop where
  secret : Span low size p.secret 32
  literal : Span low size p.literal 8
  tls : Span low size p.tls 8168
  dst : Span low size p.dst 36
  cursor : p.dst.toNat + 36 < 2^64
  separate : ∀ a, within p.dst 36 a → ¬within p.tls 8168 a
  label : ∀ a, within p.dst 36 a → ¬within p.literal 8 a
  headerApart : ∀ a, within p.dst 4 a → ¬within p.secret 32 a

structure Before (low : Addr) (size : Nat) (p : Args) (m t : Reader) : Prop where
  bytes : ∀ i < 4, header[i]? = some (UInt8.ofBitVec (t (atByte p.dst i)))
  frame : ∀ a, ¬within low size a → ¬within p.dst 4 a → t a = m a

structure Post (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  digest : Matches t p.tls 616 (reference (inputs p n m)).digest
  message : ∀ i < 36, (reference (inputs p n m)).message[i]? =
    some (UInt8.ofBitVec (t (atByte p.dst i)))
  frame : ∀ a, ¬within low size a → ¬within (p.tls+616) 32 a → ¬within p.dst 36 a → t a = m a

end Quic.FinMessage
