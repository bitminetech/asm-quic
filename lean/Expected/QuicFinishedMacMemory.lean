import Expected.QuicExpandLabelMemory
import Expected.QuicMessageHashMemory
import Reference.QuicFinishedMac

namespace Quic.FinishedMac
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.MessageHash (payload Matches)

structure Args where
  tls : Addr
  secret : Addr
  literal : Addr
  dst : Addr
  keyPtr : Addr
  msgPtr : Addr

def expandArgs (p : Args) : Quic.ExpandLabel.Args :=
  ⟨p.secret,p.literal,8,0,0,32,p.keyPtr⟩

def inputs (p : Args) (n : Nat) (m : Reader) : Input :=
  ⟨collect m p.secret 32,payload m p.tls n⟩

structure Buffers (low : Addr) (size : Nat) (p : Args) : Prop where
  secret : Span low size p.secret 32
  literal : Span low size p.literal 8
  tls : Span low size p.tls 8168
  dst : Span low size p.dst 32
  separate : ∀ a, within (p.tls + 616) 32 a → ¬within p.dst 32 a
  stackKey : ∀ a, within p.keyPtr 32 a → within low size a
  stackMsg : ∀ a, within p.msgPtr 32 a → within low size a

def Outside (low : Addr) (size : Nat) (m t : Reader) :=
  ∀ a, ¬within low size a → t a = m a

structure Expanded (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  key : collect t p.keyPtr 32 = FinishedMac.key (inputs p n m)
  frame : Outside low size m t

structure Hashed (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  key : collect t p.keyPtr 32 = FinishedMac.key (inputs p n m)
  frame : ∀ a, ¬within low size a → ¬within (p.tls+616) 32 a → t a = m a
  digest : Matches t p.tls 616 (FinishedMac.digest (inputs p n m))

structure Staged (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  key : collect t p.keyPtr 32 = FinishedMac.key (inputs p n m)
  message : collect t p.msgPtr 32 = FinishedMac.digest (inputs p n m)
  digest : Matches t p.tls 616 (FinishedMac.digest (inputs p n m))
  frame : ∀ a, ¬within low size a → ¬within (p.tls+616) 32 a → t a = m a

structure Post (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) : Prop where
  digest : Matches t p.tls 616 (reference (inputs p n m)).digest
  answer : ∀ i : Fin 32, (reference (inputs p n m)).mac[i.val]? =
    some (UInt8.ofBitVec (t (atByte p.dst i.val)))
  frame : ∀ a, ¬within low size a → ¬within (p.tls+616) 32 a → ¬within p.dst 32 a → t a = m a

end Quic.FinishedMac
