import Expected.QuicFinishedMacMemory
import Reference.QuicOnFin
import Reference.QuicEqual

namespace Quic.OnFin
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.MessageHash (payload)

structure Args where
  tls : Addr
  secret : Addr
  literal : Addr
  wire : Addr
  stop : Addr

def child (p : Args) (out keyPtr msgPtr : Addr) : Quic.FinishedMac.Args :=
  ⟨p.tls,p.secret,p.literal,out,keyPtr,msgPtr⟩

def inputs (p : Args) (n : Nat) (m : Reader) : Input :=
  ⟨collect m p.secret 32,payload m p.tls n⟩

def length (p : Args) := (p.stop-p.wire).toNat

def status (p : Args) (n : Nat) (m : Reader) : Addr :=
  BitVec.ofNat 64 (reference (inputs p n m) (collect m p.wire (length p)))

structure Buffers (low : Addr) (size : Nat) (p : Args) : Prop where
  secret : Span low size p.secret 32
  literal : Span low size p.literal 8
  tls : Span low size p.tls 8168
  ordered : p.wire.toNat ≤ p.stop.toNat
  wire : Span low size p.wire (length p)

structure Produced (low : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) (dst : Addr) : Prop where
  mac : collect t dst 32 = (Quic.FinishedMac.reference (inputs p n m)).mac
  frame : ∀ a, ¬within low size a → ¬within (p.tls+616) 32 a → t a = m a

def mask (v : Addr) : Addr := (v - 1) &&& 307

end Quic.OnFin
