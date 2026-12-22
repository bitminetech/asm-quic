import Reference.QuicDeriveKeys
import Expected.QuicExpandLabelMemory

namespace Quic.DeriveKeys
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)

structure Args where
  secret : Addr
  dst : Addr
  pool : Addr

def args (p : Args) (k : Part) : Quic.ExpandLabel.Args :=
  ⟨p.secret,atByte p.pool k.literal,BitVec.ofNat 64 k.label.length,0,0,
    BitVec.ofNat 64 k.length,atByte p.dst k.start⟩

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  secret : Span lo n p.secret 32
  output : Span lo n p.dst 48
  literals : Span lo n p.pool 22
  separate : ∀ a, within p.dst 48 a → ¬within p.secret 32 a ∧ ¬within p.pool 22 a

def LiteralBytes (p : Args) (m : Reader) :=
  collect m p.pool 22 = labels

def secret (p : Args) (m : Reader) := collect m p.secret 32

structure Progress (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (done : List UInt8) : Prop where
  committed : collect t p.dst done.length = done
  frame : ∀ a, ¬within lo n a → ¬within p.dst done.length a → t a = m a

def Padded (p : Args) (t u : Reader) :=
  collect u (atByte p.dst 28) 4 = [0,0,0,0] ∧
  ∀ a, ¬within (atByte p.dst 28) 4 a → u a = t a

def Post (lo : Addr) (n : Nat) (p : Args) (m t : Reader) :=
  Progress lo n p m t (reference (secret p m))

end Quic.DeriveKeys
