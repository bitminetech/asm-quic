import Expected.QuicDeriveKeysMemory
import Reference.QuicInitialDerive

namespace Quic.InitialDerive
open Quic.HkdfExtract (Addr atByte within)
open Quic.ExpandLabel (Reader Span collect)

structure Args where
  dst : Addr
  cid : Addr
  pool : Addr

def input (p : Args) (n : Nat) (m : Reader) := collect m (atByte p.cid 8) n

structure Buffers (lo : Addr) (size : Nat) (p : Args) : Prop where
  cid : Span lo size p.cid 32
  output : Span lo size p.dst 96
  pool : Span lo size p.pool 60
  separate : ∀ a, within p.dst 96 a → ¬within p.pool 60 a ∧ ¬within p.cid 32 a

def Side.start : Side → Nat
  | .client => 0
  | .server => 48

def Side.offset : Side → Nat
  | .client => 20
  | .server => 29

def expand (p : Args) (prk tmp : Addr) (side : Side) : Quic.ExpandLabel.Args :=
  ⟨prk,atByte p.pool side.offset,9,0,0,32,tmp⟩

def derive (p : Args) (tmp : Addr) (side : Side) : Quic.DeriveKeys.Args :=
  ⟨tmp,atByte p.dst side.start,atByte p.pool 38⟩

structure Workspace (lo : Addr) (size : Nat) (prk tmp : Addr) : Prop where
  key : ∀ i < 32, within lo size (atByte prk i)
  secret : ∀ a, within tmp 32 a → within lo size a
  separate : ∀ i < 32, ¬within tmp 32 (atByte prk i)

structure Progress (lo : Addr) (size : Nat) (p : Args) (m t : Reader) (done : List UInt8) : Prop where
  bytes : collect t p.dst done.length = done
  frame : ∀ a, ¬within lo size a → ¬within p.dst done.length a → t a = m a

def Post (lo : Addr) (size : Nat) (p : Args) (n : Nat) (m t : Reader) :=
  Progress lo size p m t (reference (input p n m))

end Quic.InitialDerive
