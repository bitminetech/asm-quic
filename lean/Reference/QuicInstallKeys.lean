import Reference.QuicDeriveKeys
import Reference.QuicSpace

namespace Quic.InstallKeys

open Quic.Space (PacketNumberSpace)

structure Input where
  space : PacketNumberSpace
  role : BitVec 64
  client : List UInt8
  server : List UInt8
  flags : BitVec 64

def Valid (x : Input) := (x.role = 0 ∨ x.role = 1) ∧ x.client.length = 32 ∧ x.server.length = 32

inductive Direction where
  | rx
  | tx
  deriving DecidableEq, Repr

def choose {α : Type} (role : BitVec 64) (client server : α) : Direction → α
  | .rx => if role = 0 then server else client
  | .tx => if role = 0 then client else server

def material (x : Input) (d : Direction) :=
  Quic.DeriveKeys.reference (choose x.role x.client x.server d)

def Direction.start : Direction → Nat
  | .rx => 272
  | .tx => 320

structure Result where
  spaceOffset : Nat
  keys : List UInt8
  flags : BitVec 64

def reference (x : Input) : Result :=
  ⟨Quic.Space.offset x.space, material x .rx ++ material x .tx, x.flags ||| 3⟩

end Quic.InstallKeys
