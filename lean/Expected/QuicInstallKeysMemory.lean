import Expected.QuicDeriveKeysMemory
import Expected.QuicCrxTouches
import Reference.QuicInstallKeys

namespace Quic.InstallKeys
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.CrxTouches.Registered (read64)

structure Args where
  conn : Addr
  index : Addr
  client : Addr
  server : Addr
  pool : Addr

def space (p : Args) : Quic.Space.PacketNumberSpace :=
  if p.index = 0 then .initial else if p.index = 1 then .handshake else .applicationData

def record (p : Args) := atByte p.conn (Quic.Space.offset (space p))
def output (p : Args) := atByte (record p) 272
def role (p : Args) (m : Reader) := read64 m (p.conn+16)
def input (p : Args) (m : Reader) : Input :=
  ⟨space p,role p m,collect m p.client 32,collect m p.server 32,read64 m (record p)⟩

def args (p : Args) (m : Reader) (d : Direction) : Quic.DeriveKeys.Args :=
  ⟨choose (role p m) p.client p.server d,atByte (record p) d.start,p.pool⟩

def writable (p : Args) (a : Addr) :=
  within (record p) 8 a ∨ within (output p) 96 a

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  index : p.index.toNat < 3
  role : Span lo n (p.conn+16) 8
  space : Span lo n (record p) 496
  client : Span lo n p.client 32
  server : Span lo n p.server 32
  labels : Span lo n p.pool 22
  separate : ∀ a, writable p a →
    ¬within p.client 32 a ∧ ¬within p.server 32 a ∧ ¬within p.pool 22 a ∧ ¬within (p.conn+16) 8 a

structure Progress (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (done : List UInt8) : Prop where
  committed : collect t (output p) done.length = done
  frame : ∀ a, ¬within lo n a → ¬within (output p) done.length a → t a = m a

structure Post (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  flags : read64 t (record p) = (reference (input p m)).flags
  keys : collect t (output p) 96 = (reference (input p m)).keys
  frame : ∀ a, ¬within lo n a → ¬writable p a → t a = m a

end Quic.InstallKeys
