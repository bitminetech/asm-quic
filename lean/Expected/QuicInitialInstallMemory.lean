import Expected.QuicInitialDeriveMemory
import Expected.QuicInstallKeysMemory
import Reference.QuicInitialInstall

namespace Quic.InitialInstall
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.CrxTouches.Registered (read64)
open Quic.InstallKeys (Direction)

structure Args where
  conn : Addr
  cid : Addr
  pool : Addr

def record (p : Args) := atByte p.conn (Quic.Space.offset .initial)
def output (p : Args) := atByte (record p) 272
def role (p : Args) (m : Reader) := read64 m (p.conn+16)
def input (p : Args) (count : Nat) (m : Reader) : Input :=
  ⟨role p m,collect m (atByte p.cid 8) count,read64 m (record p)⟩

def child (p : Args) (keys : Addr) : Quic.InitialDerive.Args := ⟨keys,p.cid,p.pool⟩

def writable (p : Args) (a : Addr) :=
  within (record p) 8 a ∨ within (output p) 96 a

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  bound : p.conn.toNat + 840 ≤ 2^64
  role : Span lo n (p.conn+16) 8
  space : Span lo n (record p) 496
  cid : Span lo n p.cid 32
  pool : Span lo n p.pool 60
  separate : ∀ a, writable p a →
    ¬within p.cid 32 a ∧ ¬within p.pool 60 a ∧ ¬within (p.conn+16) 8 a

structure Progress (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (done : List UInt8) : Prop where
  committed : collect t (output p) done.length = done
  frame : ∀ a, ¬within lo n a → ¬within (output p) done.length a → t a = m a

structure Post (lo : Addr) (n : Nat) (p : Args) (count : Nat) (m t : Reader) : Prop where
  flags : read64 t (record p) = (reference (input p count m)).flags
  keys : collect t (output p) 96 = (reference (input p count m)).keys
  frame : ∀ a, ¬within lo n a → ¬writable p a → t a = m a

end Quic.InitialInstall
