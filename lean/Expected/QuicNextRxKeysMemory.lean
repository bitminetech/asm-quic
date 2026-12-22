import Expected.QuicDeriveKeysMemory
import Expected.QuicCrxTouches
import Reference.QuicNextRxKeys

namespace Quic.NextRxKeys
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.CrxTouches.Registered (read64)

structure Args where
  conn : Addr
  ku : Addr
  pool : Addr
  tmp : Addr

def role (p : Args) (m : Reader) := read64 m (p.conn+16)
def hp (p : Args) := p.conn+1640
def dst (p : Args) := p.conn+1896
def source (p : Args) (m : Reader) :=
  if role p m = 0 then p.conn+1864 else p.conn+1832

def input (p : Args) (m : Reader) : Input :=
  ⟨role p m,collect m (p.conn+1832) 32,collect m (p.conn+1864) 32,collect m (hp p) 16⟩

def expand (p : Args) (m : Reader) : Quic.ExpandLabel.Args :=
  ⟨source p m,p.ku,7,0,0,32,p.tmp⟩

def derive (p : Args) : Quic.DeriveKeys.Args := ⟨p.tmp,dst p,p.pool⟩

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  connection : Span lo n p.conn 1944
  update : Span lo n p.ku 7
  labels : Span lo n p.pool 22
  scratch : ∀ a, within p.tmp 32 a → within lo n a
  separate : ∀ a, within (dst p) 48 a → ¬within p.pool 22 a ∧ ¬within p.ku 7 a

def Outside (lo : Addr) (n : Nat) (m t : Reader) :=
  ∀ a, ¬within lo n a → t a = m a

structure Staged (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  secret : collect t p.tmp 32 = updated (input p m)
  frame : Outside lo n m t

structure Derived (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  keys : collect t (dst p) 48 = Quic.DeriveKeys.reference (updated (input p m))
  frame : ∀ a, ¬within lo n a → ¬within (dst p) 48 a → t a = m a

structure Post (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  keys : collect t (dst p) 48 = reference (input p m)
  frame : ∀ a, ¬within lo n a → ¬within (dst p) 48 a → t a = m a

end Quic.NextRxKeys
