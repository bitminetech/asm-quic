import Expected.QuicNextRxKeysMemory
import Reference.QuicKeyUpdate

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.CrxTouches.Registered (read64)

structure Args where
  conn : Addr
  ku : Addr
  pool : Addr
  tmp : Addr
  nextTmp : Addr

def Side.slot : Side → Nat
  | .client => 1832
  | .server => 1864

def role (p : Args) (m : Reader) := read64 m (p.conn+16)
def phase (p : Args) (m : Reader) := read64 m (p.conn+1992)
def field (p : Args) (i : Nat) := atByte p.conn i
def read (p : Args) (i k : Nat) (m : Reader) := collect m (field p i) k
def slot (p : Args) (d : Side) := field p d.slot

def input (p : Args) (m : Reader) : Input :=
  ⟨role p m,phase p m,read p 1832 32 m,read p 1864 32 m,read p 1608 48 m,
    read p 1896 48 m,read p 1688 16 m⟩

def expand (p : Args) (d : Side) : Quic.ExpandLabel.Args :=
  ⟨slot p d,p.ku,7,0,0,32,p.tmp⟩

def ownSlot (p : Args) (m : Reader) :=
  if role p m = 0 then slot p .client else slot p .server

def derive (p : Args) (m : Reader) : Quic.DeriveKeys.Args :=
  ⟨ownSlot p m,p.conn+1656,p.pool⟩

def nextArgs (p : Args) : Quic.NextRxKeys.Args :=
  ⟨p.conn,p.ku,p.pool,p.nextTmp⟩

def writable (p : Args) (a : Addr) :=
  within (p.conn+1608) 96 a ∨ within (p.conn+1832) 176 a ∨ within (p.conn+2016) 8 a

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  connection : Span lo n p.conn 2024
  update : Span lo n p.ku 7
  labels : Span lo n p.pool 22
  aligned : p.conn.toNat % 8 = 0
  scratch : ∀ a, within p.tmp 32 a → within lo n a
  nextScratch : ∀ a, within p.nextTmp 32 a → within lo n a
  separate : ∀ a, writable p a → ¬within p.ku 7 a ∧ ¬within p.pool 22 a

structure Constants (p : Args) (m : Reader) : Prop where
  update : collect m p.ku 7 = Quic.NextRxKeys.label
  labels : collect m p.pool 22 = Quic.DeriveKeys.labels

def Covers (lo : Addr) (n : Nat) (b : Addr) (k : Nat) :=
  ∀ a, within b k a → within lo n a

def Outside (lo : Addr) (n : Nat) (m t : Reader) :=
  ∀ a, ¬within lo n a → t a = m a

def Change (lo : Addr) (n : Nat) (p : Args) (i k : Nat) (m t : Reader) :=
  ∀ a, ¬within lo n a → ¬within (field p i) k a → t a = m a

structure Copied (lo : Addr) (n : Nat) (p : Args) (src : Addr) (i k : Nat) (m t : Reader) : Prop where
  data : read p i k t = collect m src k
  frame : Change lo n p i k m t

structure Post (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  client : read p 1832 32 t = (reference (input p m)).client
  server : read p 1864 32 t = (reference (input p m)).server
  previous : read p 1944 48 t = (reference (input p m)).previous
  rx : read p 1608 48 t = (reference (input p m)).rx
  tx : read p 1656 48 t = (reference (input p m)).tx
  nextRx : read p 1896 48 t = (reference (input p m)).nextRx
  toggled : phase p t = (reference (input p m)).phase
  firstPN : read64 t (p.conn+2000) = (reference (input p m)).packetNumber
  sent : read64 t (p.conn+2016) = (reference (input p m)).sent
  frame : ∀ a, ¬within lo n a → ¬writable p a → t a = m a

end Quic.KeyUpdate
