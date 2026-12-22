import Expected.QuicDeriveSecretMemory
import Expected.QuicInstallKeysMemory
import Expected.QuicNextRxKeysMemory
import Reference.QuicAppKeys

namespace Quic.AppKeys
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.CrxTouches.Registered (read64)

structure Args where
  conn : Addr
  tls : Addr
  labels : Addr
  pool : Addr
  ku : Addr
  tmp : Addr

def Side.src : Side → Nat
  | .client => 0
  | .server => 12

def Side.slot : Side → Nat
  | .client => 1832
  | .server => 1864

def buffer (p : Args) (d : Side) := atByte p.conn d.slot
def literal (p : Args) (d : Side) := atByte p.labels d.src
def derive (p : Args) (d : Side) : Quic.DeriveSecret.Args :=
  ⟨p.tls,p.tls+184,literal p d,12,buffer p d⟩
def pair (p : Args) : Quic.InstallKeys.Args :=
  ⟨p.conn,2,buffer p .client,buffer p .server,p.pool⟩
def updateArgs (p : Args) : Quic.NextRxKeys.Args := ⟨p.conn,p.ku,p.pool,p.tmp⟩
def role (p : Args) (m : Reader) := read64 m (p.conn+16)
def input (p : Args) (n : Nat) (m : Reader) : Input :=
  ⟨role p m,read64 m (p.conn+1336),collect m (p.tls+184) 32,Quic.MessageHash.payload m p.tls n⟩

def touches (p : Args) (a : Addr) :=
  within (p.tls+616) 32 a ∨ within (buffer p .client) 32 a ∨ within (buffer p .server) 32 a
def installed (p : Args) (a : Addr) := touches p a ∨ Quic.InstallKeys.writable (pair p) a
def writable (p : Args) (a : Addr) := installed p a ∨ within (p.conn+1896) 48 a

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  conn : Span lo n p.conn 1944
  tls : Span lo n p.tls 8168
  labels : Span lo n p.labels 24
  pool : Span lo n p.pool 22
  ku : Span lo n p.ku 7
  distinct : ∀ a, within p.tls 8168 a → ¬within p.conn 1944 a
  separate : ∀ a, writable p a →
    ¬within p.labels 24 a ∧ ¬within p.pool 22 a ∧ ¬within p.ku 7 a

structure Constants (p : Args) (m : Reader) : Prop where
  label : ∀ d, collect m (literal p d) 12 = d.label
  pool : collect m p.pool 22 = Quic.DeriveKeys.labels
  ku : collect m p.ku 7 = Quic.NextRxKeys.label

def Outside (lo : Addr) (n : Nat) (scope : Addr → Prop) (m t : Reader) :=
  ∀ a, ¬within lo n a → ¬scope a → t a = m a

structure Secrets (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) (both : Bool) : Prop where
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : both = true → collect t (buffer p .server) 32 = (reference (input p len m)).server
  frame : Outside lo n (touches p) m t

structure Active (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) : Prop where
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : collect t (buffer p .server) 32 = (reference (input p len m)).server
  flags : read64 t (p.conn+1336) = (reference (input p len m)).flags
  keys : collect t (p.conn+1608) 96 = (reference (input p len m)).keys
  frame : Outside lo n (installed p) m t

structure Post (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) : Prop where
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : collect t (buffer p .server) 32 = (reference (input p len m)).server
  flags : read64 t (p.conn+1336) = (reference (input p len m)).flags
  keys : collect t (p.conn+1608) 96 = (reference (input p len m)).keys
  nextRx : collect t (p.conn+1896) 48 = (reference (input p len m)).nextRx
  frame : Outside lo n (writable p) m t

end Quic.AppKeys
