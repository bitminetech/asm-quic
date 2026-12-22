import Expected.QuicDeriveSecretMemory
import Expected.QuicInstallKeysMemory
import Expected.QuicHkdfExtractMemory
import Reference.QuicHandshakeKeys

namespace Quic.HandshakeKeys
open Quic.HkdfExtract (Addr within atByte)
open Quic.ExpandLabel (Reader collect Span)
open Quic.CrxTouches.Registered (read64)

structure Args where
  conn : Addr
  tls : Addr
  labels : Addr
  pool : Addr

def Side.src : Side → Nat
  | .client => 128
  | .server => 140

def Side.slot : Side → Nat
  | .client => 120
  | .server => 152

def buffer (p : Args) (d : Side) := atByte p.tls d.slot
def literal (p : Args) (d : Side) := atByte p.labels d.src
def derive (p : Args) (d : Side) : Quic.DeriveSecret.Args :=
  ⟨p.tls,p.tls+88,literal p d,12,buffer p d⟩
def pair (p : Args) : Quic.InstallKeys.Args :=
  ⟨p.conn,1,buffer p .client,buffer p .server,p.pool⟩
def initial (p : Args) : Quic.HkdfExtract.Inputs := ⟨p.labels,p.tls+56,p.tls+88⟩
def expandArgs (p : Args) : Quic.ExpandLabel.Args :=
  ⟨p.tls+88,p.labels+176,7,p.labels+32,32,32,p.tls+184⟩
def finalArgs (p : Args) : Quic.HkdfExtract.Inputs := ⟨p.tls+184,0,p.tls+184⟩
def role (p : Args) (m : Reader) := read64 m (p.conn+16)
def input (p : Args) (n : Nat) (m : Reader) : Input :=
  ⟨role p m,read64 m (p.conn+840),collect m (p.tls+56) 32,Quic.MessageHash.payload m p.tls n⟩

def touches (p : Args) (a : Addr) :=
  within (p.tls+616) 32 a ∨ within (p.tls+88) 96 a
def installed (p : Args) (a : Addr) := touches p a ∨ Quic.InstallKeys.writable (pair p) a
def writable (p : Args) (a : Addr) := installed p a ∨ within (p.tls+184) 32 a

structure Buffers (lo : Addr) (n : Nat) (p : Args) : Prop where
  conn : Span lo n p.conn 1336
  tls : Span lo n p.tls 8168
  labels : Span lo n p.labels 183
  pool : Span lo n p.pool 22
  nonzero : p.labels ≠ 0
  aligned : p.tls.toNat % 8 = 0
  distinct : ∀ a, within p.tls 8168 a → ¬within p.conn 1336 a
  separate : ∀ a, writable p a →
    ¬within p.labels 183 a ∧ ¬within p.pool 22 a

structure Constants (p : Args) (m : Reader) : Prop where
  label : ∀ d, collect m (literal p d) 12 = d.label
  pool : collect m p.pool 22 = Quic.DeriveKeys.labels
  saltBytes : collect m p.labels 32 = salt
  hashBytes : collect m (p.labels+32) 32 = emptyHash
  derived : collect m (p.labels+176) 7 = derivedLabel

def Outside (lo : Addr) (n : Nat) (scope : Addr → Prop) (m t : Reader) :=
  ∀ a, ¬within lo n a → ¬scope a → t a = m a

structure Secrets (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) (both : Bool) : Prop where
  secret : collect t (p.tls+88) 32 = (reference (input p len m)).secret
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : both = true → collect t (buffer p .server) 32 = (reference (input p len m)).server
  frame : Outside lo n (touches p) m t

structure Active (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) : Prop where
  secret : collect t (p.tls+88) 32 = (reference (input p len m)).secret
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : collect t (buffer p .server) 32 = (reference (input p len m)).server
  flags : read64 t (p.conn+840) = (reference (input p len m)).flags
  keys : collect t (p.conn+1112) 96 = (reference (input p len m)).keys
  frame : Outside lo n (installed p) m t

structure Post (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) : Prop where
  secret : collect t (p.tls+88) 32 = (reference (input p len m)).secret
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : collect t (buffer p .server) 32 = (reference (input p len m)).server
  flags : read64 t (p.conn+840) = (reference (input p len m)).flags
  keys : collect t (p.conn+1112) 96 = (reference (input p len m)).keys
  master : collect t (p.tls+184) 32 = (reference (input p len m)).master
  frame : Outside lo n (writable p) m t

end Quic.HandshakeKeys
