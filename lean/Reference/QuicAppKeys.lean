import Reference.QuicDeriveSecret
import Reference.QuicInstallKeys
import Reference.QuicNextRxKeys

namespace Quic.AppKeys

structure Input where
  role : BitVec 64
  flags : BitVec 64
  master : List UInt8
  transcript : ByteArray

def Valid (x : Input) :=
  (x.role = 0 ∨ x.role = 1) ∧ x.master.length = 32 ∧ x.transcript.size ≤ 7440

inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

def Side.label : Side → List UInt8
  | .client => "c ap traffic".toUTF8.toList
  | .server => "s ap traffic".toUTF8.toList

def request (x : Input) (d : Side) : Quic.DeriveSecret.Input :=
  ⟨x.master,d.label,x.transcript⟩

def traffic (x : Input) (d : Side) := (Quic.DeriveSecret.reference (request x d)).secret

def install (x : Input) : Quic.InstallKeys.Input :=
  ⟨.applicationData,x.role,traffic x .client,traffic x .server,x.flags⟩

def current (x : Input) := Quic.InstallKeys.reference (install x)

def upcoming (x : Input) : Quic.NextRxKeys.Input :=
  ⟨x.role,traffic x .client,traffic x .server,((current x).keys.drop 32).take 16⟩

structure Result where
  digest : List UInt8
  client : List UInt8
  server : List UInt8
  flags : BitVec 64
  keys : List UInt8
  nextRx : List UInt8

def reference (x : Input) : Result :=
  ⟨Quic.MessageHash.hashed x.transcript,traffic x .client,traffic x .server,
   (current x).flags,(current x).keys,Quic.NextRxKeys.reference (upcoming x)⟩

end Quic.AppKeys
