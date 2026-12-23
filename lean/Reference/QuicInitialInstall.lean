import Reference.QuicInitialDerive
import Reference.QuicInstallKeys

namespace Quic.InitialInstall
open Quic.InstallKeys (Direction Result choose)
open Quic.InitialDerive (keys Side)

structure Input where
  role : BitVec 64
  dcid : List UInt8
  flags : BitVec 64

def Valid (x : Input) := (x.role = 0 ∨ x.role = 1) ∧ x.dcid.length ≤ 20

def side (role : BitVec 64) := choose role Side.client Side.server

def material (x : Input) (d : Direction) := keys x.dcid (side x.role d)

def reference (x : Input) : Result :=
  ⟨Quic.Space.offset .initial, material x .rx ++ material x .tx, x.flags ||| 3⟩

end Quic.InitialInstall
