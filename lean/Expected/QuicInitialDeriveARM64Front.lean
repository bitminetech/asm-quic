import Expected.QuicInitialDeriveARM64Entry
import Expected.QuicCopyARM64
namespace Quic.InitialDerive.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)

structure Intake where
  setup : List Event
  salt : List Quic.Copy.ARM64.Event
  prepare : List Event
  cid : List Quic.Copy.ARM64.Event
  invoke : List Event

def Intake.steps (l : Intake) :=
  l.setup.length + l.salt.length + l.prepare.length + l.cid.length + l.invoke.length

structure Front where
  intake : Intake
  extract : List Crypto.ARM64.Imported.InstructionObservation

def Stages (os : OS) (base : Address) (s : State) (l : Intake) (t : State) :=
  ∃ a b c d, Path (win os) base s l.setup a ∧
    Quic.Copy.ARM64.Executes (copyPC base) l.salt a b ∧
    Path (win os) base b l.prepare c ∧
    Quic.Copy.ARM64.Executes (copyPC base) l.cid c d ∧
    Path (win os) base d l.invoke t ∧ l.steps ≤ 340

def Start (os : OS) (base : Address) (s : State) (l : Front) (u : State) :=
  ∃ t, Stages os base s l.intake t ∧
    Quic.HkdfExtract.ARM64.Run (hmacPC (win os) base) t l.extract u ∧
    l.extract.length ≤ 22000

end Quic.InitialDerive.ARM64
