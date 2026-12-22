import Expected.QuicInitialDeriveX86Entry
import Expected.QuicCopyX86_64
namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

structure CopyCode (base : Val) (s : Cpu) : Prop where
  loaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  separate : ∀ i < 11, stackFree s (atByte (copyPC base) i)
  target : canonical (copyPC base) = true

structure Intake where
  setup : List Event
  salt : List Quic.Copy.X86_64.Event
  prepare : List Event
  cid : List Quic.Copy.X86_64.Event
  invoke : List Event

def Intake.steps (l : Intake) :=
  l.setup.length + l.salt.length + l.prepare.length + l.cid.length + l.invoke.length

structure Front where
  intake : Intake
  extract : List Crypto.X86_64.Event

def Stages (base : Val) (s : Cpu) (l : Intake) (t : Cpu) :=
  ∃ a b c d, Path base s l.setup a ∧
    Quic.Copy.X86_64.Executes (copyPC base) l.salt a b ∧
    Path base b l.prepare c ∧
    Quic.Copy.X86_64.Executes (copyPC base) l.cid c d ∧
    Path base d l.invoke t ∧ l.steps ≤ 110

def Start (os : OS) (base : Val) (s : Cpu) (l : Front) (u : Cpu) :=
  ∃ t, Stages base s l.intake t ∧
    Quic.HkdfExtract.X86_64.Run (hmacPC (win os) base)
      (Extract.grants (hmacPC (win os) base) (atByte (bottom s) 688) (atByte (bottom s) 1664)) t l.extract u ∧
    l.extract.length ≤ 22000

end Quic.InitialDerive.X86_64
