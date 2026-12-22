import Expected.QuicInitialDeriveRISCV64CopyEntry

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)

structure Intake where
  setup : List Event
  salt : List Quic.Copy.RISCV64.Event
  prepare : List Event
  cid : List Quic.Copy.RISCV64.Event
  invoke : List Event

def Intake.steps (l : Intake) :=
  l.setup.length + l.salt.length + l.prepare.length + l.cid.length + l.invoke.length

structure Front where
  intake : Intake
  extract : List (List Crypto.RISCV64.Access)

def Stages (base : Address) (s : RAMMachine) (l : Intake) (t : RAMMachine) :=
  ∃ a b c d, Path base s l.setup a ∧
    Quic.Copy.RISCV64.ObservedReplay a l.salt b ∧
    Path base b l.prepare c ∧
    Quic.Copy.RISCV64.ObservedReplay c l.cid d ∧
    Path base d l.invoke t ∧ l.steps ≤ 386

def Start (p : Placement) (base : Address) (s : RAMMachine) (perm : Native.Rights) (l : Front) (u : RAMMachine) :=
  ∃ t, Stages base s l.intake t ∧
    Quic.HkdfExtract.RISCV64.Run t l.extract u ∧
    (∀ row ∈ l.extract, ∀ a ∈ row, Native.GrantAt (scope p base s t perm) a) ∧
    l.extract.length ≤ 22000

end Quic.InitialDerive.RISCV64
