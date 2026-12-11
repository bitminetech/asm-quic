import Expected.QuicSetLossTimerRelinked
import Expected.QuicSetLossTimerRISCV64

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Event Word)
open Quic.SetLossTimer.Linked (Site)

def callerHalfword (b : List UInt8) (i : Nat) : BitVec 16 :=
  b[i + 1]!.toBitVec ++ b[i]!.toBitVec

def callerMove (s : RAMMachine) (pc conn : Word) : RAMMachine :=
  put (put (put s .nextPC (pc - 4)) .x10 conn) .PC (pc - 4)

def callerAddress (s : RAMMachine) (pc conn node : Word) : RAMMachine :=
  put (put (put (callerMove s pc conn) .nextPC pc) .x11 (node + 208)) .PC pc

inductive CallerFetched : RAMMachine → List Event → RAMMachine → Prop where
  | done : CallerFetched s [] s
  | next (atPC : s.regs.get? .PC = some pc)
      (executed : (retireFetched execute).run s = .ok true t)
      (tail : CallerFetched t events u) :
      CallerFetched s ((pc, none, none) :: events) u

structure CallerEntry (mapping : LinuxMapping) (s : RAMMachine)
    (pc target conn node stack : Word) (site : Site) : Prop where
  initial : s.regs.get? .PC = some (pc - 6)
  connected : s.regs.get? .x9 = some conn
  clockBase : s.regs.get? .x25 = some node
  stackPointer : s.regs.get? .x2 = some stack
  aligned : ∀ i : Fin 4, Sail.BitVec.access ([pc - 6, pc - 4, pc, target][i.val]'i.isLt) 0 = 0#1
  moveEnabled : (currentlyEnabled .Ext_Zca).run s = .ok true s
  addrEnabled : (currentlyEnabled .Ext_Zca).run (callerMove s pc conn) = .ok true (callerMove s pc conn)
  callEnabled : (currentlyEnabled .Ext_Zca).run (callerAddress s pc conn node) =
    .ok true (callerAddress s pc conn node)
  stageEnabled : let stage := put (callerAddress s pc conn node) .nextPC (pc + 4)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage
  legalAddress : (currentlyEnabled .Ext_Zicfilp).run (callerMove s pc conn) =
    .ok false (callerMove s pc conn)
  legalCall : (currentlyEnabled .Ext_Zicfilp).run (callerAddress s pc conn node) =
    .ok false (callerAddress s pc conn node)
  moveCode : InitialFetchGranules mapping s (pc - 6) 0x8526 0x8593
  addrCode : InitialFetchGranules mapping (callerMove s pc conn) (pc - 4) 0x8593 0x0d0c
  callCode : InitialFetchGranules mapping (callerAddress s pc conn node) pc
    (callerHalfword site.call 0) (callerHalfword site.call 2)

def CallerExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (slide conn node stack : Word) (site : Site),
    site ∈ Relinked.incoming .linuxRV →
    let pc := Relinked.callPC .linuxRV slide site
    let target := Relinked.entry .linuxRV + slide
    let link := Relinked.returnPC .linuxRV slide site
    CallerEntry mapping s pc target conn node stack site →
    ∃ t, CallerFetched s [(pc - 6, none, none), (pc - 4, none, none), (pc, none, none)] t ∧
      t.regs.get? .PC = some target ∧ t.regs.get? .x1 = some link ∧ t.mem = s.mem ∧
      t.regs.get? .x10 = some conn ∧ t.regs.get? .x11 = some (node + 208) ∧
      t.regs.get? .x2 = some stack

end Quic.SetLossTimer.RISCV64
