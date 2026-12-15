import Expected.QuicStreamResetLocalRISCV64Access
import Expected.QuicStreamResetLocalModel

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

inductive FullSteps (wrapper drop receiver callee : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : FullSteps wrapper drop receiver callee [] s s
  | drop {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ StreamDrop.Registered.rvSites)
      (pc : s.regs.get? .PC = some (drop + BitVec.ofNat 64 off))
      (executed : StreamDrop.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (StreamDrop.RISCV64.observe (drop + BitVec.ofNat 64 off) off s :: events) s t
  | callee {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ Quic.HeapFree.RISCV64.sites)
      (pc : s.regs.get? .PC = some (callee + BitVec.ofNat 64 off))
      (executed : Quic.HeapFree.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee
        (Quic.HeapFree.RISCV64.observe (callee + BitVec.ofNat 64 off) off s :: events) s t
  | receiver {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ StreamDropRx.Registered.rvSites)
      (pc : s.regs.get? .PC = some (receiver + BitVec.ofNat 64 off))
      (executed : StreamDropRx.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (StreamDropRx.RISCV64.observe (receiver + BitVec.ofNat 64 off) off s :: events) s t
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : FullSteps wrapper drop receiver callee events u t) :
      FullSteps wrapper drop receiver callee (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t

def run (l : Load .linuxRV) (a : Invocation) (events : List Event)
    (r : Invocation × RAMMachine) : Prop :=
  r.1 = a ∧ FullSteps (buffers a).entry (buffers a).dropEntry ((buffers a).receiver .linuxRV).entry (buffers a).heapEntry events a.initial r.2 ∧
    r.2.regs.get? .PC = some (continuation l)

/-- Each wrapper-only segment consists of retired reset instructions.
    A cleanup segment starts at the actual call destination and includes
    the callee's checked receiver and allocator calls. -/
def allCalls (l : Load .linuxRV) (a : Invocation) (es : List Event) (r : RAMMachine) : Prop :=
  a.caller = l ∧
  (Steps (buffers a).entry es a.initial r ∨
   ∃ pre inner post, ∃ c : StreamDrop.RISCV64.Invocation, ∃ t,
    es = pre ++ inner ++ post ∧
    Steps (buffers a).entry pre a.initial c.initial ∧
    StreamDrop.RISCV64.buffers c = (buffers a).drop .linuxRV ∧ c.callee = a.heapLoad ∧
    c.physical = a.physical ∧ c.footprint = a.footprint ∧
    StreamDrop.RISCV64.Ready a.callee c ∧
    StreamDrop.RISCV64.run a.callee c inner (c,t) ∧ StreamDrop.RISCV64.allCalls a.callee c inner t ∧
    Steps (buffers a).entry post t r)

def registered : Model .linuxRV where
  Initial := Invocation
  Final := Invocation × RAMMachine
  entry := Ready
  run := run
  buffers := buffers
  before := fun a => mappedBytesView a.physical a.initial
  after := fun (a, s) => mappedBytesView a.physical s
  input := fun a => a.input
  status := fun (_, s) => reg s .x10
  abi := fun l a (_, s) => s.regs.get? .PC = some (continuation l) ∧
    Stable a.footprint a.initial s
  callsValid := fun l a es r => allCalls l a es r.2

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.StreamResetLocal.RISCV64
