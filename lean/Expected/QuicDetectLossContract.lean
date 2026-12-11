import Requirements.QuicDetectLoss
import Expected.QuicPut24Contract

namespace Quic.DetectLoss.Expected

open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev Word := BitVec 64

/-- One occupied slot in logical ring order. A retired slot has no live packet. -/
structure Slot where
  offset : Nat
  live : Option Packet
  frameCount : Nat
  deriving DecidableEq, Repr

structure Input where
  space : Nat
  now : Nat
  latestRTT : Nat
  smoothedRTT : Nat
  largestAcked : Option Nat
  firstRTT : Option Nat
  occupied : List Slot
  history : List HistoryEntry
  deriving DecidableEq, Repr

inductive CallerEvent where
  | spaceOffset (space : Nat)
  | ringOffset (index : Nat)
  | removeLost (offset : Nat)
  | congestionEvent (sendTime now : Nat)
  | persistentCongestion (span : Nat)
  deriving DecidableEq, Repr

structure Observation where
  status : Nat
  timerWrite : Option Nat
  removed : List Nat
  calls : List CallerEvent
  deriving DecidableEq, Repr

private def removedSlots (input : Input) (largestAcked : Nat) : List Slot :=
  let delay := lossDelay input.latestRTT input.smoothedRTT
  input.occupied.filter fun slot =>
    match slot.live with
    | none => false
    | some p => eligible input.space largestAcked p && isLost input.now delay largestAcked p

/-- Observations at the detector's own call and commit boundary. A cut at a
callee's entry/return still requires a proof about that linked callee. -/
def observation (input : Input) : Observation :=
  if 2 < input.space then ⟨2, none, [], []⟩
  else
    let initial := [CallerEvent.spaceOffset input.space]
    match input.largestAcked with
    | none => ⟨0, some timerNone, [], initial⟩
    | some largest =>
      let packets := input.occupied.filterMap Slot.live
      let result := detectAndRemove input.space input.now input.latestRTT input.smoothedRTT
        (some largest) packets
      let removed := (removedSlots input largest).map Slot.offset
      let scan := (input.occupied.zipIdx).flatMap fun (slot, index) =>
        let lookup := CallerEvent.ringOffset index
        if slot.offset ∈ removed then [lookup, CallerEvent.removeLost slot.offset] else [lookup]
      let latest := latestInFlightLoss result.lost
      let span := persistentCongestionSpan input.firstRTT input.history result.lost
      let cc := if latest = 0 then [] else [CallerEvent.congestionEvent latest input.now]
      let pc := if span = 0 then [] else [CallerEvent.persistentCongestion span]
      ⟨0, some (encodeLossTime result.lossTime), removed, initial ++ scan ++ cc ++ pc⟩

def ownStack : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 176
  | .linuxArm | .windowsArm | .macosArm => 176
  | .linuxRV => 192

/-- Bounds on the detector's instructions, treating each call as one instruction.
A composed bound adds the linked callees' bound once per dynamic call. -/
def ownSteps (input : Input) : Nat :=
  150 + 110 * input.occupied.length + 25 * input.history.length

structure Regions where
  image : Region
  state : Region
  request : Region
  stack : Region

def Regions.Valid (r : Regions) : Prop :=
  r.image.Valid ∧ r.state.Valid ∧ r.request.Valid ∧ r.stack.Valid ∧
  r.request.size = 16 ∧
  r.state.Disjoint r.request ∧ r.state.Disjoint r.image ∧ r.state.Disjoint r.stack ∧
  r.request.Disjoint r.image ∧ r.request.Disjoint r.stack ∧ r.stack.Disjoint r.image

def fits (r : Region) (a : Word) (size : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + size ≤ r.base.toNat + r.size

inductive MachineEvent where
  | fetch (address : Word) (size : Nat)
  | read (address : Word) (size : Nat)
  | write (address : Word) (size : Nat)
  deriving DecidableEq, Repr

def allowed (r : Regions) : MachineEvent → Prop
  | .fetch a n => fits r.image a n
  | .read a n => fits r.state a n ∨ fits r.request a n ∨ fits r.stack a n
  | .write a n => fits r.state a n ∨ fits r.stack a n

end Quic.DetectLoss.Expected
