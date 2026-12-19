import Models.QuicPTOPeriodUncappedRISCV64Full

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def pureEvent (c : FullContext) (i : Nat) : Event :=
  (relativeAddress c.p.base i, none, none)

def firstTrace (c : FullContext) : List Event :=
  let pc := relativeAddress c.p.base
  [(pc 0, some (c.p.spacePtr, 8), none), (pc 2, none, none), (pc 4, none, none), (pc 8, none, none),
    (pc 12, some (c.p.conn + varianceOffset, 8), none), (pc 16, none, none), (pc 20, none, none)]

def smoothSum (c : FullContext) : Word :=
  basePeriod (inputs c.toContext).variance + (inputs c.toContext).smooth

def delaySum (c : FullContext) : Word :=
  smoothSum c + if (inputs c.toContext).space = 2 then (inputs c.toContext).delay else 0

def floorTrace (c : FullContext) : List Event :=
  [22,24,28].map (pureEvent c) ++
    if ((inputs c.toContext).variance <<< (2 : Nat)).toNat < granularity then [pureEvent c 32] else []

def smoothTrace (c : FullContext) : List Event :=
  [(relativeAddress c.p.base 34, some (c.p.conn + smoothOffset, 8), none), pureEvent c 38]

def failTrace (c : FullContext) : List Event := [96,98].map (pureEvent c)

def routeTrace (c : FullContext) : List Event := [42,46,48].map (pureEvent c)

def delayTrace (c : FullContext) : List Event :=
  [(relativeAddress c.p.base 52, some (c.p.conn + delayOffset, 8), none), pureEvent c 56, pureEvent c 60]

def countTrace (c : FullContext) : List Event :=
  (relativeAddress c.p.base 66, some (c.p.conn + countOffset, 8), none) ::
    [pureEvent c 70, pureEvent c 74]

def outputPeriod (c : FullContext) : Word :=
  delaySum c <<< backoff (inputs c.toContext).count

def shiftTrace (c : FullContext) : List Event := [78,82,86].map (pureEvent c)

def successTrace (c : FullContext) : List Event :=
  [(relativeAddress c.p.base 90, none, some (c.p.outPtr, 8)), pureEvent c 92, pureEvent c 94]

structure OutputRAM (c : FullContext) where
  physical : Address
  platform : StableWordRAM c.p.entry c.footprint
  writable : OrdinaryWordWrite c.p.entry c.p.outPtr physical
  separated : ∀ i, i < 8 → ¬ c.footprint (physical + BitVec.ofNat 64 i).toNat
  separateSpace : apart c.p.spacePtr 8 c.p.outPtr 8
  separateCode : apart c.p.base bytes.length c.p.outPtr 8

def storeReference (c : FullContext) (out : OutputRAM c) :=
  match (result (inputs c.toContext)).2 with
  | some v => (patchWord c.p.entry out.physical v).mem
  | none => c.p.entry.mem

/-- Public instruction and memory observations after successful variance scaling. -/
def remainingTrace (c : FullContext) : List Event :=
  firstTrace c ++ floorTrace c ++ smoothTrace c ++
  if (smoothSum c).toNat < (basePeriod (inputs c.toContext).variance).toNat then
    pureEvent c 42 :: failTrace c
  else routeTrace c ++
    if (delaySum c).toNat < (smoothSum c).toNat then delayTrace c ++ failTrace c
    else (if (inputs c.toContext).space = 2 then delayTrace c ++ [pureEvent c 64] else []) ++
      countTrace c ++
      if 64 ≤ backoff (inputs c.toContext).count then failTrace c
      else shiftTrace c ++
      if outputPeriod c >>> backoff (inputs c.toContext).count ≠ delaySum c then failTrace c
      else successTrace c

/-- Exact pinned Sail-fetched execution after successful variance scaling. -/
def ExpectedRemaining : Prop :=
  ∀ (c : FullContext) (out : OutputRAM c), (inputs c.toContext).space.toNat ≤ 2 →
    (inputs c.toContext).variance >>> (62 : Nat) = 0 →
    ∃ t, FetchedFull c.p.base c.p.entry (remainingTrace c) t ∧
      t.mem = storeReference c out ∧ FullReturn c t ∧ (remainingTrace c).length ≤ 30

end Quic.PTOPeriodUncapped.RISCV64
