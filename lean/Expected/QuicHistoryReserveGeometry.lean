import Expected.QuicHistoryReserveLinked

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)

/-- Only data that drive scans, address calculations, and the two calls.
No packet number, ACK bit, packet space, unrelated payload or prior stack
byte appears in this projection. -/
structure Geometry where
  heap : Extent
  connection : Nat
  sent : Nat
  cap : Nat
  head : Nat
  ring : List Endpoint
  capacity : Nat
  old : Nat
  times : List Nat
  slots : Nat

def geometry (l : Layout a) : Geometry :=
  ⟨a.heap,a.connection.start,a.sentBlock.start+16,l.cap,l.head,a.ring,
    a.history.capacity,payload a.historyBlock,a.history.entries.map Entry.time,a.requestSlots⟩

def ringScan : List Endpoint → Nat
  | [] => 0
  | p :: ps => if p.live && p.ackEliciting then 0 else ringScan ps + 1

def cutoff : List Endpoint → Option Nat
  | [] => none
  | p :: ps => if p.live && p.ackEliciting then some p.time else cutoff ps

def beforeTime (low : Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => if t < low then beforeTime low ts + 1 else 0

def Geometry.skipped (g : Geometry) := (cutoff g.ring).elim 0 (fun t => beforeTime t g.times)

def Geometry.count (g : Geometry) :=
  if (cutoff g.ring).isSome then g.times.length - g.skipped else 0

def Geometry.source (g : Geometry) := g.old + 24*g.skipped
def Geometry.trailer (g : Geometry) := g.sent + 128*g.cap
def Geometry.slot (g : Geometry) (i : Nat) := g.sent + 128*((g.head+i)%g.cap)

end Quic.HistoryReserve.Registered
