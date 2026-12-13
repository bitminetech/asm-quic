import Reference.QuicDropSpaceRecords

open Quic.DropSpaceRecords

namespace Quic.DropSpaceRecords.Vectors

structure Packet where
  space : Nat
  size : Nat
  live : Bool
  flight : Bool
  eliciting : Bool

def conn := 1480
def slots := 4096

def packet (count space phase j : Nat) : Packet :=
  let size := 1 + ((1199 + 17 * j + 31 * phase) % 1452)
  if count ≤ j then ⟨space, size, true, true, true⟩
  else
    let sp := if phase = 1 then (space + 1) % 3
      else if phase ≥ 5 then (space + j) % 3 else space
    let active := phase != 2 && !(phase == 6 && j % 2 == 1) && !(phase == 7 && j % 3 == 1)
    let flies := phase != 3
    ⟨sp, size, active, flies, flies && phase != 4⟩

def encode (p : Packet) : Nat :=
  p.size + 65536 * p.space + 2^24 *
    (p.live.toNat + 2 * p.eliciting.toNat + 4 * p.flight.toNat)

def byteMap (words : List (Nat × Nat)) : Bytes :=
  fun i => UInt8.ofNat (((words.lookup (i - i % 8)).getD 0) / 256 ^ (i % 8) % 256)

def inFlightBytes (ps : List Packet) : Nat :=
  (ps.filter fun p => p.live && p.flight).foldl (fun n p => n + p.size) 0

def elicitingCount (ps : List Packet) (space : Nat) : Nat :=
  ps.countP (fun p => p.live && p.eliciting && p.space == space)

def elicitingField (space : Nat) : Nat := conn + 344 + 496 * space + 488

def check (cap head count space phase : Nat) : Bool := Id.run do
  let before := (List.range cap).map (packet count space phase)
  let occupied := before.take count
  let whereAt := fun j => slots + 128 * ((head + j) % cap) + 16
  let flags := conn + 344 + 496 * space
  let fixed := [(conn + 2192, if cap = 0 then 0 else slots), (conn + 2200, cap),
    (conn + 2208, head), (conn + 2216, count), (conn + 2224, inFlightBytes occupied),
    (flags, 4 * (phase % 2))]
  let eliciting := ([0, 1, 2] : List Nat).map fun s => (elicitingField s, elicitingCount occupied s)
  let info := before.zipIdx.map fun (p, j) => (whereAt j, encode p)
  let request := byteMap [(0, conn), (8, space)]
  let (actual, status) := run (byteMap (fixed ++ eliciting ++ info)) request
  let after := before.zipIdx.map fun (p, j) =>
    if j < count && p.space == space then {p with live := false} else p
  let survivors := after.take count
  let trimmed := (survivors.takeWhile (fun p => !p.live)).length
  if status != 0 then return false
  if readWord actual (conn + 2208) != (head + trimmed) % max 1 cap then return false
  if readWord actual (conn + 2216) != count - trimmed then return false
  if readWord actual (conn + 2224) != inFlightBytes survivors then return false
  for s in [0, 1, 2] do
    if readWord actual (elicitingField s) != elicitingCount survivors s then return false
  for (p, j) in after.zipIdx do
    if readWord actual (whereAt j) != encode p then return false
  if readWord actual flags != 4 * (phase % 2) then return false
  for off in [0, 8, 16] do
    if readWord actual (slots + 128 * cap + off) != 0 then return false
  return true

def main : IO Unit := do
  let mut cases := 0
  for cap in [0, 1, 3, 7, 15] do
    for head in List.range (max 1 cap) do
      for count in List.range (cap + 1) do
        for space in [0, 1, 2] do
          for phase in List.range 8 do
            unless check cap head count space phase do
              throw <| IO.userError s!"failed at {(cap, head, count, space, phase)}"
            cases := cases + 1
  unless cases == 7464 do
    throw <| IO.userError s!"unexpected vector count {cases}"
  IO.println s!"Passed {cases} packet-space retirement reference vectors"

end Quic.DropSpaceRecords.Vectors

def main : IO Unit := Quic.DropSpaceRecords.Vectors.main
