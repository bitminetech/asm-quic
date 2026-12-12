import Reference.QuicAllocSlot

open Quic.AllocSlot

def sentinel : Nat := 0x8e38180de1113337

def wordAt (stride count mask generation index : Nat) : Nat :=
  if 1 ≤ index ∧ (index - 1) % (stride / 8) = 0 ∧ (index - 1) / (stride / 8) < count then
    let slot := (index - 1) / (stride / 8)
    let occupied := if mask.testBit slot then 0 else 0x80000000 + slot
    occupied * 4294967296 + generation
  else
    (sentinel ^^^ (0x1111111111111111 * index)) % 18446744073709551616

def original (stride count mask generation address : Nat) : UInt8 :=
  UInt8.ofNat (wordAt stride count mask generation (address / 8) >>> (8 * (address % 8)))

def expected (stride count mask generation first address : Nat) : UInt8 :=
  let slot := 8 + first * stride
  if first < count ∧ slot ≤ address ∧ address < slot + stride then
    let word := 4294967296 + ((generation + 1) % 4294967296)
    if address < slot + 8 then UInt8.ofNat (word >>> (8 * (address - slot))) else 0
  else original stride count mask generation address

def check (stride count mask generation : Nat) : Bool := Id.run do
  let first := ((List.range count).find? (fun i => mask.testBit i)).getD count
  let input address := original stride count mask generation (address + 8)
  let chosen := select input count stride
  if status chosen != (if first = count then 1 else 0) then return false
  if chosen != (if first = count then none else some (first * stride)) then return false
  for address in [:8] do
    if original stride count mask generation address != expected stride count mask generation first address then
      return false
  for address in [:count * stride + 8] do
    if byteAfter input stride chosen address != expected stride count mask generation first (address + 8) then
      return false
  return true

def main : IO Unit := do
  let mut tested := 0
  for stride in [352, 2520] do
    for count in [:7] do
      for mask in [:(1 <<< count)] do
        for generation in [0, 1, 255, 65535, 0x7fffffff, 0xffffffff] do
          if !check stride count mask generation then
            throw (IO.userError s!"slot vector failed for stride={stride} count={count} mask={mask} generation={generation}")
          tested := tested + 1
  IO.println s!"PASS {tested} slot vectors against the Lean reference"
