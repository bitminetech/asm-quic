import Reference.QuicRangesAdd

open Quic.RangesAdd

abbrev Word := UInt64

def wordAt (words : Array Word) (i : Nat) : Word := words[i]?.getD 0

def erase (words : Array Word) (count index : Nat) : Array Word := Id.run do
  let mut result := words
  for i in [index:count-1] do
    result := result.set! (2 + 2*i) (wordAt result (4 + 2*i))
    result := result.set! (3 + 2*i) (wordAt result (5 + 2*i))
  return result

def oracle (words : Array Word) (capacity : Word) (start end_ : Word) :
    Word × Array Word := Id.run do
  let count := (wordAt words 1 &&& 255).toNat
  if (capacity != 4 && capacity != 6) || count > capacity.toNat || start > end_ then
    return (2, words)
  let mut first := 0
  for i in [:count] do
    if wordAt words (3 + 2*i) < start then
      first := i + 1
    else break
  let mut result := words
  let mut count := count
  let mut start := start
  let mut end_ := end_
  if first < count && wordAt result (2 + 2*first) ≤ end_ then
    start := min start (wordAt result (2 + 2*first))
    end_ := max end_ (wordAt result (3 + 2*first))
    for _ in [:count] do
      if first + 1 < count && wordAt result (4 + 2*first) ≤ end_ then
        end_ := max end_ (wordAt result (5 + 2*first))
        result := erase result count (first + 1)
        count := count - 1
      else break
  else if count < capacity.toNat then
    for i in [:count-first] do
      let slot := count - i
      result := result.set! (2 + 2*slot) (wordAt result (2*slot))
      result := result.set! (3 + 2*slot) (wordAt result (2*slot + 1))
    count := count + 1
  else
    if capacity = 6 then
      return (1, words)
    first := min first (count - 1)
    start := min start (wordAt result (2*count))
    end_ := max end_ (wordAt result (2*count + 1))
    for _ in [:count-first-1] do
      result := erase result count (first + 1)
      count := count - 1
  result := result.set! (2 + 2*first) start
  result := result.set! (3 + 2*first) end_
  result := result.set! 1 ((wordAt words 1 &&& 0xffffffffffffff00) ||| UInt64.ofNat count)
  return (0, result)

def byte (w : Word) (i : Nat) : UInt8 := (w >>> UInt64.ofNat (8 * (i % 8))).toUInt8

def check (capacity : Word) (count : Nat) (origin start end_ : Word) : IO Unit := do
  let mut words := (List.range 15).toArray.map fun k =>
    0x11ee223355779900 + 0x030d057e9bc111d1 * UInt64.ofNat k
  words := words.set! 1 (((origin ^^^ 0xaabbccddeeff1100) &&& 0xffffffffffffff00) ||| UInt64.ofNat count)
  for i in [:min count 6] do
    words := words.set! (2 + 2*i) (origin + 4 + 8 * UInt64.ofNat i)
    words := words.set! (3 + 2*i) (origin + 6 + 8 * UInt64.ofNat i)
  let (expectedStatus, expectedWords) := oracle words capacity start end_
  let input : ByteMemory := fun address =>
    if address < 120 then byte (wordAt words (address / 8)) address
    else byte (wordAt #[0xd311, start, end_, capacity, 0xf476] ((address - 120) / 8)) address
  let (status, after) := reference input 8 128
  if status != expectedStatus then
    throw (IO.userError s!"status mismatch at {(capacity, count, origin, start, end_)}")
  for address in [:160] do
    let expected := if address < 120 then byte (wordAt expectedWords (address / 8)) address else input address
    if after address != expected then
      throw (IO.userError s!"byte mismatch at {(capacity, count, origin, start, end_, address)}")

def main : IO Unit := do
  let mut total := 0
  for cap in [4, 6] do
    for count in [:cap.toNat+1] do
      for origin in [0, 0x7fffffffffffffe8, 0x8000000000000000, 0xffffffffffffffbf] do
        for start in [:53] do
          for end_ in [:53] do
            check cap count origin (origin + UInt64.ofNat start) (origin + UInt64.ofNat end_)
            total := total + 1
    for count in [cap.toNat+1:256] do
      check cap count 0 4 7
      total := total + 1
  for cap in [0, 1, 3, 5, 7, 0x8000000000000000, 0xffffffffffffffff] do
    check cap 0 0 4 7
    total := total + 1
  IO.println s!"PASS all {total} focused cases agree with the Lean reference for status and all 160 bytes"
