import Reference.QuicCryptoUnacked

open Quic.CryptoUnacked

private def crypto (offset length : Nat) : Frame :=
  ⟨1, UInt64.ofNat (offset + length * 2^48)⟩

private def stream (offset : UInt64) : Frame := ⟨2, offset⟩

private def wrap : Nat → Record
  | 0 => ⟨true, 0, [crypto 1 2]⟩
  | 1 => ⟨false, 1, [crypto 2 3]⟩
  | 2 => ⟨true, 1, [crypto 40 65535, crypto 140 4]⟩
  | 3 => ⟨true, 1, [crypto 91 32, stream 0]⟩
  | _ => ⟨false, 0, []⟩

-- No ring allocation is necessary when the occupied span is empty.
example : firstUnacked 0 37 (occupied 0 0 0 wrap) = 37 := by decide +kernel

-- The logical span is 3, 0, 1, 2. A scan of only the physical suffix misses 40.
example : firstUnacked 1 100 (occupied 3 4 4 wrap) = 40 := by decide +kernel

example : firstUnacked 1 39 (occupied 2 1 4 wrap) = 39 := by decide +kernel
example : firstUnacked 2 333 (occupied 0 4 4 wrap) = 333 := by decide +kernel

-- Inspect the final frame of a six-frame record. Length bits cannot hide offset zero.
example : firstUnacked 2 19 [⟨true, 2, [stream 1, crypto 11 1, crypto 9 2,
    stream 3, crypto 7 4, crypto 0 65535]⟩] = 0 := by decide +kernel

example : firstUnacked 0 0xffffffffffff [⟨true, 0, [crypto 0x10000000001 3]⟩] =
    0x10000000001 := by decide +kernel

-- Capacity includes unused slots. The occupied count excludes them.
example : firstUnacked 1 100 (occupied 3 3 4 wrap) = 91 := by decide +kernel
example : firstUnacked 0 71 [⟨true, 0, []⟩] = 71 := by decide +kernel
