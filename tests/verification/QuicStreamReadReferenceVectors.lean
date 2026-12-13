import Reference.QuicStreamRead

open Quic.StreamRead

-- Non-monotonic arena links are normal when the allocator reuses blocks.
def queue : Queue := ⟨64, 30, 39⟩

def chunks (i : Nat) : Chunk :=
  if i = 64 then ⟨32, 5⟩ else if i = 32 then ⟨0, 4⟩ else ⟨0, 0⟩

def payload (i : Nat) : UInt8 := UInt8.ofNat i

def req (offset count : Nat) (start := 3) (dstExtent := 13) (srcExtent := 96) : Request :=
  ⟨offset, count, start, dstExtent, srcExtent⟩

#guard reference (req 32 6) queue chunks payload = .copied [82, 83, 84, 48, 49, 50]
#guard reference (req 30 9) queue chunks payload = .copied [80, 81, 82, 83, 84, 48, 49, 50, 51]
#guard reference (req 35 4) queue chunks payload = .copied [48, 49, 50, 51]
#guard reference (req 39 0) queue chunks payload = .copied []
#guard reference (req (2^64-1) 0) ⟨3, 0, 2^62⟩ chunks payload = .copied []
#guard reference (req 32 6 3 8) queue chunks payload = .bufferTooSmall
#guard reference (req 32 0 3 2) queue chunks payload = .bufferTooSmall
#guard reference (req 29 2) queue chunks payload = .invalidArgument
#guard reference (req 39 1) queue chunks payload = .invalidArgument
#guard reference (req 32 6 3 13 15) queue chunks payload = .invalidArgument
#guard reference (req 32 6 3 13 79) queue chunks payload = .invalidArgument
#guard reference (req 32 6 3 13 84) queue chunks payload = .invalidArgument
#guard reference (req 32 6) {queue with head := 65} chunks payload = .invalidArgument
#guard reference (req 32 6) {queue with written := 2^62} chunks payload = .invalidArgument
#guard reference (req 32 6) queue (fun _ => ⟨64, 5⟩) payload = .invalidArgument
#guard reference (req 32 3) queue (fun _ => ⟨0, 5⟩) payload = .invalidArgument
#guard reference (req 32 6) queue (fun _ => ⟨0, 0⟩) payload = .invalidArgument
