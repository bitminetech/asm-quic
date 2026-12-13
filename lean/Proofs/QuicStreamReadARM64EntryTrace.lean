import Proofs.QuicStreamReadARM64TraceSpec

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract

def wordOf (value : Nat) : Word := BitVec.ofNat 64 value

@[simp] theorem wordOf_toNat (v : Word) : wordOf v.toNat = v := by
  rw [wordOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def capacityEventsOf (k : Public) : List Access :=
  let start := wordOf k.values.destinationStart
  let extent := wordOf k.values.destinationExtent
  let count := wordOf k.values.count
  [readAt k.entry 0 (k.extents + 16), readAt k.entry 1 (k.extents + 8), idle k.entry 2, idle k.entry 3] ++
    if extent < start then []
    else [readAt k.entry 4 (k.request + 8), idle k.entry 5, idle k.entry 6] ++
      if extent - start < count then [] else [idle k.entry 7]

theorem capacityEventsMatch {p : Profile} (l : Load p) (s : State) :
    capacityTrace l.actualEntry s.cpu = capacityEventsOf (key l s) := by
  unfold capacityEventsOf capacityTrace
  change _ = ([readAt l.actualEntry 0 (reg s.cpu 3 + 16),
      readAt l.actualEntry 1 (reg s.cpu 3 + 8), idle l.actualEntry 2, idle l.actualEntry 3] ++
    if wordOf (dstExtent s.cpu).toNat < wordOf (dstStart s.cpu).toNat then []
    else [readAt l.actualEntry 4 (reg s.cpu 2 + 8), idle l.actualEntry 5, idle l.actualEntry 6] ++
      if wordOf (dstExtent s.cpu).toNat - wordOf (dstStart s.cpu).toNat < wordOf (requested s.cpu).toNat
      then [] else [idle l.actualEntry 7])
  simp only [wordOf_toNat]

def setupEventsOf (k : Public) : List Access :=
  let written := wordOf k.queue.written
  let offset := wordOf k.values.offset
  let count := wordOf k.values.count
  let start := wordOf k.queue.base
  let extent := wordOf k.values.arenaExtent
  [idle k.entry 8, readAt k.entry 9 k.request, readAt k.entry 10 k.extents,
    readAt k.entry 11 (k.stream + 96), idle k.entry 12, idle k.entry 13] ++
  if written >>> 62 ≠ 0#64 then [] else
    [idle k.entry 14, idle k.entry 15] ++
    if written < offset then [] else
      [idle k.entry 16, idle k.entry 17] ++
      if written - offset < count then [] else
        [readAt k.entry 18 (k.stream + 88), idle k.entry 19, idle k.entry 20] ++
        if offset < start then [] else
          [idle k.entry 21, idle k.entry 22, idle k.entry 23] ++
          if extent < written - offset + (offset - start) then [] else
            [idle k.entry 24, idle k.entry 25] ++
            if extent < 16#64 then [] else [readAt k.entry 26 (k.stream + 72), idle k.entry 27]

theorem setupEventsMatch (k : Public) (s : CPU)
    (stream : reg s 0 = k.stream) (request : reg s 2 = k.request) (extents : reg s 3 = k.extents)
    (written : k.queue.written = (queueEnd s).toNat) (start : k.queue.base = (queueStart s).toNat)
    (offset : k.values.offset = (inputOffset s).toNat) (count : k.values.count = (reg s 6).toNat)
    (extent : k.values.arenaExtent = (outerExtent s).toNat) :
    setupTrace k.entry s = setupEventsOf k := by
  unfold setupEventsOf setupTrace
  simp only [stream, request, extents, written, start, offset, count, extent, wordOf_toNat,
    queued, available, skipBytes]

instance (r : Request) (q : Queue) : Decidable (queueFits r q) := by
  unfold queueFits
  infer_instance

def invocationEventsOf (k : Public) (md : Nat → Chunk) : List Access :=
  capacityEventsOf k ++
  if ¬ destinationFits k.values then [idle k.entry 62, idle k.entry 63]
  else if k.values.count = 0 then [idle k.entry 64, idle k.entry 65]
  else setupEventsOf k ++
    if queueFits k.values k.queue ∧ 16 ≤ k.values.arenaExtent then
      loopEventsOf k md k.queue.head (k.queue.written - k.queue.base)
        (k.values.offset - k.queue.base) k.values.count 0
    else [idle k.entry 60, idle k.entry 61]

theorem invocationEventsPublic (k : Public) (md md' : Nat → Chunk)
    (agreement : destinationFits k.values → 0 < k.values.count → queueFits k.values k.queue →
      ∀ link remaining, Reaches k md link remaining →
        headerFits k.values.arenaExtent link → md link = md' link) :
    invocationEventsOf k md = invocationEventsOf k md' := by
  unfold invocationEventsOf
  split
  · rfl
  rename_i cap
  split
  · rfl
  rename_i count
  split
  · rename_i queue
    rw [loopEventsPublic k md md' (agreement (Classical.not_not.mp cap) (Nat.pos_of_ne_zero count)
      queue.1) _ _ _ _ _ .head]
  · rfl

end Quic.StreamRead.ARM64
