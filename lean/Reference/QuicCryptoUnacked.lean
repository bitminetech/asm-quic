namespace Quic.CryptoUnacked

/-- The sent packet bookkeeping in RFC 9002 Appendix A.1 is per packet
    number space. The frame reference representation is local to asm-quic. -/
structure Frame where
  kind : UInt8
  offsetAndLength : UInt64
  deriving Repr, DecidableEq

structure Record where
  live : Bool
  space : UInt8
  frames : List Frame
  deriving Repr, DecidableEq

/-- The length occupies the upper 16 bits of the frame reference word. -/
def Frame.offset (frame : Frame) : UInt64 :=
  UInt64.ofNat (frame.offsetAndLength.toNat % 2^48)

def frameMin (best : UInt64) (frame : Frame) : UInt64 :=
  if frame.kind == 1 then min best frame.offset else best

def recordMin (space : UInt8) (best : UInt64) (record : Record) : UInt64 :=
  if record.live && record.space == space then
    record.frames.foldl frameMin best
  else best

/-- Earliest outstanding CRYPTO byte in the requested number space, capped
    at the connection's next send offset. The input list contains the
    occupied span of the sent ring in logical order. -/
def firstUnacked (space : UInt8) (sent : UInt64) (records : List Record) : UInt64 :=
  records.foldl (recordMin space) sent

/-- Select the logical occupied span, including slots that have been retired
    and have yet to be removed from the ring. Empty spans read no slot. -/
def occupied (head count capacity : Nat) (slots : Nat → Record) : List Record :=
  (List.range count).map (fun i => slots ((head + i) % capacity))

end Quic.CryptoUnacked
