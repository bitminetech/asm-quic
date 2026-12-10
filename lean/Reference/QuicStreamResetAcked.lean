namespace Quic.StreamResetAcked

/-- Acknowledgement of a RESET_STREAM packet makes the sending half terminal
    (RFC 9000 §3.1, with acknowledgement processing in RFC 9002 §6). The
    stream slot represents this transition as bit 6 of S_FLAGS. -/
def mark (flags : BitVec 64) : BitVec 64 :=
  flags ||| (1 <<< 6)

def status : BitVec 64 := 0

end Quic.StreamResetAcked
