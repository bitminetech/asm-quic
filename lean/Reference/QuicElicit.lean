namespace Quic.Elicit

/-- RFC 9002 §2 defines ack-eliciting and in-flight packets. The packet
    builder records these properties in bits 1 and 2 of its flags word. -/
def mark (flags : BitVec 64) : BitVec 64 :=
  flags ||| ((1 <<< 1) ||| (1 <<< 2))

def status : BitVec 64 := 0

end Quic.Elicit
