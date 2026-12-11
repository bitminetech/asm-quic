namespace Quic.WakeAt

abbrev Deadline := BitVec 64

def noDeadline : Deadline := -1

/-- RFC 9002 Appendix A.8 selects the earliest eligible recovery time.
    The node's wakeup state accumulates the minimum across its eligible
    timers, with the largest word representing an absent deadline. -/
def deadline (time wake : Deadline) : Deadline := BitVec.ofNat 64 (min time.toNat wake.toNat)

def writes (time wake : Deadline) : Bool := time < wake

def status : BitVec 64 := 0

end Quic.WakeAt
