namespace Quic.RingTidy

def maximumCapacity : Nat := 131071
def recordSize : Nat := 128
def infoOffset : Nat := 16

/-- The physical slot for a logical oldest-to-newest index. -/
def slot (capacity head index : Nat) : Nat := (head + index) % capacity

/-- Sent-packet tracking follows RFC 9002 A.1. The local ring drops the
    oldest retired prefix and retains the suffix in order. -/
def retiredPrefix (live : Nat → Bool) (index : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if live index then 0 else 1 + retiredPrefix live (index + 1) n

def removed (live : Nat → Bool) (capacity head count : Nat) : Nat :=
  retiredPrefix (fun index => live (slot capacity head index)) 0 count

def nextHead (live : Nat → Bool) (capacity head count : Nat) : Nat :=
  slot capacity head (removed live capacity head count)

def nextCount (live : Nat → Bool) (capacity head count : Nat) : Nat :=
  count - removed live capacity head count

def status : UInt64 := 0

end Quic.RingTidy
