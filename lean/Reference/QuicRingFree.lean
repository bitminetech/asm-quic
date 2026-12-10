namespace Quic.RingFree

/-- The repository's sent-packet ring has room exactly when its unsigned
    count is smaller than its unsigned capacity. -/
def available (count capacity : UInt64) : UInt64 :=
  if count.toNat < capacity.toNat then 1 else 0

end Quic.RingFree
