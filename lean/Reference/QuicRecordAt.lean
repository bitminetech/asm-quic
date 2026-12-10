namespace Quic.RecordAt

/-- RFC 9002 Appendix A.1 motivates tracking sent packets. For this repository's
    circular representation, the logical index counts from the oldest record
    (or identifies the append slot after space has been reserved). The result
    is a byte offset from the state base. -/
def offset (base head capacity index : UInt64) : UInt64 :=
  UInt64.ofNat (base.toNat + ((head.toNat + index.toNat) % capacity.toNat) * 128)

end Quic.RecordAt
