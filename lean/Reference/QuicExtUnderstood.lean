namespace Quic.ExtUnderstood

/-- The additional critical extension policy in certificates.md at
89462ed7ed5d4d2bf10c235847f53cfa0485e811. The certificate extension scanner
handles the libp2p OID separately. -/
def understood : List UInt8 → Bool
  | [0x55, 0x1d, suffix] => [14, 15, 17, 19, 35, 37].contains suffix
  | _ => false

/-- Both OID outcomes complete the call and produce a u64 result. -/
def reference (oid : List UInt8) : BitVec 64 × BitVec 64 :=
  (0, if understood oid then 1 else 0)

end Quic.ExtUnderstood
