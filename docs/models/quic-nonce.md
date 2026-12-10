# `quic_nonce` reference and development boundary

The [nonce reference](../../lean/Reference/QuicNonce.lean) preserves the full
unsigned 64-bit input range of the existing internal ABI. It uses the formula
from the pinned [EthLib nonce definition](https://github.com/ethereum/EthLib/blob/c8ebfeda63e6603abb6e4db4531f2888bc6b49ec/EthLib/Networking/Quic/Protection.lean)
at commit `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The SHA-256 of
`EthLib/Networking/Quic/Protection.lean` is
`2e5968b118ce86fd963c27c8e36182eef60e809973fd2ee60cf91d6cd943427f`.
The pinned module's crypto import closure fails under Lean 4.29.1 in
`EthLib/Base/Bytes.lean` because `dite_eq_left` and `dite_eq_right` are
unavailable. The nonce body itself uses only the unchanged pinned `Varint`
type and Lean's `Vector`, `UInt8` and `Nat`. The SHA-256 of the imported
`EthLib/Networking/Quic/Varint.lean` is
`cf57a2e482e5c9de160293623e8cfdb555f37e9ac769cfe32c9bf4622cfa1636`.

The local `Pinned.nonce` reproduces the exact source term of `Protection.nonce`
and uses the same `PacketNumber := Varint` alias. The source extraction is
reviewed against the pinned file. The checked `agreesWithPinned` theorem
equates the full-width adapter to this term throughout its protocol domain
`number < 2^62`. Outside that domain, the adapter applies the same formula to
all 64 bits, as required by the existing helper. The output adapter appends
four zero bytes to the 12-byte protocol nonce.
