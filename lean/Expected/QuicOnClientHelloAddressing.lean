import Expected.QuicOnClientHelloContract

namespace Quic.OnClientHello.Registered

/-- The core forms a candidate end from a cursor and an unsigned TLS
    length before comparing it with the enclosing bound. This is an
    address arithmetic condition only. No additional bytes are lent. -/
def Buffers.lengthRoom (b : Buffers) : Prop := b.stop.toNat + 65535 < 2^64

end Quic.OnClientHello.Registered
