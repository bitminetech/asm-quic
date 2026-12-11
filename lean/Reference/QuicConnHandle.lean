import Reference.QuicHandle

namespace Quic.ConnHandle

/-- asm-quic be52e89 defines the connection-slot table in include/state.inc and
    the connection handle in docs/reference/node.md. The low word is the
    connection index, and the high word is the generation read from the slot. -/
def result (table slot : BitVec 64) (generation : BitVec 32) : BitVec 64 :=
  Quic.Handle.result table 2520 slot generation

end Quic.ConnHandle
