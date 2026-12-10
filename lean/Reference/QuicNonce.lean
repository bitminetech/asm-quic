import EthLib.Networking.Quic.Varint

namespace Quic.Nonce

/- Source extraction of EthLib.Networking.Quic.Protection.nonce at c8ebfeda.
    The function body and packet-number subtype are unchanged. The import is
    limited to Varint because the full module's unrelated crypto dependencies
    require a newer Lean. -/
namespace Pinned

open EthLib.Networking.Quic
abbrev PacketNumber := Varint

def nonce (iv : Vector UInt8 12) (number : PacketNumber) : Vector UInt8 12 :=
  Vector.ofFn fun i => iv[i] ^^^ UInt8.ofNat (number.val / 256 ^ (11 - i.val))

end Pinned

/-- The same padding and XOR rule for the full 64-bit internal ABI. -/
def nonce (iv : Vector UInt8 12) (number : UInt64) : Vector UInt8 12 :=
  Vector.ofFn fun i => iv[i] ^^^ UInt8.ofNat (number.toNat / 256 ^ (11 - i.val))

theorem agreesWithPinned (iv : Vector UInt8 12) (number : UInt64)
    (bound : number.toNat < 2 ^ 62) :
    nonce iv number = Pinned.nonce iv ⟨number.toNat, bound⟩ := rfl

/-- The ABI writes four initialized zero bytes after the 12-byte nonce. -/
def outputByte (iv : Vector UInt8 12) (number : UInt64) (i : Fin 16) : UInt8 :=
  if h : i.val < 12 then (nonce iv number)[i.val]'h else 0

end Quic.Nonce
