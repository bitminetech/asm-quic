import Models.QuicVput2ARM64

namespace Quic.Vput2.ARM64
open Arm64

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

end Quic.Vput2.ARM64
