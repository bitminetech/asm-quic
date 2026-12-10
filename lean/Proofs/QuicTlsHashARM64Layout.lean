import Models.QuicTlsHashARM64
namespace Quic.TlsHash.ARM64
open Arm64
theorem layout_satisfies (s : State) (h : TlsLayout s) : ReadyBeforeCall s := by
  dsimp [ReadyBeforeCall]
  refine ⟨?_, ?_, h.size, h.offset, h.count, ?_, ?_, ?_, h.readHeader, h.readBytes,
    h.writeDigest, h.running, h.stackLower, h.stackAligned, h.stackRead, h.stackWrite, ?_, ?_⟩
  all_goals have al := h.aligned; have ex := h.extent; have sp := h.stackLower; have sep := h.separate; omega
end Quic.TlsHash.ARM64
