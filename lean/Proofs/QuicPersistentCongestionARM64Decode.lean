import Expected.QuicPersistentCongestionARM64

namespace Quic.PersistentCongestion.ARM64

theorem image_decodes : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

end Quic.PersistentCongestion.ARM64
