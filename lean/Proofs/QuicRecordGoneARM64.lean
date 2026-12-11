import Expected.QuicRecordGoneARM64

namespace Quic.RecordGone.ARM64

theorem image_decodes : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

end Quic.RecordGone.ARM64
