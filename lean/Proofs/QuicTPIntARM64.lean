import Expected.QuicTPIntARM64

namespace Quic.TPInt.ARM64

open Arm64

theorem fetch_equal : FetchExpected := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro base m i image
  obtain ⟨aligned, executable, word⟩ := image i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp [aligned, executable, word]

end Quic.TPInt.ARM64
