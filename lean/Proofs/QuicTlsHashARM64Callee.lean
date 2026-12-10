import Proofs.QuicTlsHashARM64Fetch
import Proofs.QuicTlsHashARM64Layout
namespace Quic.TlsHash.ARM64
open Arm64

theorem call_exec_and_result (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (layout : TlsLayout s) (pc : s.pc = base + 28)
    (image : CallImage base delta s.mem)
    (contract : ShaContract run (base + 36 + delta)) :
    ∃ t, Steps (program base) s (relocatedCall base delta s) ∧
      run (relocatedCall base delta s) t ∧ t.readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat (t.mem.read8 (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  have ready := layout_satisfies s layout
  obtain ⟨t, run, digest⟩ := conditional_crypto_call run base delta s ready pc contract
  exact ⟨t, call_steps base delta s layout.running pc image, run, digest⟩
end Quic.TlsHash.ARM64
