import Expected.QuicRingTidyScope
import Expected.QuicRingTidyRV
import Expected.QuicRingTidyRVBytes
import Expected.QuicRingTidyRVLease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline Quic.Put24.Contract

def ordinaryRV : LeanRV64D.instruction → Bool
  | .C_LD .. | .SHIFTIOP .. | .C_ADD .. | .C_SRLI .. | .C_ANDI ..
  | .C_BEQZ .. | .C_BNEZ .. | .C_ADDI .. | .BTYPE .. | .C_LI ..
  | .C_J .. | .C_SD .. => true
  | .C_JR (.Regidx i) => i == 1
  | _ => false

def RVTiming : Prop :=
  ∀ (a b : RISCV64.Call) (retire : Nat) (cost : RISCV64.TraceEvent → Nat),
    RISCV64.FullEntry a → RISCV64.FullEntry b → RISCV64.PublicEqual a b →
    ∃ leftPre leftScan leftPost rightPre rightScan rightPost t u v w,
      RISCV64.Fetched a.base RISCV64.executePrefix leftPre a.entry a.prefix ∧
      RISCV64.Fetched b.base RISCV64.executePrefix rightPre b.entry b.prefix ∧
      RISCV64.Fetched a.base RISCV64.executeScan leftScan a.prefix t ∧
      RISCV64.Fetched b.base RISCV64.executeScan rightScan b.prefix u ∧
      RISCV64.Fetched a.base RISCV64.executeSuffix leftPost t v ∧
      RISCV64.Fetched b.base RISCV64.executeSuffix rightPost u w ∧
      v.regs.get? .PC = some a.target ∧ w.regs.get? .PC = some b.target ∧
      Duration retire cost (leftPre ++ leftScan ++ leftPost) =
        Duration retire cost (rightPre ++ rightScan ++ rightPost)

def rv64 : Scope where
  image := RISCV64.byteImage
  statusAndReturn := RISCV64.LinkedFullExecutionExpected
  output := RISCV64.ByteCorrespondenceExpected
  bounds := RISCV64.ObservedDataLeaseExpected
  observations := RISCV64.TraceNoninterferenceExpected
  disclosure := PortableDisclosure
  timing := RVTiming
  noExternalEffects := RISCV64.DecodeExpected ∧ (RISCV64.sites.map Prod.snd).all ordinaryRV = true

def LinuxRV64Expected : Prop := Equal (requirements rv64)

end Quic.RingTidy.Registered
