import Models.QuicOnAckRVEntry

noncomputable section
namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Decode the seven entry instructions from the measured image under the
pinned Linux RV64GC hart's compressed enable and landing-pad settings. -/
def EntryDecodeExpected : Prop :=
  ∀ (s : RAMMachine),
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (compressedSites.map fun (offset, _) => (encdec_compressed_backwards (half offset)).run s) =
      (compressedSites.map fun (_, i) => .ok i s) ∧
    (baseSites.map fun (offset, _) => (encdec_backwards (word offset)).run s) =
      (baseSites.map fun (_, i) => .ok i s)

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_LD (off, src, dst) => some (execute_C_LD off src dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | _ => none

def EntryExpansionExpected : Prop :=
  (compressedSites.map fun (_, i) => expand i) =
    [some (.ExecuteAs (.RTYPE (.Regidx 10, .Regidx 0, .Regidx 25, .ADD))),
      some (.ExecuteAs (.LOAD (0, .Regidx 11, .Regidx 9, false, 8))),
      some (.ExecuteAs (.RTYPE (.Regidx 25, .Regidx 9, .Regidx 9, .ADD))),
      some (.ExecuteAs (.RTYPE (.Regidx 12, .Regidx 0, .Regidx 19, .ADD)))]

end Quic.OnAck.RISCV64
