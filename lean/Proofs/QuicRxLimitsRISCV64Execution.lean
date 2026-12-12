import Proofs.QuicRxLimitsRISCV64PlainPaths
import Proofs.QuicRxLimitsRISCV64UnsetPaths
import Proofs.QuicRxLimitsRISCV64KnownPaths
import Proofs.QuicRxLimitsRISCV64CreditPaths

set_option maxHeartbeats 18000000
set_option maxRecDepth 25000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 125

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem closed_plan (l : Load .linuxRV) (s : Guest) (h : Loaded l s) :
    let p := publicKey l s
    let rows := route p.state p.request
    let t := along l s s.machine rows
    Plan l s rows s.machine t ∧ t.regs.get? .PC = some (returnPC l) ∧
      Gpr.x10.get t = some status ∧ t.mem = (modifiedMachine p s).mem := by
  let p := publicKey l s
  let v := p.state
  let r := p.request
  by_cases outside : exceedsEnd r
  · exact checked_path_0 l s h outside
  · by_cases past : v.streamFinal < r.endOffset
    · exact checked_path_1 l s h outside past
    · by_cases terminal : r.declaresFinal = 0
      · by_cases stream : v.streamMax < r.endOffset
        · exact checked_path_2 l s h outside past terminal stream
        · by_cases advance : advances v r
          · by_cases carry : wrapped v r
            · exact checked_path_3 l s h outside past terminal stream advance carry
            · by_cases credit : v.connectionMax < wrappedTotal v r
              · exact checked_path_4 l s h outside past terminal stream advance carry credit
              · exact checked_path_5 l s h outside past terminal stream advance carry credit
          · exact checked_path_6 l s h outside past terminal stream advance
      · by_cases unset : v.streamFinal = noFinal
        · by_cases regress : regressed v r
          · exact checked_path_7 l s h outside past terminal unset regress
          · by_cases stream : v.streamMax < r.endOffset
            · exact checked_path_8 l s h outside past terminal unset regress stream
            · by_cases advance : advances v r
              · by_cases carry : wrapped v r
                · exact checked_path_9 l s h outside past terminal unset regress stream advance carry
                · by_cases credit : v.connectionMax < wrappedTotal v r
                  · exact checked_path_10 l s h outside past terminal unset regress stream advance carry credit
                  · exact checked_path_11 l s h outside past terminal unset regress stream advance carry credit
              · exact checked_path_12 l s h outside past terminal unset regress stream advance
        · by_cases mismatch : v.streamFinal ≠ r.endOffset
          · exact checked_path_13 l s h outside past terminal unset mismatch
          · by_cases regress : regressed v r
            · exact checked_path_14 l s h outside past terminal unset mismatch regress
            · by_cases stream : v.streamMax < r.endOffset
              · exact checked_path_15 l s h outside past terminal unset mismatch regress stream
              · by_cases advance : advances v r
                · by_cases carry : wrapped v r
                  · exact checked_path_16 l s h outside past terminal unset mismatch regress stream advance carry
                  · by_cases credit : v.connectionMax < wrappedTotal v r
                    · exact checked_path_17 l s h outside past terminal unset mismatch regress stream advance carry credit
                    · exact checked_path_18 l s h outside past terminal unset mismatch regress stream advance carry credit
                · exact checked_path_19 l s h outside past terminal unset mismatch regress stream advance

end Quic.RxLimits.RISCV64
