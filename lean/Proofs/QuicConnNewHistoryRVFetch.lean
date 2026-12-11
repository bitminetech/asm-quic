import Expected.QuicConnNewHistoryRVFetch
import Proofs.QuicConnNewHistoryRV

noncomputable section
namespace Quic.ConnNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM (fetch_from_mapping)

private def fetchKind (i : Fin descriptorSites.length) : Prop :=
  let site := descriptorSites[i.val].1
  (if isRVC site.low then .F_RVC site.low else .F_Base (highAt i ++ site.low)) = site.fetchResult

private theorem fetch_kind (i : Fin descriptorSites.length) : fetchKind i := by
  have bound : i.val < 8 := i.isLt
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 := by omega
  rcases sites with index | index | index | index | index | index | index | index <;>
    simp (config := {decide := true}) [fetchKind, highAt, descriptorSites,
      Encoding.low, Encoding.fetchResult, isRVC, index]

theorem descriptor_fetched : FetchedExpected := by
  intro mapping s entry i pc encoding atPC aligned compressed landingPads grant
  constructor
  · have kind : (if isRVC encoding.low then .F_RVC encoding.low else
        .F_Base (highAt i ++ encoding.low)) = encoding.fetchResult := fetch_kind i
    rw [← kind]
    exact fetch_from_mapping _ _ _ atPC aligned compressed grant
  · exact descriptor_decode s compressed landingPads i

end Quic.ConnNew.RISCV64
