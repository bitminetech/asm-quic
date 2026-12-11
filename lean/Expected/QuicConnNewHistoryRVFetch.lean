import Expected.QuicConnNewHistoryRV
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.ConnNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM (Address LinuxMapping FetchGranules)

def descriptorOffsets : List Nat := [0, 4, 8, 10, 12, 14, 18, 22]

def Encoding.low : Encoding → BitVec 16
  | .compressed half => half
  | .base word => word.extractLsb' 0 16

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed half => .F_RVC half
  | .base word => .F_Base word

def highAt (i : Fin descriptorSites.length) : BitVec 16 :=
  match descriptorSites[i.val].1 with
  | .base word => word.extractLsb' 16 16
  | .compressed _ => (((descriptorSites[i.val + 1]?).map Prod.fst).getD (.compressed 0)).low

def FetchedExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (entry : Address) (i : Fin descriptorSites.length),
    let pc := entry + BitVec.ofNat 64 descriptorOffsets[i.val]!
    let encoding := descriptorSites[i.val].1
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    FetchGranules mapping s pc encoding.low (highAt i) →
    (fetch ()).run s = .ok encoding.fetchResult s ∧
      encoding.decode.run s = .ok descriptorSites[i.val].2 s

end Quic.ConnNew.RISCV64
