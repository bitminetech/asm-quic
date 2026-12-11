import Models.QuicRingTidyRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def DecodeExpected : Prop :=
  ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    ∀ i : Fin sites.length, (sites[i.val].1.decode).run s = .ok sites[i.val].2 s

def OffsetsExpected : Prop :=
  (sites.map (fun site => site.1.length)).scanl Nat.add 0 = offsets ++ [byteImage.length]

def FetchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (base : Address) (i : Fin sites.length),
    let pc := base + BitVec.ofNat 64 offsets[i.val]!
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    FetchGranules mapping s pc sites[i.val].1.low (siteHigh i) →
    (fetch ()).run s = .ok sites[i.val].1.fetchResult s

end Quic.RingTidy.RISCV64
