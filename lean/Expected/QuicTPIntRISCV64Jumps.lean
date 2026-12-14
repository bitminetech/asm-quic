import Expected.QuicTPIntRISCV64Prologue
import Expected.QuicTPIntRISCV64LinkedFetch

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def callOffset (stage : Fin 4) : Nat :=
  ([44,66,140,214] : List Nat)[stage.val]

def callDelta (stage : Fin 4) : BitVec 21 :=
  ([-18652,-18626,-18700,-18774] : List (BitVec 21))[stage.val]

def callTarget (base : Address) (stage : Fin 4) : Address :=
  if stage = 0 then base-0x48b0 else base-0x4880

def callPC (base : Address) (stage : Fin 4) : Address := linkedAddress base (callOffset stage)

def callResume (base : Address) (stage : Fin 4) : Address := callPC base stage+4

def afterCall (s : RAMMachine) (base : Address) (stage : Fin 4) : RAMMachine :=
  put (put (put (put s .nextPC (callResume base stage)) .nextPC (callTarget base stage))
    .x1 (callResume base stage)) .PC (callTarget base stage)

def JumpsExpected : Prop :=
  (let profile := Linked.sites .linuxRV
   (List.finRange 4).map (callPC profile.entry) = profile.nested.map Linked.Edge.site ∧
   (List.finRange 4).map (callResume profile.entry) = profile.nested.map Linked.Edge.resume ∧
   (List.finRange 4).map (callTarget profile.entry) = profile.nested.map Linked.Edge.dest) ∧
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (base : Address) (stage : Fin 4),
    let pc := callPC base stage
    let ip := put s .nextPC (callResume base stage)
    s.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 → Sail.BitVec.access (callTarget base stage) 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (currentlyEnabled .Ext_Zca).run ip = .ok true ip →
    InitialFetchGranules mapping s pc (halfword (callOffset stage)) (halfword (callOffset stage+2)) →
    (retireFetched executePrologue).run s = .ok true (afterCall s base stage)

end Quic.TPInt.RISCV64
