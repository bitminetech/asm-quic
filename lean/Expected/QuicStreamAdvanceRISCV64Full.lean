import Expected.QuicStreamAdvanceRISCV64
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveRISCV64Baseline

noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

def observationContext (base : Address) (s : RAMMachine) : Quic.RangesRemove.RISCV64.RunContext :=
  ⟨s,base,0,0,id,fun _ => False⟩

def removeWidth (b pc : Address) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (Quic.RangesRemove.RISCV64.halfword (pc-b).toNat) then 4 else 2

def removeEvent (base : Address) (e : Quic.RangesRemove.RISCV64.Event) : Event :=
  let access := (Quic.RangesRemove.RISCV64.registered).data e
  ⟨e.pc,removeWidth base e.pc,match access with
    | none => []
    | some (.read v w) => [(.read,v,w)]
    | some (.write v w) => [(.write,v,w)]⟩

inductive FullSteps (wrapper deletion callee : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : FullSteps wrapper deletion callee [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : FullSteps wrapper deletion callee events u t) :
      FullSteps wrapper deletion callee (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t
  | callee {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ Quic.HeapFree.RISCV64.sites)
      (pc : s.regs.get? .PC = some (callee + BitVec.ofNat 64 off))
      (executed : Quic.HeapFree.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper deletion callee events u t) :
      FullSteps wrapper deletion callee
        (Quic.HeapFree.RISCV64.observe (callee + BitVec.ofNat 64 off) off s :: events) s t
  | removal {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ Quic.RangesRemove.RISCV64.sites)
      (pc : s.regs.get? .PC = some (deletion + BitVec.ofNat 64 off))
      (executed : Quic.RangesRemove.RISCV64.retire.run s = .ok true u)
      (tail : FullSteps wrapper deletion callee events u t) :
      FullSteps wrapper deletion callee
        (removeEvent deletion (Quic.RangesRemove.RISCV64.observe (observationContext deletion s) s off) :: events) s t

end Quic.StreamAdvance.RISCV64
