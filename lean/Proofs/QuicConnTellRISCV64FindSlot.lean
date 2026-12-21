import Proofs.QuicConnTellRISCV64LookupBack
import Proofs.QuicConnTellLookupSlot

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {q : Request} {c : Cursor} {x : Stream} {xs : List Stream} {prior : List Nat}
    {tx : Nat → List Nat} {slots : List (Nat × Address)}

def lookupLog (a : Invocation) (rest : Children RAMMachine) (log : StreamAtLog) :
    List (Observation (lookupChildren a rest).Log) :=
  ((lookupSetupLog a.b ++ [callEvent a.b .lookup]).map Observation.step) ++
    [.nested .streamAt (.inl log)]

theorem findSlot (e : Loaded l a) (z : LookupImage a) (rest : Children RAMMachine)
    (act : Active l a s 262) (ptr : HasWord s 18 (StreamFree.word x.index))
    (source : Walking a.b m q c prior (x::xs) tx) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : VisitSpace .linuxRV slots) :
    ∃ log t, Route engine .linuxRV a.b (lookupChildren a rest) (lookupLog a rest log) s t ∧
      Active l a t 278 ∧ Installed .linuxRV a.b m (bytes a t)
        ((sharedOffset .linuxRV+24,streamWord a.b x.index)::slots) ∧
      log.length ≤ 8 ∧ ∃ u, LookupSeen a u t log := by
  obtain ⟨v,setup,args,keep⟩ := setupLookup e act ptr bank
    (fun d h => by have := fresh d h;omega)
  obtain ⟨step,launched⟩ := launch .lookup e args.active keep z.aligned
  have ready := args.startLookup e launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z (source.lookup e.geometry launched.bank) rest
  have back := (args.backLookup e launched done).1
  have clean := launched.bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  refine ⟨log,t,?_,back,clean.push e.geometry (outputFit _) (by decide)
    (fun d h => by have := fresh d h;omega) done.written,done.bound,_,seen⟩
  exact (Route.block (c := lookupChildren a rest) (setup.append step)
    ((lookupSetupScope e).append (callScope e .lookup))).append child

theorem lookupCost (a : Invocation) (rest : Children RAMMachine)
    (log : StreamAtLog) (count : rest.Log → Nat) (bound : log.length ≤ 8) :
    cost (Sum.elim List.length count) (lookupLog a rest log) ≤ 14 := by
  change 1+(1+(1+(1+(1+(1+(log.length+0)))))) ≤ 14
  omega

end Quic.ConnTell.RISCV64
