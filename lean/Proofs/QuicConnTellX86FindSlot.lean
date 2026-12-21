import Proofs.QuicConnTellX86LookupBack
import Proofs.QuicConnTellLookupSlot

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {q : Request} {c : Cursor} {x : Stream} {xs : List Stream} {prior : List Nat}
    {tx : Nat → List Nat} {slots : List (Nat × Address)}

def lookupLog (a : Invocation os) (rest : Children Cpu) (log : StreamAtLog) :
    List (Observation (lookupChildren a rest).Log) :=
  ((lookupSetupLog os.profile a.b ++ [callEvent os.profile a.b .lookup]).map Observation.step) ++
    [.nested .streamAt (.inl log)]

theorem findSlot (e : Loaded l a) (z : LookupImage a) (rest : Children Cpu)
    (act : Active a s 313) (ptr : s.regs.rbp = (StreamFree.word x.index))
    (source : Walking a.b m q c prior (x::xs) tx) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : VisitSpace os.profile slots) :
    ∃ log t, Route engine os.profile a.b (lookupChildren a rest) (lookupLog a rest log) s t ∧
      Active a t 343 ∧ Installed os.profile a.b m (bytes t.mem)
        ((sharedOffset os.profile+24,streamWord a.b x.index)::slots) ∧
      log.length ≤ 8 ∧ ∃ u, LookupSeen a u t log := by
  obtain ⟨v,setup,args,keep⟩ := setupLookup e act ptr bank
    (fun d h => by have := fresh d h;omega)
  have dest : canonical (a.b.child .streamAt) = true := by
    apply (z.executable _ _).2
    change _ ≤ _ ∧ _ < _ + 24
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide)⟩
  obtain ⟨step,launched⟩ := launch .lookup e args.active keep dest
  have ready := args.startLookup e launched
  obtain ⟨log,t,child,done,seen⟩ := ready.execute e z (source.lookup e.geometry launched.bank) rest
  have back := (args.backLookup e launched done).1
  have clean := launched.bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  refine ⟨log,t,?_,back,clean.push e.geometry (outputFit _) (by cases os <;> decide)
    (fun d h => by have := fresh d h;omega) done.written,done.bound,_,seen⟩
  exact (Route.block (c := lookupChildren a rest) (setup.append step)
    ((lookupSetupScope e).append (callScope e .lookup))).append child

theorem lookupCost (a : Invocation os) (rest : Children Cpu)
    (log : StreamAtLog) (count : rest.Log → Nat) (bound : log.length ≤ 8) :
    cost (Sum.elim List.length count) (lookupLog a rest log) ≤ 14 := by
  change 1+(1+(1+(1+(1+(1+(log.length+0)))))) ≤ 14
  omega

end Quic.ConnTell.X86_64
