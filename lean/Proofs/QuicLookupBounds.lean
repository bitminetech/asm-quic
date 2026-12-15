import Proofs.QuicLookupBaseline

namespace Quic.Lookup
open Quic.Baseline (Equal Region Address)
open Quic.Put24.Contract (Profile)
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs Machine Entered)
variable {p : Profile} {k : TableKind}

theorem member {r : Region} (valid : r.Valid) {i : Nat} (h : i < r.size) :
    r.Contains (atByte r.base i) := by
  unfold Region.Valid at valid
  unfold Region.Contains
  rw [disp (by omega)]
  omega

theorem childBounds {d : Data p k} (m : Machine p)
    (checked : Equal (Slot.Registered.requirements m))
    {s : m.Input} {t : m.State} {es : List Obs}
    (admit : Entered m d.ch k d.b.size s) (run : m.runs d.ch s es t) :
    es.length ≤ (Slot.Registered.retireSites p).length ∧
    ∀ o ∈ es, (d.b.callee p).Contains o.1 := by
  have term : Slot.Registered.Terminates m := checked.terminationAndBounds
  have safe : Slot.Registered.Safety m := checked.memoryBounds
  refine ⟨term.2 _ _ _ _ _ _ admit run,?_⟩
  intro o ho
  obtain ⟨offs,small,pcs⟩ := (safe.2 _ _ _ _ _ _ admit run).1
  have h := List.mem_map_of_mem (f := Prod.fst) ho
  rw [pcs] at h
  obtain ⟨i,hi,hpc⟩ := List.mem_map.mp h
  have good : (Slot.Registered.retireSites p).all
      (fun x => decide (x.1 < (Slot.Registered.image p).length)) = true := by
    cases p <;> decide +kernel
  have active := List.contains_iff_mem.mp (List.all_eq_true.mp small.2 _ hi)
  obtain ⟨site,hs,eq⟩ := List.mem_map.mp active
  rw [← hpc,d.target,← eq]
  exact member (r := d.b.callee p) (d.valid.code _ (by simp)).1
    (of_decide_eq_true (List.all_eq_true.mp good site hs))

end Quic.Lookup
