import Proofs.QuicTPReadRISCV64CopyEdge

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


open Quic.Copy.RISCV64 (ObservedReplay)

private theorem copyPC {inst : instruction} {ev : Quic.Copy.RISCV64.Event} {pc : Address}
    (h : Quic.Copy.RISCV64.observe pc inst s = some ev) : ev.pc = pc := by
  unfold Quic.Copy.RISCV64.observe at h
  split at h
  · split at h
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · split at h
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
        rfl
      · contradiction
  · split at h
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    · contradiction
  · cases h;rfl

private theorem firstCopy {dest : Address} {es fs : List Quic.Copy.RISCV64.Event} {u : RAMMachine}
    (p : ObservedReplay s es t) (q : ObservedReplay s fs u)
    (left : t.regs.get? .PC = some dest) (right : u.regs.get? .PC = some dest)
    (before : ∀ ev ∈ es, ev.pc ≠ dest)
    (other : ∀ ev ∈ fs, ev.pc ≠ dest) : t = u := by
  induction p generalizing fs u with
  | done =>
    cases q with
    | done => rfl
    | step pc _ obs _ _ =>
      exact (other _ List.mem_cons_self ((copyPC obs).trans (Option.some.inj (pc.symm.trans left)))).elim
  | step pc _ obs step _ ih =>
    cases q with
    | done => exact (before _ List.mem_cons_self ((copyPC obs).trans (Option.some.inj (pc.symm.trans right)))).elim
    | step _ _ _ next tail =>
      rw [step] at next
      cases next
      exact ih tail left right (fun _ h => before _ (List.mem_cons_of_mem _ h))
        (fun _ h => other _ (List.mem_cons_of_mem _ h))

theorem copyUnique {u : RAMMachine} (left : copyReturn a s t) (right : copyReturn a s u) : t = u := by
  obtain ⟨_,ra,_,p,pc,first⟩ := left
  obtain ⟨_,ra',_,r,ret,early⟩ := right
  rw [ra] at ra'
  cases ra'
  exact firstCopy p r pc ret first early

end Quic.TPRead.RISCV64
