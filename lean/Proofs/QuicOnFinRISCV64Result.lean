import Proofs.QuicOnFinRISCV64Compare
import Proofs.QuicEqualRISCV64Call
import Proofs.RISCV64ResidentWord

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


structure Result (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 130
  sp : HasWord t 2 (stack s)
  slots : Slots p s t
  data : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt
  value : mask (rd p t (slot s 23)) = status (pointers base s) (count p s) (view p s).byteAt

theorem answerFrame (e : Entry p base s perm) (regs : Quic.Equal.RISCV64.sameRegisters t u)
    (aux : Quic.Equal.RISCV64.sameAux t u)
    (mem : u.mem = (patchWord t (p.physical (slot s 23)) v).mem) :
    Frame t u (writes p s) := by
  obtain ⟨choice,tags,cycles,effects⟩ := aux
  refine ⟨⟨?_,tags.symm,effects.symm,cycles.symm,choice.symm,?_⟩,?_⟩
  · intro r hr
    apply Eq.symm
    apply regs
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> contradiction
  · intro i hi
    rw [mem]
    exact RetainsRAM.patchWordRAM _ _ _ i hi
  · intro i hi
    rw [mem]
    apply patch_outside t _ 8 v
    intro j hj eq
    have grant := slotGrant e (i:=23) (by decide)
    have own := writeScoped p grant hj
    rw [e.contiguous _ _ grant _ hj] at own
    exact hi (eq.symm ▸ own)

theorem result (e : Entry p base s perm) (ok : Quic.OnFin.length (pointers base s) = 32)
    (frame : Frame s t (writes p s)) (h : Staged p base s t 32) {footprint}
    (entry : Quic.Equal.RISCV64.Entry (compareKey base s) (view p t) p.physical footprint t) :
    ∃ u, Quic.Equal.RISCV64.Executes t (Quic.Equal.RISCV64.traceAt (compareKey base s)) u ∧
      (Quic.Equal.RISCV64.traceAt (compareKey base s)).length = 298 ∧ Result p base s u := by
  obtain ⟨u,run,len,pc,_,_,_,_,_,_,_,regs,aux,mem⟩ := Quic.Equal.RISCV64.fetchedCall _ _ _ _ _ entry
  let v := (Quic.Equal.reference (view p t).byteAt (slot s 18) (slot s 14) 32).2
  change u.mem = (patchWord t (p.physical (slot s 23)) v).mem at mem
  let q := store p t 0 (slot s 23) 8 v
  have same : view p u = view p q := by
    have eq : u.mem = q.mem := mem
    unfold view
    simp only [eq]
  have sp : u.regs.get? .x2 = some (stack s) :=
    (regs .x2 (by simp [Quic.Equal.RISCV64.EqualScratch])).symm.trans h.sp
  refine ⟨u,run,len,⟨pc,frame_trans frame (answerFrame e regs aux mem)⟩,sp,?_,?_,?_⟩
  · intro i hi
    rw [same]
    exact Slots.save e h.slots (i:=23) (by decide) (by decide) i hi
  · rw [same]
    exact storeData e (i:=23) (by decide) h.data
  · rw [rd,same]
    unfold q
    rw [storedWord e (slotGrant e (by decide))]
    exact checked ok (collect_eq h.copied) h.mac

end Quic.OnFin.RISCV64
