import Proofs.QuicFramesOutRISCV64AtPending

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)


open Quic.Expected.AppPending.Baseline (readPlan slotReadPlan)

theorem planEq (b : Buffers) (r : Address) (w : Word) :
    readPlan .linuxRV (pendingKey .linuxRV b r w) = queryReadPlan b := by
  have slots : (b.slots.map pendingIndex).flatMap
      (slotReadPlan ∘ Expected.AppPending.slotAddress (b.arena + BitVec.ofNat 64 b.table)) =
      b.slots.flatMap (fun x => slotReadPlan (b.stream x.index)) := by
    rw [List.flatMap_map]
    simp only [Function.comp_def,pendingPtr]
  unfold readPlan
  rw [if_neg (by decide : Profile.linuxRV.stack ≠ 8),List.append_nil]
  unfold queryReadPlan
  rw [← slots]
  rfl

theorem AtPending.writable (_h : AtPending a s) (e : Loaded l a) :
    canWrite a.b (scratchAt .linuxRV a.b 16) 8 :=
  ⟨by decide,e.geometry.sharedAlign (by decide) (by decide),
    .inr (.inr (.inr (.inr (e.geometry.sharedWord (by decide)))))⟩

theorem AtPending.entry (h : AtPending a s) (e : Loaded l a) (z : PendingImage a) :
    Quic.Expected.AppPending.RISCV64.Entry (queryLoad a)
      (pendingArgs .linuxRV a.b) (a.b.slots.map pendingIndex) (queryMachine z s) := by
  have g := e.geometry
  have ret := g.pendingReturn (queryLocation a)
  have frame := h.frame.platform
  have sp : Quic.Expected.AppPending.RISCV64.wordReg (queryMachine z s).cpu .x2 = childSP .linuxRV a.b :=
    reg2 h.sp
  have linear := e.writeLinear _ _ (h.writable e)
  refine ⟨pendingLink e.link,?_,⟨h.state,h.offset,h.selector,h.out⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    z.write s frame,linear,?_,?_⟩
  · rw [queryEntry e];exact h.pc
  · rw [sp];exact g.nested_aligned
  · rw [queryReturn e];exact h.link
  · rw [queryReturn e,resume,e.located.entry]
    exact address_aligned e (callOffset .pending+4) (by decide)
  · rw [queryReturn e]
    have hit := offset_in g.code ret (show 0 < 2 by decide)
    exact e.executable _ (by simpa using hit)
  · rw [h.key e z]
    exact g.pendingGeometry z.text (queryLocation a) _
  · rw [h.key e z]
    exact (h.reads e).owned g e.fields z.owner _
  · rw [queryEntry e]
    intro i hi
    have hit := offset_in z.text.valid
      (show inside (pendingText .linuxRV a.b) (a.b.child .pending) 272 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) (show i < 272 from hi)
    have eq := frame.ram _ (z.fixed _ hit)
    change mappedRead a.physical s (a.b.child .pending + BitVec.ofNat 64 i) = _
    rw [← z.image i hi]
    unfold mappedRead
    erw [eq]
  · rw [queryEntry e]
    exact z.fetch s frame
  · rw [h.key e z,planEq]
    exact z.read s frame
  · intro v away i hi equal
    change a.physical v = a.physical (scratchAt .linuxRV a.b 16) + BitVec.ofNat 64 i at equal
    have eq := e.writeInjective _ v _ (h.writable e) i hi ((linear i hi).trans equal.symm)
    apply away
    change (v - scratchAt .linuxRV a.b 16).toNat < 8
    rw [← eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact hi
  · intro i hi
    change ¬ z.footprint (a.physical (scratchAt .linuxRV a.b 16) + BitVec.ofNat 64 i).toNat
    rw [← linear i hi]
    exact z.reserve i hi

end Quic.FramesOut.RISCV64
