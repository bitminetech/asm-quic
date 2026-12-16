import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Request
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64
open Quic.HeapFree.RISCV64 (present_put)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

theorem removalAddress (e : Loaded l a) (srv : Services a d) :
    d.actualEntry = (buffers a).entry + 640 ∧
    Remove.returnPC d = (buffers a).entry + 66 := by
  have ent : (buffers a).entry = l.actualEntry := buffer_entry e
  rw [(remove_pos e srv).2.1,(remove_pos e srv).2.2,← ent]
  refine ⟨?_,rfl⟩
  rfl

def removeStep (base dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base 62 s) .nextPC dest) .x1 (address base 66)) .PC dest

theorem one_remove {a : Invocation} {l : Load .linuxRV} (entry : Loaded l a) {s : RAMMachine}
    (h : At (a := a) l s 62)
    (target : address l.actualEntry 62 + sign_extend (m := 64) (578 : BitVec 21) = d.actualEntry) :
    let t := removeStep l.actualEntry d.actualEntry s
    Tracked l.actualEntry a.callee.actualEntry [observe (address l.actualEntry 62) 62 s] s t ∧
      t.regs.get? .PC = some d.actualEntry ∧ CallFrame a t := by
  let st := stage l.actualEntry 62 s
  have f := h.frame.trans (stage_frame a l.actualEntry 62 s)
  have pc : st.regs.get? .PC = some (address l.actualEntry 62) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address l.actualEntry 66) := by
    unfold st stage
    rw [read_put,address,address,BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access d.actualEntry 0 = 0#1 :=
    by rw [← target,pc_relative _ _ (dest := 640) (by decide +kernel)]; exact address_aligned entry _ (by decide)
  have effect := callEffect st _ _ (578) pc next (target.symm ▸ aligned) (entry.live _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at entry h (by decide) d.actualEntry effect
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  have g := f.scratch .nextPC d.actualEntry (by simp [ScratchRegister]) f.present.1 f.present.2
  exact ⟨⟨Steps.wrapper (by decide) h.pc ran (.stop _),
    (((present_put _ _ _).trans (present_put _ _ _)).trans (present_put _ _ _)).trans
      (present_put _ _ _)⟩,read_put _ _ _,
    (g.bookkeeping .x1 (address l.actualEntry 66) (Or.inl rfl) g.present.1 g.present.2).pc _⟩

theorem removal_keeps {base : Address} {n : Nat} {s : RAMMachine} {v dest : Address}
    (h : HasWord s n v) (link : xreg n ≠ .x1) (notPC : xreg n ≠ .PC) (notNext : xreg n ≠ .nextPC) :
    HasWord (removeStep base dest s) n v := by
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test, removeStep, stage, read_put_other _ _ _ _ link, read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notNext] using h

theorem requestData (e : Loaded l a) (s : RAMMachine) {u : Bytes}
    (mem : bytes a s = request (buffers a) u) :
    (R.capacity (removeContext a d s)).toNat = 6 ∧
    (R.index (removeContext a d s)).toNat = 0 := by
  let p := buffers a
  have words := requestWords e.geometry u
  constructor
  · change (mappedBytes (mapping a s) (p.sp - 32 + 8) 8).toNat = 6
    rw [show p.sp - 32 + 8 = slot p 24 by unfold slot frame; bv_omega]
    rw [mappedWord (stackFit e.geometry (d := 24) (by decide)).2.2 mem,words.2]
    rfl
  · change (mappedBytes (mapping a s) (p.sp - 32) 8).toNat = 0
    rw [request_addr,mappedWord (stackFit e.geometry (d := 16) (by decide)).2.2 mem,words.1]
    rfl

end Quic.StreamAdvance.RISCV64
