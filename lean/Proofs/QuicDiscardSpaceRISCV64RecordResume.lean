import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64RecordFrame
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (Guest saveState savePhys savePC saveSlot saveOffset
  saveRegister SaveChainEntry sites)
open Quic.Vget (relativeAddress)
open Quic.RISCV64.WordRAM

theorem CallFrame.next (h : CallFrame a s) (v : Address) : CallFrame a (put s .nextPC v) :=
  h.trans (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem save_fixed (e : Loaded l a) (h : CallFrame a s) (d : Children l) (i : Nat) (hi : i ≤ 13) :
    let g := recordGuest a d s
    CallFrame a (saveState s g.base g.stack (savePhys g) g.saved i) := by
  let g := recordGuest a d s
  induction i with
  | zero => exact (((h.next _).regWrite 2 (by decide) g.fp).pc _)
  | succ n ih =>
    let stage := put (saveState s g.base g.stack (savePhys g) g.saved n) .nextPC (savePC g.base n+2)
    have before : CallFrame a stage := (ih (by omega)).next _
    have grant := guest_slot e d s (i := n) (by omega)
    exact (before.trans (patch_frame e stage _ 8 (g.saved n) grant)).pc _

theorem record_even (z : RecordEnv a d) (i : Nat) :
    Sail.BitVec.access (relativeAddress (d.load .records).actualEntry (2 * i)) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have aligned := z.codeAligned
  simp only [relativeAddress,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem save_offset (i : Fin 13) :
    ∃ site ∈ sites, site.offset = saveOffset i := by
  refine ⟨sites[i.val+1]'(by have hi := i.isLt;change i.val+1 < 89;omega),List.getElem_mem _,?_⟩
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem RecordsStart.entryPC (h : RecordsStart a s) (e : Loaded l a) (d : Children l) :
    s.regs.get? .PC = some (recordGuest a d s).base :=
  h.pc.trans (congrArg some (destination (bound_calls e d) .records).symm)

theorem RecordsStart.stackPtr (h : RecordsStart a s) (d : Children l) :
    s.regs.get? .x2 = some (recordGuest a d s).stack :=
  Eq.trans (show s.regs.get? .x2 = some (frame (buffers a)) from h.sp)
    (congrArg some (guest_sp a d s).symm)

theorem RecordsStart.saveEntry (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d) :
    let g := recordGuest a d s
    SaveChainEntry s g.base g.stack (savePhys g) g.saved := by
  let g := recordGuest a d s
  have f : CallFrame a s := h.fixed
  obtain ⟨_,zca,pad⟩ := e.live s f
  refine ⟨h.stackPtr d,h.entryPC e d,?_,zca,pad,?_,?_⟩
  · change Sail.BitVec.access (d.load .records).actualEntry 0 = 0#1
    rw [destination (bound_calls e d)]
    exact dest_aligned e .records
  · have init := z.platform.instruction s f (sites[0]) List.mem_cons_self
    simpa only [relativeAddress,show (sites[0]).offset = 0 from rfl,
      show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] using
      (show ∃ mapping, InitialFetchGranules mapping s (relativeAddress g.base 0)
        (DropSpaceRecords.RISCV64.halfword 0) (DropSpaceRecords.RISCV64.halfword 2)
       from ⟨g.view s,init⟩)
  · intro i
    let q := saveState s g.base g.stack (savePhys g) g.saved i.val
    have ok : CallFrame a q := save_fixed e f d i.val (Nat.le_of_lt i.isLt)
    have st := ok.next (savePC g.base i.val+2)
    obtain ⟨_,active,landing⟩ := e.live _ ok
    have idx : i.val < 16 := by have hi := i.isLt;omega
    refine ⟨?_,active,landing,?_,h.readSave _ _ _ i,(guest_slot e d s idx).2.1,?_⟩
    · have even := record_even z (i.val+1)
      rw [show 2 * (i.val+1) = 2 + 2 * i.val by omega] at even
      exact even
    · obtain ⟨site,mem,offset⟩ := save_offset i
      have fetch := z.platform.instruction q ok site mem
      rw [offset] at fetch
      exact ⟨g.view q,fetch⟩
    · exact z.platform.word _ st _ (.inl ⟨i.val,idx,rfl⟩)

end Quic.DiscardSpace.Machine.RISCV64
