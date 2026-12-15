import Proofs.QuicStreamDropRxARM64CalleeFrame
import Proofs.QuicHeapAllocARM64Fetch
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Grants

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.HeapAlloc.Registered (permitted offset_in)
abbrev HFin := Fin HeapAlloc.ARM64.words.length

def changed (p : HeapAlloc.Registered.Buffers) (x : Address) :=
  p.stateRegion.Contains x ∨ p.payloadRegion.Contains x

theorem keepAllocator {allowed : Address → Prop} {m t : Memory} {base : Address}
    (h : MemoryFrame allowed m t) (loaded : Quic.HeapAlloc.ARM64.HasImage base m)
    (outside : ∀ i < 232, ¬ allowed (base + BitVec.ofNat 64 i)) :
    Quic.HeapAlloc.ARM64.HasImage base t := by
  intro i
  obtain ⟨aligned, executable, fetched⟩ := loaded i
  refine ⟨aligned, (h.executable _ _).trans executable, ?_⟩
  rw [← fetched, h.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply outside
  have bound : i.val < 58 := i.isLt
  omega

private def noStore : Instr → Bool
  | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .bitfield _ _ _ _ _ _ | .ret _ => true
  | _ => false

private theorem noStore_mem (base : Address) (s : State) (ins : Instr) (known : noStore ins = true) :
    ((Quic.HeapAlloc.ARM64.program base).evalInst ins s).mem = s.mem := by
  cases ins <;> simp only [noStore, Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst, execInstWithSvc,
    execLdr, execBitfield, execAddSubImm, execAddSubShift, execMoveWide, execDataProc1, execDataProc2,
    execLogicalShift, execCondSelect, execInst, evalAddSub, State.setMem,
    State.setStatus, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

private def stores : List Nat := [28, 32, 39, 41, 42, 43, 44, 46, 47, 50, 55]

private theorem noStore_other (i : HFin) (other : i.val ∉ stores) :
    noStore (Quic.HeapAlloc.ARM64.instructions[i.val]'(by exact i.isLt)) = true := by
  have checked : (List.range 58).all (fun j => stores.contains j ||
      noStore Quic.HeapAlloc.ARM64.instructions[j]!) = true := by decide +kernel
  have bound : i.val < 58 := i.isLt
  have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
  have no : stores.contains i.val = false := by simpa using other
  simpa only [no, Bool.false_or, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i.val < Quic.HeapAlloc.ARM64.instructions.length from i.isLt),
    Option.getD_some] using hit

private theorem store_eval {base : Address} {s : State} {i : HFin}
    {p : Quic.HeapAlloc.Registered.Buffers} (pos : i.val ∈ stores)
    (valid : p.stateRegion.Valid) (payload : p.payloadRegion.Valid)
    (safe : permitted p Quic.HeapAlloc.ARM64.image.length 0 (Quic.HeapAlloc.ARM64.observe base i.val s)) :
    MemoryFrame (changed p) s.mem
      ((Quic.HeapAlloc.ARM64.program base).evalInst
        (Quic.HeapAlloc.ARM64.instructions[i.val]'(by exact i.isLt)) s).mem := by
  have word (a : Address) (v : Address) (fit : inside p.stateRegion a 8 ∨ inside p.payloadRegion a 8) :
      MemoryFrame (changed p) s.mem (s.mem.write64 a v) :=
    MemoryFrame.word _ _ _ (fun j hj => fit.imp (fun h => offset_in valid h hj) (fun h => offset_in payload h hj))
  have word32 (a : Address) (v : BitVec 32) (fit : inside p.stateRegion a 4 ∨ inside p.payloadRegion a 4) :
      MemoryFrame (changed p) s.mem (s.mem.write32 a v) :=
    MemoryFrame.word32 _ _ _ (fun j hj => fit.imp (fun h => offset_in valid h hj) (fun h => offset_in payload h hj))
  obtain ⟨i, hi⟩ := i
  simp only [stores, List.mem_cons, List.not_mem_nil, or_false] at pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := pos
  all_goals
    simp only [Fin.val_mk, Quic.HeapAlloc.ARM64.instructions, List.getElem_cons_zero,
      List.getElem_cons_succ, Program.evalInst, execInstWithSvc,
      execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      BitVec.add_zero, Memory.writeSized, State.setStatus, State.setMem, State.advancePC,
      State.readReg64, Bool.false_eq_true, extendVal, BitVec.setWidth_eq, decide_false, Bool.not_false, Bool.not_true, if_false, if_true]
    simp
    split
    · exact MemoryFrame.refl _ _
    · first | apply word | apply word32
      exact safe.2

theorem allocMemory {p : Quic.HeapAlloc.Registered.Buffers} {s t : State} {events}
    (run : Quic.HeapAlloc.ARM64.Steps p.entry events s t)
    (image : Quic.HeapAlloc.ARM64.HasImage p.entry s.mem)
    (leases : Quic.HeapAlloc.Registered.Leases p Quic.HeapAlloc.ARM64.image.length 0)
    (scope : ∀ e ∈ events, permitted p Quic.HeapAlloc.ARM64.image.length 0 e) :
    MemoryFrame (changed p) s.mem t.mem := by
  induction run with
  | nil => exact MemoryFrame.refl _ _
  | @next s u t i events pc actual rest ih =>
    have fetch := Quic.HeapAlloc.ARM64.fetch_instruction image i
    rw [← pc] at fetch
    have got : u = (Quic.HeapAlloc.ARM64.program p.entry).evalInst
        (Quic.HeapAlloc.ARM64.instructions[i.val]'(by exact i.isLt)) s := by
      cases actual with
      | exec _ decoded =>
        rw [fetch] at decoded
        cases decoded
        rfl
      | halt_unmapped _ unmapped => rw [fetch] at unmapped; contradiction
      | extern ext _ _ => contradiction
      | extern_fault ext _ _ => contradiction
    have changed : MemoryFrame (changed p) s.mem u.mem := by
      rw [got]
      by_cases store : i.val ∈ stores
      · exact store_eval store (leases.valid p.stateRegion List.mem_cons_self) (leases.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (scope _ List.mem_cons_self)
      · rw [noStore_mem _ _ _ (noStore_other i store)]
        exact MemoryFrame.refl _ _
    apply changed.trans
    apply ih (keepAllocator changed image ?_) (fun e he => scope _ (List.mem_cons_of_mem _ he))
    intro j bound inState
    have textValid : (Region.mk p.entry 232).Valid := leases.valid _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have textInside := offset_in textValid (a := p.entry) (w := 232)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ bound
    rcases inState with ram | pl
    · exact leases.stateApart (Region.mk p.entry 232)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ ram textInside
    · exact leases.payloadApart (Region.mk p.entry 232)
        (List.mem_cons_of_mem _ List.mem_cons_self) _ pl textInside


end Quic.HistoryReserve.ARM64
