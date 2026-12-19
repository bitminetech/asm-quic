import Proofs.QuicOnLossTimerRISCV64PeriodEvidence

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)
theorem localWork (e : Loaded load a) : Local a (a.b.work .linuxRV) := by
  unfold Local
  rw [frame_eq _,e.geometry.work_nat,show workOffset .linuxRV = 112 by rfl]
  omega

theorem localNext (e : Loaded load a) : Local a (a.b.work .linuxRV + 8) := by
  unfold Local
  rw [frame_eq _,e.geometry.next_nat,show workOffset .linuxRV = 112 by rfl]
  omega


theorem PeriodEvidence.fixed (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) : CallFrame a t := by
  have fixed := h.framed.1
  have regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = t.regs.get? r := by
    intro r outside
    apply (fixed.regs r outside).trans
    symm
    apply ev.keeps
    unfold PTOPeriodUncapped.RISCV64.Preserved
    repeat' first | constructor | (intro eq; subst r; apply outside; simp [duringCall,volatileReg,ScratchRegister])
  have live : Present a t := by
    apply fixed.present.transport
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> exact (ev.keeps _ (by unfold PTOPeriodUncapped.RISCV64.Preserved;decide)).symm
  have mem := ev.mem
  cases res : (periodResult a x).2 with
  | none =>
    rw [res] at mem
    change t.mem = s.mem at mem
    exact ⟨regs,by rw [mem];exact fixed.ram,fun i hi => by rw [mem];exact fixed.retains i hi,live⟩
  | some v =>
    rw [res] at mem
    have patching := patch_frame e s _ 8 v (periodWrite e.geometry)
    refine ⟨regs,?_,?_,live⟩
    · intro i hi
      rw [mem]
      exact (fixed.ram i hi).trans (patching.2 i hi)
    · intro i hi
      rw [mem]
      exact patching.retains i (fixed.retains i hi)

theorem PeriodEvidence.restore (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) (c : Anchored a s) :
    Framed a t ∧ Saved a (bytes a t) ∧ View a.b (bytes a t) (original a) ∧
      (∀ w, (periodResult a x).2 = some w → wordAt (bytes a t) (a.b.work .linuxRV + 8) = w)
    := by
  have mem := ev.mem
  cases res : (periodResult a x).2 with
  | none =>
    rw [res] at mem
    change t.mem = s.mem at mem

    have beq := bytes_mem_congr (a := a) mem
    have f : Framed a t := ⟨ev.fixed e h,by rw [beq];exact h.framed.2⟩
    rw [beq]
    exact ⟨f,c.bank,c.view,by simp⟩

  | some w =>
    rw [res] at mem

    have eq : bytes a t = written (bytes a s) (a.b.work .linuxRV + 8) w := by
      have wr := store_bytes (s := s) e e.geometry.workNext.fit (periodWrite e.geometry) w
      exact (bytes_mem_congr (a := a) mem).trans wr
    have f := h.framed.word (ev.fixed e h) (periodWrite e.geometry) eq

    rw [eq]
    refine ⟨f,c.bank.store e (localNext e) _,c.view.stack e.geometry e.geometry.workNext.read _,?_⟩
    · intro v same
      cases Option.some.inj same
      exact wordWritten _ _ _

structure PeriodBack (a : Invocation) (x : Address) (s t : RAMMachine) : Prop where
  ready : Ready a t 184
  keeps : Across s t
  status : t.regs.get? .x10 = some (periodResult a x).1
  result : ∀ w, (periodResult a x).2 = some w → wordAt (bytes a t) (a.b.work .linuxRV + 8) = w

theorem PeriodEvidence.back (ev : PeriodEvidence a x s t) (e : Loaded load a)
    (h : PeriodStart a x s) (c : Anchored a s) : PeriodBack a x s t := by
  obtain ⟨f,bank,view,result⟩ := ev.restore e h c
  refine ⟨⟨⟨⟨?_,f.1⟩,?_,bank,f⟩,view,?_,?_⟩,?_,ev.status,result⟩
  · rw [e.caller,← e.entry];exact ev.pc
  · exact (ev.keeps .x2 (by unfold PTOPeriodUncapped.RISCV64.Preserved;decide)).trans h.sp
  · exact (ev.keeps .x22 (by unfold PTOPeriodUncapped.RISCV64.Preserved;decide)).trans c.state
  · exact (ev.keeps .x9 (by unfold PTOPeriodUncapped.RISCV64.Preserved;decide)).trans c.conn
  · refine ⟨?_,?_,?_,?_⟩ <;> exact ev.keeps _ (by unfold PTOPeriodUncapped.RISCV64.Preserved;decide)


end Quic.OnLossTimer.RISCV64
