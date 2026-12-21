import Proofs.RISCV64ResidentWord
import Proofs.QuicConnTellRISCV64CopyState

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Move} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem copy_start (e : Loaded load a) (k : AtCopy a r d s) :
    let p := (copyInput a r d s).call
    CopyState r a s (p.start (mapping a s) a.physical) p.eight := by
  let p := (copyInput a r d s).call
  let m := mapping a s
  have base : CallFrame a p.state := k.frame
  have loaded : CallFrame a (p.loaded m) := base.advance _ _ _ (by simp [ScratchRegister])
  have mask : CallFrame a (p.maskState m) := loaded.advance _ _ _ (by simp [ScratchRegister])
  have guard : CallFrame a (p.guardState m) := mask.advance _ _ _ (by simp [ScratchRegister])
  have frame : CallFrame a (p.initialized m) := by
    unfold EntryInput.initialized
    split
    · exact (guard.set _).advance _ _ _ (by simp [ScratchRegister])
    · exact guard.set _
  have link : p.state.regs.get? .x1 = some (continuation (a.calls (copySite .linuxRV r.key))) := by
    exact k.link
  have src : p.state.regs.get? .x11 = some p.src := k.source
  have dst : p.state.regs.get? .x10 = some p.dst := k.destination
  have len : (p.remaining m).toNat = (d) := by
    rw [show p.remaining m = _ from copy_amount e k,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt k.small]
  change CopyState r a s (p.start m _) p.eight
  refine ⟨frame,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  case refine_7 => left; simp only [EntryInput.start,len]; exact k.room.src
  case refine_9 =>
    intro v hv
    cases phase : p.eight <;> simp only [EntryInput.start,EntryInput.initialized,phase,
      Bool.false_eq_true,if_false,if_true] <;> rfl
  case refine_8 => left; simp only [EntryInput.start,len]; exact k.room.dst
  case refine_6 =>
    intro yes
    refine ⟨?_,k.room.aligned.1,k.room.aligned.2⟩
    simp (disch := decide) only [EntryInput.start,EntryInput.initialized,yes,if_true,
      advanceRegister,read_put,read_put_other]
  all_goals
    cases phase : p.eight <;>
      simp (disch := decide) only [EntryInput.start,EntryInput.initialized,phase,
        EntryInput.widthState,EntryInput.guardState,EntryInput.maskState,EntryInput.loaded,
        Bool.false_eq_true,if_false,if_true,setPCs,advanceRegister,read_put,read_put_other,
        link,src,dst] <;> rfl

theorem CopyState.destFrame (e : Loaded load a) (h : CopyState r a s q mode)
    (need : needsTransfer q mode) (m : LinuxMapping) :
    CallFrame a (q.dstState m mode) := by
  have load : CallFrame a (q.loadState mode) := h.frame.set _
  have store : CallFrame a (q.storeState m mode) := load.advance _ _ _ (by simp [ScratchRegister])
  have ok := h.write need
  unfold LoopInput.dstState
  cases mode
  · have outside := e.writesApart _ _ ok 0 (by decide)
    simp only [show q.dst + BitVec.ofNat 64 0 = q.dst by simp] at outside
    exact ((store.next _).trans (resident_patch _ _ _ _
      (by rw [h.physical];exact outside)) (fun _ live => live)).pc _
  · have outside (i : Nat) (hi : i < 8) :
        ¬ a.footprint (q.physical + BitVec.ofNat 64 i).toNat := by
      rw [h.physical,← e.writeLinear _ _ ok i hi]
      exact e.writesApart _ _ ok i hi
    exact ((store.next _).trans (resident_patchWord _ _ _ _ outside) (fun _ live => live)).pc _

theorem CopyState.arenaAfter (e : Loaded load a) (h : CopyState r a s q mode)
    (need : needsTransfer q mode) (m : LinuxMapping) :
    SameArena a s (q.loopState m mode) := by
  have ok := h.write need
  have hit : inside a.b.list q.dst (if mode then 8 else 1) := by
    rcases h.arena with span | zero
    · unfold inside at *
      cases mode <;> simp [needsTransfer] at need ⊢ <;> bv_omega
    · cases mode <;> simp [needsTransfer,zero] at need
  intro v hv
  let idx := (a.physical v).toNat
  have apart (i : Nat) (hi : i < if mode then 8 else 1) :
      (q.physical+BitVec.ofNat 64 i).toNat ≠ idx := by
    intro eq
    rw [h.physical,← e.writeLinear _ _ ok i hi] at eq
    have matchV := e.writeInjective _ v _ ok i hi (BitVec.eq_of_toNat_eq eq)
    have inList := offset_in e.geometry.list hit hi
    rw [matchV] at inList
    exact (List.pairwise_cons.mp e.geometry.apart).1 _ (by simp) v hv inList
  refine (h.same v hv).trans ?_
  let stage := put (q.storeState m mode) .nextPC (q.entry + if mode then 20 else 38)
  change stage.mem[idx]? = (q.dstState m mode).mem[idx]?
  cases mode
  · have miss := apart 0 (by decide)
    rw [show q.physical + BitVec.ofNat 64 0 = q.physical by simp] at miss
    exact (resident_patch (fun i => i = idx) stage q.physical
      ((q.transferred m false).truncate 8) miss).2 idx rfl
  · exact (resident_patchWord (fun i => i = idx) stage q.physical (q.transferred m true) apart).2 idx rfl

theorem CopyState.step (e : Loaded load a) (h : CopyState r a s q mode)
    (need : needsTransfer q mode) (m : LinuxMapping) :
    CopyState r a s (nextInput m a.physical q mode) mode := by
  have dst := h.destFrame e need m
  have src : CallFrame a (q.srcState m mode) := dst.advance _ _ _ (by simp [ScratchRegister])
  have cnt : CallFrame a (q.countState m mode) := src.advance _ _ _ (by simp [ScratchRegister])
  have jump : CallFrame a (q.jumpState m mode) := cnt.advance _ _ _ (by simp [ScratchRegister])
  have width : 0 < (if mode then 8 else 1 : Address).toNat ∧
      (if mode then 8 else 1 : Address).toNat ≤ q.remaining.toNat := by
    cases mode <;> simp [needsTransfer] at need ⊢ <;> bv_omega
  have byte (u : RAMMachine) (v : Address) (w : BitVec 8) :
      (patchRAM u v w).regs = u.regs := rfl
  have word (u : RAMMachine) (v w : Address) :
      (patchWord u v w).regs = u.regs := rfl
  have keep (r : Register) (ne : r = .x1 ∨ r = .x14) :
      (q.loopState m mode).regs.get? r = q.state.regs.get? r := by
    rcases ne with rfl|rfl <;> cases mode <;>
      simp (disch := decide) only [LoopInput.loopState,LoopInput.jumpState,LoopInput.countState,
        LoopInput.srcState,LoopInput.dstState,LoopInput.storeState,LoopInput.loadState,
        setPCs,advanceRegister,Bool.false_eq_true,if_false,if_true,read_put_other,byte,word]
  refine ⟨jump.set _,h.entry,rfl,read_put _ _ _,(keep _ (.inl rfl)).trans h.link,?_,?_,?_,?_,
    advance_inside e.geometry.state _ _ h.input _ width,
    advance_inside e.geometry.list _ _ h.arena _ width,h.arenaAfter e need m⟩
  · cases mode <;>
      simp (disch := decide) only [nextInput,LoopInput.loopState,LoopInput.jumpState,
        setPCs,advanceRegister,Bool.false_eq_true,if_false,if_true,read_put_other,read_put] <;> simp [BitVec.sub_eq_add_neg]
  · simp (disch := decide) only [nextInput,LoopInput.loopState,LoopInput.jumpState,
      LoopInput.countState,setPCs,advanceRegister,read_put,read_put_other]
  · simp (disch := decide) only [nextInput,LoopInput.loopState,LoopInput.jumpState,
      LoopInput.countState,LoopInput.srcState,setPCs,advanceRegister,read_put,read_put_other]
  · intro yes
    obtain ⟨reg,sa,da⟩ := h.wide yes
    refine ⟨(keep _ (.inr rfl)).trans reg,?_⟩
    simp [nextInput,yes,BitVec.toNat_add] <;> omega

theorem copy_reached (e : Loaded load a) (k : AtCopy a r d s)
    (reach : Reachable (mapping a s) a.physical
      ((copyInput a r d s).call.start (mapping a s) a.physical) (copyInput a r d s).call.eight q mode) :
    CopyState r a s q mode := by
  induction reach with
  | initial => exact copy_start e k
  | transfer _ need ih => exact ih.step e need _
  | enterBytes _ _ ih => exact ih.enter

end Quic.ConnTell.RISCV64
