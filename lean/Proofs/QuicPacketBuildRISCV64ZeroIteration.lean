import Proofs.RISCV64ResidentWord
import Proofs.QuicPacketBuildRISCV64ZeroState

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Zero.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem zero_start (e : Loaded load a) (k : AtZero a s) :
    let p := (zeroInput a s).call
    ZeroState a (p.start (mapping a s) a.physical) true := by
  let p := (zeroInput a s).call
  let m := mapping a s
  have base : CallFrame a p.state := k.frame
  have loaded : CallFrame a (p.loaded m) := base.advance _ _ _ (by simp [ScratchRegister])
  have frame : CallFrame a (p.initialized m) := loaded.advance _ _ _ (by simp [ScratchRegister])
  have link : p.state.regs.get? .x1 = some (continuation (a.calls (zeroSite .linuxRV))) := k.link
  have dst : p.state.regs.get? .x10 = some p.dst := k.destination
  change ZeroState a (p.start m _) true
  refine ⟨frame,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  case refine_6 =>
    left
    change inside a.b.record a.b.packet (p.remaining m).toNat
    rw [show (p.remaining m).toNat = 160 from zero_length e k]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  case refine_5 =>
    intro yes
    refine ⟨?_,e.geometry.aligned a.b.packet (by simp)⟩
    simp (disch := decide) only [EntryInput.start,EntryInput.initialized,
      advanceRegister,read_put,read_put_other]
  all_goals
    simp (disch := decide) only [EntryInput.start,EntryInput.initialized,EntryInput.loaded,
      if_true,setPCs,advanceRegister,read_put,read_put_other,link,dst] <;> rfl

theorem ZeroState.destFrame (e : Loaded load a) (h : ZeroState a q mode)
    (need : needsTransfer q mode) :
    CallFrame a (q.dstState mode) := by
  have store : CallFrame a (q.storeState mode) := h.frame.set _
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

theorem ZeroState.step (e : Loaded load a) (h : ZeroState a q mode)
    (need : needsTransfer q mode) :
    ZeroState a (nextInput a.physical q mode) mode := by
  have dst := h.destFrame e need
  have cnt : CallFrame a (q.countState mode) := dst.advance _ _ _ (by simp [ScratchRegister])
  have jump : CallFrame a (q.jumpState mode) := cnt.advance _ _ _ (by simp [ScratchRegister])
  have width : 0 < (if mode then 8 else 1 : Address).toNat ∧
      (if mode then 8 else 1 : Address).toNat ≤ q.remaining.toNat := by
    cases mode <;> simp [needsTransfer] at need ⊢ <;> bv_omega
  have byte (u : RAMMachine) (v : Address) (w : BitVec 8) :
      (patchRAM u v w).regs = u.regs := rfl
  have word (u : RAMMachine) (v w : Address) :
      (patchWord u v w).regs = u.regs := rfl
  have keep (r : Register) (ne : r = .x1 ∨ r = .x13) :
      (q.loopState mode).regs.get? r = q.state.regs.get? r := by
    rcases ne with rfl|rfl <;> cases mode <;>
      simp (disch := decide) only [LoopInput.loopState,LoopInput.jumpState,LoopInput.countState,
        LoopInput.dstState,LoopInput.storeState,
        setPCs,advanceRegister,Bool.false_eq_true,if_false,if_true,read_put_other,byte,word]
  refine ⟨jump.set _,h.entry,rfl,read_put _ _ _,(keep _ (.inl rfl)).trans h.link,?_,?_,?_,
    advance_inside e.geometry.record _ _ h.arena _ width⟩
  · cases mode <;>
      simp (disch := decide) only [nextInput,LoopInput.loopState,LoopInput.jumpState,
        setPCs,advanceRegister,Bool.false_eq_true,if_false,if_true,read_put_other,read_put] <;> simp [BitVec.sub_eq_add_neg]
  · simp (disch := decide) only [nextInput,LoopInput.loopState,LoopInput.jumpState,
      LoopInput.countState,setPCs,advanceRegister,read_put,read_put_other]
  · intro yes
    obtain ⟨reg,da⟩ := h.wide yes
    refine ⟨(keep _ (.inr rfl)).trans reg,?_⟩
    simp [nextInput,yes,BitVec.toNat_add] <;> omega

theorem zero_reached (e : Loaded load a) (k : AtZero a s)
    (reach : Reachable (mapping a s) a.physical
      ((zeroInput a s).call.start (mapping a s) a.physical) true q mode) :
    ZeroState a q mode := by
  induction reach with
  | initial => exact zero_start e k
  | transfer _ need ih => exact ih.step e need
  | enterBytes _ _ ih => exact ih.enter

end Quic.PacketBuild.RISCV64
