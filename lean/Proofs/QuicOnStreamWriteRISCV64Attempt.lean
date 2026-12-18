import Proofs.QuicOnStreamWriteRISCV64Reply

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def allocationLog (a : Invocation) :=
  (stageLog a.b ++ allocCallLog a.b).map Observation.step ++
    [.alloc (allocEvents a)] ++ (replyLog a.b).map Observation.step

theorem attempt (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 108)) (live : Live a s)
    (word : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) (nz : a.x.offset ≠ 0) :
    ∃ t, Route engine .linuxRV a.b (children a) (allocationLog a) s t ∧
      (allocEvents a).length ≤ 1400 ∧ Active a t ∧ wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧
      (a.x.chunk = 0 → Control a (original a) t ∧ t.regs.get? .PC = some (address (buffers a).entry 202)) ∧
      (a.x.chunk ≠ 0 → Control a (allocatedArena a) t ∧ t.regs.get? .PC = some (address (buffers a).entry 128) ∧
        HasWord t 10 (BitVec.ofNat 64 a.x.chunk) ∧ Space a.x) := by
  obtain ⟨u,run,k⟩ := launch e c pc live word
  obtain ⟨v,h⟩ := allocate e k nz
  obtain ⟨ctl,active,slot,amt,next⟩ := h.control e k nz
  obtain ⟨t,test,out,mem,dest,value,regs⟩ := reply_test e ctl active next amt
  have path := (Route.block (c := children a) run
    ((stage_scope e).append (allocCall_scope e))).append (h.path e k)
  obtain ⟨heap,own⟩ := e.input.valid.owner nz
  refine ⟨t,path.append (.block test (reply_scope e)),h.bound,regs,?_,?_,?_⟩
  · rw [bytes_mem_congr (a := a) (s := t) (t := v) mem]; exact slot
  · intro fail
    have old := out.view
    unfold allocatedArena at old
    rw [zero_unchanged heap fail] at old
    have view := old.original e.geometry e.input
    rw [fail,show BitVec.ofNat 64 0 = 0 by rfl,if_pos rfl] at dest
    exact ⟨{out with view := view},dest⟩
  · intro ok
    have space := available heap own ok
    have fit := space.fits
    have valid : a.b.state.toNat + a.b.extent ≤ 2^64 := e.geometry.state
    have := e.input.extent
    have ne : BitVec.ofNat 64 a.x.chunk ≠ 0 := by
      intro zero
      have h := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
      exact ok h
    rw [if_neg ne] at dest
    exact ⟨out,dest,value,space⟩

end Quic.OnStreamWrite.RISCV64
