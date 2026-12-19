import Proofs.QuicOnLossTimerRISCV64TidyStore
import Proofs.QuicRingTidyRVFull
import Proofs.QuicOnLossTimerWords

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

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {m : Bytes}


open Quic.RISCV64.WordRAM (patchWord)
open Quic.RingTidy.RISCV64 (Call FullScratch ScanScratch)

theorem tidyStore (e : Loaded load a) (f : Framed a s) {v : Address} (ok : canWrite a.b v 8)
    (w : Address) :
    let u := patchWord s (a.physical v) w
    Framed a u ∧ bytes a u = written (bytes a s) v w := by
  have fr := f.1.trans (patch_frame e s v 8 w ok)
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.2.2.elim (fun h => subvalid e.geometry.state h) (fun h => subvalid e.geometry.scratch h)
  have data : bytes a (patchWord s (a.physical v) w) = written (bytes a s) v w :=
    store_bytes (s := s) e fit ok w
  exact ⟨f.word fr ok data,data⟩

theorem tidyFixed (f : CallFrame a s) {u : RAMMachine}
    (keep : ∀ q, ¬ FullScratch q → t.regs.get? q = s.regs.get? q)
    (frame : CallFrame a u) (mem : t.mem = u.mem) : CallFrame a t := by
  refine ⟨?_,?_,?_,f.present.transport ?_⟩
  · intro x fixed
    refine (f.regs x fixed).trans (keep x ?_).symm
    rintro ((rfl|rfl|rfl|rfl|rfl)|rfl|rfl) <;> apply fixed <;>
      simp [duringCall,volatileReg,ScratchRegister]
  · rw [mem];exact frame.ram
  · unfold RetainsRAM
    rw [mem];exact frame.retains
  · intro x hit
    apply Eq.symm
    apply keep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> unfold FullScratch ScanScratch <;> decide

theorem TidyStart.stored (h : TidyStart a r n m s) (e : Loaded load a) (c : DetectSaved a s)
    (keep : ∀ q, ¬ FullScratch q → t.regs.get? q = s.regs.get? q)
    (data : let c := tidyCall a s
            t.mem = (patchWord (patchWord s c.headPhysical c.finalHead) c.countPhysical c.finalCount).mem) :
    Framed a t ∧ Saved a (bytes a t) ∧ View a.b (bytes a t) (trimmedState a.b r n m) := by
  have lo := e.geometry.connWord (off := 2208) (by decide)
  have hi := e.geometry.connWord (off := 2216) (by decide)
  let head := BitVec.ofNat 64 (trimmed a.b r n m).1
  let count := BitVec.ofNat 64 (trimmed a.b r n m).2
  have bank := (c.bank.stateStore e lo head).stateStore e hi count
  have view := (h.view.written_both (a.b.connection + 2208) head).written_both (a.b.connection + 2216) count
  obtain ⟨hd,num⟩ := h.result e

  have low := (tidyHeader e (j := 2208) (by decide) (by decide)).2
  have high := (tidyHeader e (j := 2216) (by decide) (by decide)).2
  let u := patchWord s (a.physical (a.b.connection + 2208)) head
  let v := patchWord u (a.physical (a.b.connection + 2216)) count
  obtain ⟨f1,w1⟩ := tidyStore e h.framed low head
  obtain ⟨f2,w2⟩ := tidyStore e f1 high count
  have eq : t.mem = v.mem := by
    dsimp only at data
    have ph : (tidyCall a s).headPhysical = a.physical (a.b.connection + 2208) := by
      change a.physical ((tidyCall a s).metadata + 8) = _
      rw [h.pointers.1,BitVec.add_assoc];rfl
    have pn : (tidyCall a s).countPhysical = a.physical (a.b.connection + 2216) := by
      change a.physical ((tidyCall a s).metadata + 16) = _
      rw [h.pointers.1,BitVec.add_assoc];rfl
    rw [ph,pn,hd,num] at data
    exact data
  have fixed := tidyFixed h.framed.1 keep f2.1 eq
  have fr := f2.mem fixed eq.symm
  have b : bytes a t = written (written (bytes a s) (a.b.connection + 2208) head) (a.b.connection + 2216) count := by
    rw [bytes_mem_congr eq]
    exact w2.trans (congrArg (fun mem => written mem (a.b.connection + 2216) count) w1)
  refine ⟨fr,?_,?_⟩
  · rw [b];exact bank
  · rw [b];exact view

end Quic.OnLossTimer.RISCV64
