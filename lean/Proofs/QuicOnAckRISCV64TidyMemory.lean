import Proofs.QuicOnAckRISCV64TidyStore
import Proofs.QuicOnAckRISCV64TidyFirst
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.RingTidy.RISCV64 (Call FullScratch ScanScratch)

theorem tidyFixed (f : CallFrame a s s) {u : RAMMachine}
    (keep : ∀ q, ¬ FullScratch q → t.regs.get? q = s.regs.get? q)
    (frame : CallFrame a u s) (mem : t.mem = u.mem) : CallFrame a t t := by
  refine ⟨?_,?_,?_,fun _ _ prior => prior⟩
  · intro x fixed
    refine (f.regs x fixed).trans (keep x ?_).symm
    rintro ((rfl|rfl|rfl|rfl|rfl)|rfl|rfl) <;> apply fixed <;>
      simp [duringCall,volatileReg,ScratchRegister]
  · rw [mem];exact frame.ram
  · unfold RetainsRAM
    rw [mem];exact frame.retains

theorem TidyStart.stored (h : TidyStart a r n m slots s) (e : Loaded l a)
    (keep : ∀ q, ¬ FullScratch q → t.regs.get? q = s.regs.get? q)
    (data : let c := tidyCall a s
            t.mem = (patchWord (patchWord s c.headPhysical c.finalHead) c.countPhysical c.finalCount).mem) :
    CallFrame a t t ∧ Installed .linuxRV a.b (trimmedState a.b r n m) (bytes a t) slots := by
  have lo := e.geometry.connHit (d := 2208) (n := 8) (by decide) (by decide)
  have hi := e.geometry.connHit (d := 2216) (n := 8) (by decide) (by decide)
  let head := BitVec.ofNat 64 (trimmed a.b r n m).1
  let count := BitVec.ofNat 64 (trimmed a.b r n m).2
  obtain ⟨hd,num⟩ := h.result e

  have low := (tidyHeader e (j := 2208) (by decide) (by decide)).2
  have high := (tidyHeader e (j := 2216) (by decide) (by decide)).2
  let u := patchWord s (a.physical (a.b.connection + 2208)) head
  let v := patchWord u (a.physical (a.b.connection + 2216)) count
  have f1 : CallFrame a u s :=
    h.frame.trans (patch_frame e s _ 8 head low) (by
      intro x hit
      rw [show u.regs = s.regs from tidyRegs _ _ _]
      exact hit)
  have f2 : CallFrame a v s :=
    f1.trans (patch_frame e u _ 8 count high) (by
      intro x hit
      rw [show v.regs = u.regs from tidyRegs _ _ _]
      exact hit)
  have w1 : bytes a u = written (bytes a s) (a.b.connection+2208) head :=
    store_bytes (s := s) e (subvalid e.geometry.state lo) low head
  have w2 : bytes a v = written (bytes a u) (a.b.connection+2216) count :=
    store_bytes (s := u) e (subvalid e.geometry.state hi) high count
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
  have fr := tidyFixed h.frame keep f2 eq
  have b : bytes a t = written (written (bytes a s) (a.b.connection + 2208) head) (a.b.connection + 2216) count := by
    rw [bytes_mem_congr eq]
    exact w2.trans (congrArg (fun mem => written mem (a.b.connection + 2216) count) w1)
  refine ⟨fr,?_⟩
  exact (h.bank.update e.geometry (w := head) lo rfl).update e.geometry (w := count) hi b

end Quic.OnAck.RISCV64
