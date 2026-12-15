import Proofs.QuicDropSpaceRecordsX86Pre
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.RingTidy.X86_64 (scanTrace traceRetire traceGuard traceProbe)

def Local (b : Val) (xs : List Access) : Prop := ∀ e ∈ xs, (e.1-b).toNat < 66

private theorem localAppend (b : Val) (x y : List Access) : Local b (x ++ y) ↔ Local b x ∧ Local b y := by
  simp only [Local,List.mem_append]
  exact ⟨fun h => ⟨fun e a => h e (.inl a),fun e a => h e (.inr a)⟩,
    fun h e a => a.elim (h.1 e) (h.2 e)⟩

private theorem pad (b x : Val) : (b+x-b).toNat = x.toNat := by
  rw [BitVec.add_comm b,BitVec.add_sub_cancel]

theorem localScan (b : Val) (f : Nat → Val) (a : Nat → Bool) (cap head n : Nat) :
    Local b (scanTrace b f a cap head n) := by
  induction n generalizing head with
  | zero => simp only [Local,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,scanTrace,traceGuard,pad] <;> simp
  | succ n ih =>
    rw [scanTrace,localAppend,localAppend]
    refine ⟨?_,?_,?_⟩
    · simp only [Local,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,traceGuard,pad] <;> simp
    · simp only [Local,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,traceProbe,pad] <;> simp
    · split
      · simp [Local]
      rw [localAppend]
      refine ⟨?_,ih _⟩
      unfold traceRetire
      split <;> simp only [Local,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,pad] <;> simp

theorem localTidy (k : Public) : Local (k.b.base-80) (tidyTrace k) := by
  rw [tidyTrace,localAppend,localAppend]
  exact ⟨by simp only [Local,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,pad] <;> simp,localScan _ _ _ _ _ _,by simp only [Local,List.forall_mem_cons,List.cons_append,List.nil_append,BitVec.sub_self,pad] <;> simp⟩


end Quic.DropSpaceRecords.X86_64
