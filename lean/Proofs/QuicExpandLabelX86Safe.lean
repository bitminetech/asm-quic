import Proofs.QuicExpandLabelX86Bounds

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

theorem splitRun {xs ys : List Event} (x : Safe base s (.body xs)) (y : Safe base s (.body ys)) :
    Safe base s (.body (xs ++ ys)) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (x a) (y a)

theorem safe163 (e : Entry os base s) (g : Ranges s src dst n) :
    ∀ x ∈ selectLog163 base s src dst n, Safe base s x := by
  unfold selectLog163
  rw [List.forall_mem_cons]
  refine ⟨checkLog163_safe e,?_⟩
  split
  · simp only [wordsLog174,List.forall_mem_cons,emptyAll,and_true]
    refine ⟨?_,copySafe e g,?_⟩
    · simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact ⟨oneOK (fetchOK e (i:=174) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+496) 8 from by
        rw [show spot s 864+496 = spot s 1360 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=182) (k:=4) (by decide)),
      oneOK (fetchOK e (i:=186) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+504) 8 from by
        rw [show spot s 864+504 = spot s 1368 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=194) (k:=8) (by decide)),
      oneOK (fetchOK e (i:=202) (k:=5) (by decide))
      (show DataOK s .write (spot s 864-8) 8 from by
        rw [show spot s 864-8 = spot s 856 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide))⟩
    · simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact ⟨oneOK (fetchOK e (i:=207) (k:=8) (by decide))
      (show DataOK s .read (spot s 864+496) 8 from by
        rw [show spot s 864+496 = spot s 1360 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
      oneOK (fetchOK e (i:=215) (k:=8) (by decide))
      (show DataOK s .read (spot s 864+504) 8 from by
        rw [show spot s 864+504 = spot s 1368 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=223) (k:=2) (by decide))⟩
  · simp only [List.forall_mem_cons,emptyAll,and_true]
    have first : Safe base s (.body [⟨base+225,3,[]⟩]) := by
      simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact quietOK (fetchOK e (i:=225) (k:=3) (by decide))
    have last : Safe base s (.body [⟨base+230,3,[]⟩]) := by
      simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact quietOK (fetchOK e (i:=230) (k:=3) (by decide))
    exact splitRun (splitRun first (repSafe e g (i:=228) (by decide))) last

theorem bound163 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) :
    steps (selectLog163 base s src dst n) ≤ n+16 := by
  unfold selectLog163
  split <;> simp [steps,Segment.steps,checkLog163,wordsLog174,bytesLog225,
    copyLog,repLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers] <;> omega

theorem safe250 (e : Entry os base s) (g : Ranges s src dst n) :
    ∀ x ∈ selectLog250 base s src dst n, Safe base s x := by
  unfold selectLog250
  rw [List.forall_mem_cons]
  refine ⟨checkLog250_safe e,?_⟩
  split
  · simp only [wordsLog261,List.forall_mem_cons,emptyAll,and_true]
    refine ⟨?_,copySafe e g,?_⟩
    · simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact ⟨oneOK (fetchOK e (i:=261) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+496) 8 from by
        rw [show spot s 864+496 = spot s 1360 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=269) (k:=4) (by decide)),
      oneOK (fetchOK e (i:=273) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+504) 8 from by
        rw [show spot s 864+504 = spot s 1368 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=281) (k:=8) (by decide)),
      oneOK (fetchOK e (i:=289) (k:=5) (by decide))
      (show DataOK s .write (spot s 864-8) 8 from by
        rw [show spot s 864-8 = spot s 856 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide))⟩
    · simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact ⟨oneOK (fetchOK e (i:=294) (k:=8) (by decide))
      (show DataOK s .read (spot s 864+496) 8 from by
        rw [show spot s 864+496 = spot s 1360 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
      oneOK (fetchOK e (i:=302) (k:=8) (by decide))
      (show DataOK s .read (spot s 864+504) 8 from by
        rw [show spot s 864+504 = spot s 1368 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=310) (k:=2) (by decide))⟩
  · simp only [List.forall_mem_cons,emptyAll,and_true]
    have first : Safe base s (.body [⟨base+312,3,[]⟩]) := by
      simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact quietOK (fetchOK e (i:=312) (k:=3) (by decide))
    have last : Safe base s (.body [⟨base+317,3,[]⟩]) := by
      simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact quietOK (fetchOK e (i:=317) (k:=3) (by decide))
    exact splitRun (splitRun first (repSafe e g (i:=315) (by decide))) last

theorem bound250 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) :
    steps (selectLog250 base s src dst n) ≤ n+16 := by
  unfold selectLog250
  split <;> simp [steps,Segment.steps,checkLog250,wordsLog261,bytesLog312,
    copyLog,repLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers] <;> omega

theorem safe442 (e : Entry os base s) (g : Ranges s src dst n) :
    ∀ x ∈ selectLog442 base s src dst n, Safe base s x := by
  unfold selectLog442
  rw [List.forall_mem_cons]
  refine ⟨checkLog442_safe e,?_⟩
  split
  · simp only [wordsLog453,List.forall_mem_cons,emptyAll,and_true]
    refine ⟨?_,copySafe e g,?_⟩
    · simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact ⟨oneOK (fetchOK e (i:=453) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+496) 8 from by
        rw [show spot s 864+496 = spot s 1360 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=461) (k:=4) (by decide)),
      oneOK (fetchOK e (i:=465) (k:=8) (by decide))
      (show DataOK s .write (spot s 864+504) 8 from by
        rw [show spot s 864+504 = spot s 1368 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=473) (k:=8) (by decide)),
      oneOK (fetchOK e (i:=481) (k:=5) (by decide))
      (show DataOK s .write (spot s 864-8) 8 from by
        rw [show spot s 864-8 = spot s 856 by unfold spot atByte bottom;bv_omega]
        exact storeOK e (by decide) (by decide))⟩
    · simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact ⟨oneOK (fetchOK e (i:=486) (k:=8) (by decide))
      (show DataOK s .read (spot s 864+496) 8 from by
        rw [show spot s 864+496 = spot s 1360 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
      oneOK (fetchOK e (i:=494) (k:=8) (by decide))
      (show DataOK s .read (spot s 864+504) 8 from by
        rw [show spot s 864+504 = spot s 1368 by unfold spot atByte bottom;bv_omega]
        exact loadOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=502) (k:=2) (by decide))⟩
  · simp only [List.forall_mem_cons,emptyAll,and_true]
    have first : Safe base s (.body [⟨base+504,3,[]⟩]) := by
      simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact quietOK (fetchOK e (i:=504) (k:=3) (by decide))
    have last : Safe base s (.body [⟨base+509,3,[]⟩]) := by
      simp only [Safe,List.forall_mem_cons,emptyAll,and_true]
      exact quietOK (fetchOK e (i:=509) (k:=3) (by decide))
    exact splitRun (splitRun first (repSafe e g (i:=507) (by decide))) last

theorem bound442 (base : Val) (s : Cpu) (src dst : Val) (n : Nat) :
    steps (selectLog442 base s src dst n) ≤ n+16 := by
  unfold selectLog442
  split <;> simp [steps,Segment.steps,checkLog442,wordsLog453,bytesLog504,
    copyLog,repLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers] <;> omega

theorem startSafe (e : Entry os base s) :
    ∀ x ∈ startLog base s, Safe base s x := by
  simp only [startLog,contextLog,labelLog,List.forall_mem_append,List.forall_mem_cons,
    emptyAll,and_true]
  exact ⟨⟨⟨splitRun (initLog_safe e) (splitRun (secretLog_safe e) (formatLog_safe e)),
    safe163 e (Ranges.label e)⟩,markLog_safe e,safe250 e (Ranges.context e)⟩,prepareLog_safe e⟩

theorem endSafe (e : Entry os base s) :
    ∀ x ∈ endLog base s, Safe base s x := by
  simp only [endLog,List.forall_mem_append,List.forall_mem_cons,emptyAll,and_true]
  exact ⟨outLog_safe e,safe442 e (Ranges.output e),popLog_safe e⟩

end Quic.ExpandLabel.X86_64
