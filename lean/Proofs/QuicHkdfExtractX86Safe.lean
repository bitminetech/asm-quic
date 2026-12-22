import Proofs.QuicHkdfExtractX86Bounds

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

theorem splitRun {xs ys : List Event} (x : Safe base s (.body xs)) (y : Safe base s (.body ys)) :
    Safe base s (.body (xs ++ ys)) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (x a) (y a)

theorem wordSafe139 (e : Entry os base s) (ne : s.regs.rdi ≠ 0) :
    ∀ x ∈ wordsLog168 base s s.regs.rdi, Safe base s x := by
  simp only [wordsLog168,List.forall_mem_cons]
  refine ⟨?_,copySafe e (.inl rfl) ne (by decide) (by decide),?_,by simp⟩
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨oneOK (fetchOK e (i:=168) (k:=8) (by decide))
        (show DataOK s .write (spot s 848+304) 8 from by
          rw [show spot s 848+304 = spot s 1152 by unfold spot atByte bottom;bv_omega]
          exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=176) (k:=4) (by decide)),
      oneOK (fetchOK e (i:=180) (k:=8) (by decide))
        (show DataOK s .write (spot s 848+312) 8 from by
          rw [show spot s 848+312 = spot s 1160 by unfold spot atByte bottom;bv_omega]
          exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=188) (k:=8) (by decide)),
      oneOK (fetchOK e (i:=196) (k:=5) (by decide))
        (show DataOK s .write (spot s 848-8) 8 from by
          rw [show spot s 848-8 = spot s 840 by unfold spot atByte bottom;bv_omega]
          exact storeOK e (by decide) (by decide)),by simp⟩
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨oneOK (fetchOK e (i:=201) (k:=8) (by decide))
        (show DataOK s .read (spot s 848+304) 8 from by
          rw [show spot s 848+304 = spot s 1152 by unfold spot atByte bottom;bv_omega]
          exact loadOK e (by decide) (by decide)),
      oneOK (fetchOK e (i:=209) (k:=8) (by decide))
        (show DataOK s .read (spot s 848+312) 8 from by
          rw [show spot s 848+312 = spot s 1160 by unfold spot atByte bottom;bv_omega]
          exact loadOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=217) (k:=2) (by decide)),by simp⟩

theorem byteSafe139 (e : Entry os base s) (ne : s.regs.rdi ≠ 0) :
    Safe base s (.body (bytesLog219 base s s.regs.rdi)) := by
  refine splitRun (splitRun ?_ (repSafe e (.inl rfl) ne (by decide) (by decide) (by decide))) ?_
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨quietOK (fetchOK e (i:=219) (k:=3) (by decide)),by simp⟩
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨quietOK (fetchOK e (i:=224) (k:=3) (by decide)),by simp⟩

theorem selectedSafe139 (e : Entry os base s) :
    ∀ x ∈ selectLog139 base s, Safe base s x := by
  unfold selectLog139
  simp only [List.cons_append,List.nil_append,List.forall_mem_cons]
  refine ⟨testLog139_safe e,?_⟩
  split
  · simp
  next ne =>
    simp only [List.forall_mem_cons]
    refine ⟨checkLog144_safe e,?_⟩
    split
    · exact wordSafe139 e ne
    · simp only [List.forall_mem_cons];exact ⟨byteSafe139 e ne,by simp⟩

theorem wordSafe227 (e : Entry os base s) (ne : s.regs.rsi ≠ 0) :
    ∀ x ∈ wordsLog256 base s s.regs.rsi, Safe base s x := by
  simp only [wordsLog256,List.forall_mem_cons]
  refine ⟨?_,copySafe e (.inr rfl) ne (by decide) (by decide),?_,by simp⟩
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨oneOK (fetchOK e (i:=256) (k:=8) (by decide))
        (show DataOK s .write (spot s 848+304) 8 from by
          rw [show spot s 848+304 = spot s 1152 by unfold spot atByte bottom;bv_omega]
          exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=264) (k:=4) (by decide)),
      oneOK (fetchOK e (i:=268) (k:=8) (by decide))
        (show DataOK s .write (spot s 848+312) 8 from by
          rw [show spot s 848+312 = spot s 1160 by unfold spot atByte bottom;bv_omega]
          exact storeOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=276) (k:=8) (by decide)),
      oneOK (fetchOK e (i:=284) (k:=5) (by decide))
        (show DataOK s .write (spot s 848-8) 8 from by
          rw [show spot s 848-8 = spot s 840 by unfold spot atByte bottom;bv_omega]
          exact storeOK e (by decide) (by decide)),by simp⟩
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨oneOK (fetchOK e (i:=289) (k:=8) (by decide))
        (show DataOK s .read (spot s 848+304) 8 from by
          rw [show spot s 848+304 = spot s 1152 by unfold spot atByte bottom;bv_omega]
          exact loadOK e (by decide) (by decide)),
      oneOK (fetchOK e (i:=297) (k:=8) (by decide))
        (show DataOK s .read (spot s 848+312) 8 from by
          rw [show spot s 848+312 = spot s 1160 by unfold spot atByte bottom;bv_omega]
          exact loadOK e (by decide) (by decide)),
      quietOK (fetchOK e (i:=305) (k:=2) (by decide)),by simp⟩

theorem byteSafe227 (e : Entry os base s) (ne : s.regs.rsi ≠ 0) :
    Safe base s (.body (bytesLog307 base s s.regs.rsi)) := by
  refine splitRun (splitRun ?_ (repSafe e (.inr rfl) ne (by decide) (by decide) (by decide))) ?_
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨quietOK (fetchOK e (i:=307) (k:=3) (by decide)),by simp⟩
  · simp only [Safe,List.forall_mem_cons]
    exact ⟨quietOK (fetchOK e (i:=312) (k:=3) (by decide)),by simp⟩

theorem selectedSafe227 (e : Entry os base s) :
    ∀ x ∈ selectLog227 base s, Safe base s x := by
  unfold selectLog227
  simp only [List.cons_append,List.nil_append,List.forall_mem_cons]
  refine ⟨testLog227_safe e,?_⟩
  split
  · simp
  next ne =>
    simp only [List.forall_mem_cons]
    refine ⟨checkLog232_safe e,?_⟩
    split
    · exact wordSafe227 e ne
    · simp only [List.forall_mem_cons];exact ⟨byteSafe227 e ne,by simp⟩

theorem startSafe (e : Entry os base s) : ∀ x ∈ startLog base s, Safe base s x := by
  simp only [startLog,List.cons_append,List.nil_append,List.forall_mem_cons]
  refine ⟨initLog_safe e,clearLog77_safe e,zeroSafe e (by decide) (by decide),
    clearLog108_safe e,zeroSafe e (by decide) (by decide),?_⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact selectedSafe139 e x h
  rcases List.mem_append.mp h with h | h
  · exact selectedSafe227 e x h
  obtain rfl := List.mem_singleton.mp h
  exact launchLog_safe e

#print axioms startSafe
end Quic.HkdfExtract.X86_64
