import Proofs.QuicConnFindODCIDX86Finish

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}


variable {os : OS} {l : Load os.profile} {x : Invocation}

theorem unique {base target : Word} {s a b : Cpu} {left right : Trace}
    (ha : Fetched base target s left a) (hb : Fetched base target s right b) :
    a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc => cases hb with
    | done => exact ⟨rfl,rfl⟩
    | next _ other => exact (other pc).elim
  | next _ separate instruction _ ih =>
    cases hb with
    | done _ pc => exact (separate pc).elim
    | next _ _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih remaining
      exact ⟨rfl,rfl⟩


theorem execute (e : Entry os l x) : (registered os).Run l x := by
  let b := buffers x.cpu
  let base := l.actualEntry
  let target := l.actualCall + 5
  by_cases short : reader.capacity x.cpu.mem b < 32
  · exact insufficient e short
  have room := Nat.le_of_not_lt short
  obtain ⟨a,path,h,f⟩ := checkSize (readyEntry e) room
  by_cases bad : 20 < (reader.cid x.cpu.mem b.cid).size
  · have hp : reader.path x.cpu.mem b = .malformed := by
      simp [Read.path,short,bad]
    change Ready base target (if 20 < (reader.cid x.cpu.mem b.cid).size then 192 else 23) a at h
    rw [if_pos bad] at h
    obtain ⟨t,last,out⟩ := miss h f.toSafe
    apply publishResult e (path.append last) out
    · simp only [key]
      rw [hp]; rfl
    · unfold key
      rw [hp]; cases os <;> rfl
  change Ready base target (if 20 < (reader.cid x.cpu.mem b.cid).size then 192 else 23) a at h
  rw [if_neg bad] at h
  obtain ⟨d,tr,ok⟩ := readTable h f e.layout.table
  let count := reader.count x.cpu.mem b
  let cs := visits reader x.cpu.mem b 0 count
  have hp : reader.path x.cpu.mem b = .lookup cs := by
    rw [Read.path,if_neg short,if_neg bad,visits_initial _ _ _ e.layout.table]
  obtain ⟨t,tail,pub⟩ := (scan e).execute 0 count d (Nat.zero_add count) ⟨ok,Nat.zero_add count⟩
  have start : Prefix base target x.cpu (startTrace os.profile base b) d := by
    have run := path.append tr
    cases os <;> exact run
  apply publishResult e (start.append tail) pub
  · simp only [key]
    rw [hp]; rfl
  · unfold key
    rw [hp,traced]
    simp only [join,List.append_assoc,base,b,cs]

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  apply Machine.sound
  · intro l s h
    simp only [registered] at h ⊢
    obtain ⟨h⟩ := h
    refine certify os.profile (key l s) reader s.cpu.mem s.extents ?_ ?_
    · cases os <;> exact h.layout
    · simp only [key]
  · exact fun _ _ h => h.elim execute
  · intro l s es fs t u left right
    obtain ⟨cpu,events⟩ := unique left.2 right.2
    have ext := left.1.trans right.1.symm
    change t.cpu = u.cpu at cpu
    change t.extents = u.extents at ext
    exact ⟨events,by cases t; cases u; cases cpu; cases ext; rfl⟩

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

#print axioms linux_equal

end Quic.ConnFindODCID.X86_64
